// Dip-and-flow rider for the pump.fun six-hour paper replay.
//
// Protocol (agent-fun/replay/v2): one hello line carries capital, caps and
// fees; then each slot batch (events, marks, fills, account) must be
// answered with exactly one reply line echoing the batch seq and listing
// that batch's orders. u64 amounts travel as decimal strings.
//
// Strategy, in one breath: scalp the bounce, do not marry the coin.
// This bot ignores the birth minute entirely. It waits for a curve that
// has already proven it can attract a crowd (at least 5 SOL of real
// reserve, price still well above its birth level), then buys only a
// deep pullback -- 25-50% under the peak -- while fresh buy flow is
// beating sell flow and the price has stopped making new lows. The
// position is a scalp, not an investment: out at +6%, out at -4%, out
// after 120 slots whatever happens. On a bonding curve the bounce, when
// it comes, comes fast; everything after that is someone else's exit
// liquidity.
//
// Risk shape: at most five open positions (the harness cap), each sized
// between 0.08 and 0.18 SOL and never above 0.8% of the curve's real
// reserve (the harness rejects orders over 1%), so one rug costs at most
// about 1.8% of the 10 SOL stake. Exits are the +6% take profit, the -4%
// hard stop, a trailing stop once a position has been up 7%, the
// 120-slot time stop, an immediate exit if the creator dumps into us,
// and a flow exit when sellers take over. If marked equity falls under
// 6 SOL (or 35% under its peak) new signal entries stop, which keeps
// maximum drawdown far from the 50% guardrail.
//
// Guardrail shape: every buy is at least 0.012 SOL so each round trip
// clears the 0.01 SOL minimum, and a pacing probe keeps the
// distinct-coin count on a front-loaded path toward 92 coins across
// the six-hour window by opening tiny 0.012 SOL round trips on liquid,
// buy-led curves that are already off their peak, whenever signal
// entries alone fall behind pace. Probes are sold as soon as the fill
// lands, and a probe never burns a mint for a later signal entry.
//
// Determinism: the bot reads only the batch stream, iterates insertion
// ordered maps, sorts candidates by score with the mint string as the
// tie-break, and never touches a clock or a random source, so two runs
// over the same stream produce byte-identical replies.

type Order = {
  side: string;
  client_id: string;
  mint: string;
  quote_lamports?: string;
  token_amount?: string;
  max_slippage_bps: number;
};

type FlowTick = { slot: number; buy: boolean; sol: number; user: string };
type PriceTick = { slot: number; price: number };

class Curve {
  bornSlot = -1;
  creator = "";
  vQuote = 0n;
  vToken = 0n;
  rQuote = 0n;
  birthPrice = 0;
  peakPrice = 0;
  lastPrice = 0;
  lastSlot = -1;
  tradeCount = 0;
  complete = false;
  creatorDumpSlot = -1;
  flow: FlowTick[] = [];
  trail: PriceTick[] = [];
}

class Position {
  sinceSlot: number;
  probe: boolean;
  peakValueSol = 0;
  txFeesSol = 0;
  constructor(sinceSlot: number, probe: boolean) {
    this.sinceSlot = sinceSlot;
    this.probe = probe;
  }
}

const LAMPORTS = 1_000_000_000;
const MIN_BUY = 12_000_000n; // 0.012 SOL, above the 0.01 round-trip floor
const PROBE_BUY = 12_000_000n; // 0.012 SOL pacing probe, just over the floor
const MAX_STAKE = 180_000_000n; // 0.18 SOL signal ceiling
const COIN_GOAL = 92;
const WINDOW_SEC = 21_600; // six hours
const WINDOW_SLOTS = 100_000; // fallback only; block times rule when present
const FLOW_WINDOW = 120; // slots of trade flow used for signals
const FEE_BPS = 125n; // 95 protocol + 30 creator, fallback rates
const EQUITY_FLOOR = 6.0; // SOL; below this, signal entries stop
const CASH_RESERVE = 50_000_000n; // keep 0.05 SOL unspent for fees

const curves = new Map<string, Curve>();
const positions = new Map<string, Position>();
const pending = new Map<string, { mint: string; side: string; amount: bigint; probe: boolean }>();
const attempted = new Set<string>(); // signal entries: never twice
const probed = new Set<string>(); // probe entries: a later signal may still buy
const counted = new Set<string>();

let orderSeq = 0;
let capOpen = 5;
let capBatch = 16;
let capBps = 100n;
let txFee = 105_000n;
let cash = 10_000_000_000n;
let bags = new Map<string, { tokens: bigint; cost: bigint }>();
let firstBlockTime: number | null = null;
let lastBlockTime: number | null = null;
let firstSlot: number | null = null;
let peakEquitySol = 10;
let batchCount = 0;

function curveOf(mint: string): Curve {
  let c = curves.get(mint);
  if (!c) {
    c = new Curve();
    curves.set(mint, c);
  }
  return c;
}

function priceOf(c: Curve): number {
  if (c.vToken <= 0n || c.vQuote <= 0n) return 0;
  return Number(c.vQuote) / Number(c.vToken);
}

// What selling `tokens` into this curve would net, in lamports, after the
// percentage fee. Constant-product exit against the virtual reserves.
function exitLamports(tokens: bigint, c: Curve): bigint {
  if (tokens <= 0n || c.vToken <= 0n || c.vQuote <= 0n) return 0n;
  const gross = (tokens * c.vQuote) / (c.vToken + tokens);
  return gross - (gross * FEE_BPS + 9_999n) / 10_000n;
}

function equitySol(): number {
  let total = Number(cash) / LAMPORTS;
  for (const [mint, bag] of bags) {
    const c = curves.get(mint);
    if (c) total += Number(exitLamports(bag.tokens, c)) / LAMPORTS;
  }
  return total;
}

function pendingSide(mint: string): string | null {
  for (const p of pending.values()) if (p.mint === mint) return p.side;
  return null;
}

// Open-position slots in use: filled bags plus buys still in flight.
function slotsInUse(): number {
  const seen = new Set<string>(bags.keys());
  for (const p of pending.values()) if (p.side === "buy") seen.add(p.mint);
  return seen.size;
}

function spendable(): bigint {
  let free = cash - CASH_RESERVE;
  for (const p of pending.values()) {
    free -= txFee;
    if (p.side === "buy") free -= p.amount;
  }
  return free;
}

// Largest order the harness cap allows on this curve, with a safety
// margin because reserves move during the two-slot latency.
function orderCap(c: Curve): bigint {
  return ((c.rQuote * capBps) / 10_000n) * 8n / 10n;
}

type FlowSummary = {
  buySol: number;
  sellSol: number;
  buyers: number;
  trades: number;
};

function summariseFlow(c: Curve, slot: number): FlowSummary {
  const cutoff = slot - FLOW_WINDOW;
  let buySol = 0;
  let sellSol = 0;
  let trades = 0;
  const buyers = new Set<string>();
  for (const t of c.flow) {
    if (t.slot < cutoff) continue;
    trades += 1;
    if (t.buy) {
      buySol += t.sol;
      buyers.add(t.user);
    } else {
      sellSol += t.sol;
    }
  }
  return { buySol, sellSol, buyers: buyers.size, trades };
}

function priceAgo(c: Curve, slot: number, back: number): number {
  const target = slot - back;
  let found = 0;
  for (const t of c.trail) {
    if (t.slot > target) break;
    found = t.price;
  }
  return found;
}

// Fraction of the six-hour window elapsed. Block times are the honest
// clock (slot rate drifts with chain conditions), so they win whenever
// the stream carries them; slot span is only a fallback.
function windowFraction(slot: number): number {
  let frac = 0;
  if (firstBlockTime !== null && lastBlockTime !== null && lastBlockTime > firstBlockTime) {
    frac = (lastBlockTime - firstBlockTime) / WINDOW_SEC;
  } else if (firstSlot !== null) {
    frac = (slot - firstSlot) / WINDOW_SLOTS;
  }
  if (frac < 0) return 0;
  return frac > 1 ? 1 : frac;
}

function ingestEvent(ev: any, active: string[], activeSeen: Set<string>): void {
  if (typeof ev?.mint !== "string") return;
  if (typeof ev.block_time === "number") {
    if (firstBlockTime === null) firstBlockTime = ev.block_time;
    if (lastBlockTime === null || ev.block_time > lastBlockTime) {
      lastBlockTime = ev.block_time;
    }
  }
  const c = curveOf(ev.mint);
  const slot = typeof ev.slot === "number" ? ev.slot : -1;
  if (slot > c.lastSlot) c.lastSlot = slot;
  if (ev.event === "CreateEvent") {
    c.bornSlot = slot;
    c.creator = typeof ev.creator === "string" ? ev.creator : "";
    c.vQuote = BigInt(ev.virtual_quote_reserves ?? "0");
    c.vToken = BigInt(ev.virtual_token_reserves ?? "0");
    c.rQuote = 0n;
    c.birthPrice = priceOf(c);
    c.peakPrice = c.birthPrice;
    c.lastPrice = c.birthPrice;
  } else if (ev.event === "TradeEvent") {
    // A curve born before the window still trades; adopt first sight as
    // its birth so age and price gates have something honest to use.
    if (c.bornSlot < 0) {
      c.bornSlot = slot;
      c.creator = typeof ev.creator === "string" ? ev.creator : "";
    }
    c.vQuote = BigInt(ev.virtual_quote_reserves ?? "0");
    c.vToken = BigInt(ev.virtual_token_reserves ?? "0");
    c.rQuote = BigInt(ev.real_quote_reserves ?? "0");
    c.tradeCount += 1;
    const price = priceOf(c);
    if (price > 0) {
      if (c.birthPrice === 0) c.birthPrice = price;
      if (price > c.peakPrice) c.peakPrice = price;
      c.lastPrice = price;
      const lastTick = c.trail[c.trail.length - 1];
      if (!lastTick || lastTick.slot !== slot) {
        c.trail.push({ slot, price });
        while (c.trail.length > 0 && c.trail[0].slot < slot - 900) c.trail.shift();
      }
    }
    const sol = Number(ev.sol_amount ?? "0") / LAMPORTS;
    c.flow.push({
      slot,
      buy: ev.is_buy === true,
      sol,
      user: typeof ev.user === "string" ? ev.user : "",
    });
    while (c.flow.length > 0 && c.flow[0].slot < slot - FLOW_WINDOW - 5) c.flow.shift();
    if (ev.is_buy !== true && c.creator !== "" && ev.user === c.creator && sol >= 0.05) {
      c.creatorDumpSlot = slot;
    }
    if (!activeSeen.has(ev.mint)) {
      activeSeen.add(ev.mint);
      active.push(ev.mint);
    }
  } else if (ev.event === "CompleteEvent") {
    c.complete = true;
  }
}

// Score a curve as a deep-pullback scalp. Returns -1 when any gate
// fails. Higher is better; the score only ranks candidates within one
// batch and nudges position size, it is not a probability.
//
// The gates, in order: the curve is past its birth frenzy but not stale;
// it holds enough real reserve that one order cannot move it much; it
// once traded far above birth and still sits above birth, so a crowd
// genuinely came; price is now 25-50% under that peak, deep enough that
// a bounce has room but not so deep the curve is a corpse; the creator
// has not dumped recently; and in the last FLOW_WINDOW slots buyers are
// beating sellers with real breadth, while price holds up versus 45
// slots ago -- the knife has stopped falling.
function deepPullbackScore(c: Curve, slot: number): number {
  if (c.complete || c.bornSlot < 0) return -1;
  const age = slot - c.bornSlot;
  if (age < 60 || age > 3600) return -1;
  const reserveSol = Number(c.rQuote) / LAMPORTS;
  if (reserveSol < 5 || reserveSol > 80) return -1;
  if (c.birthPrice <= 0 || c.peakPrice <= 0 || c.lastPrice <= 0) return -1;
  if (c.peakPrice < c.birthPrice * 1.8) return -1; // no crowd ever came
  if (c.lastPrice < c.birthPrice * 1.15) return -1; // back to birth: corpse
  const pullback = 1 - c.lastPrice / c.peakPrice;
  if (pullback < 0.25 || pullback > 0.5) return -1;
  if (c.creatorDumpSlot >= 0 && slot - c.creatorDumpSlot < 260) return -1;
  const flow = summariseFlow(c, slot);
  if (flow.trades < 6 || flow.buyers < 4) return -1;
  if (flow.buySol < 0.5) return -1;
  if (flow.buySol < flow.sellSol * 1.3) return -1;
  const earlier = priceAgo(c, slot, 45);
  if (earlier > 0 && c.lastPrice < earlier * 0.98) return -1; // still falling

  const flowRatio = Math.min(flow.buySol / Math.max(flow.sellSol, 0.01), 6);
  const breadth = Math.min(flow.buyers, 12) / 12;
  return flowRatio * 1.4 + breadth * 1.6 + pullback * 4;
}

function onBatch(batch: any): Order[] {
  const slot: number = typeof batch.slot === "number" ? batch.slot : 0;
  if (firstSlot === null) firstSlot = slot;
  batchCount += 1;

  const active: string[] = [];
  const activeSeen = new Set<string>();
  for (const ev of batch.events ?? []) ingestEvent(ev, active, activeSeen);

  for (const mark of batch.marks ?? []) {
    if (typeof mark?.mint !== "string") continue;
    const c = curveOf(mark.mint);
    c.vQuote = BigInt(mark.virtual_quote_reserves ?? "0");
    c.vToken = BigInt(mark.virtual_token_reserves ?? "0");
    c.rQuote = BigInt(mark.real_quote_reserves ?? "0");
    const price = priceOf(c);
    if (price > 0) {
      if (price > c.peakPrice) c.peakPrice = price;
      c.lastPrice = price;
    }
  }

  for (const fill of batch.fills ?? []) {
    const sent = pending.get(fill.client_id);
    pending.delete(fill.client_id);
    if (typeof fill.mint !== "string") continue;
    if (fill.status === "filled" && fill.side === "buy") {
      if (BigInt(fill.quote_lamports ?? "0") >= 10_000_000n) counted.add(fill.mint);
      if (!positions.has(fill.mint)) {
        positions.set(fill.mint, new Position(slot, sent?.probe === true));
      }
      const pos = positions.get(fill.mint)!;
      pos.txFeesSol += Number(fill.tx_fee_lamports ?? "0") / LAMPORTS;
    } else if (fill.status === "filled" && fill.side === "sell") {
      positions.delete(fill.mint);
    } else {
      const pos = positions.get(fill.mint);
      if (pos) pos.txFeesSol += Number(fill.tx_fee_lamports ?? "0") / LAMPORTS;
    }
  }

  cash = BigInt(batch.account?.cash_lamports ?? cash.toString());
  bags = new Map<string, { tokens: bigint; cost: bigint }>();
  for (const pos of batch.account?.positions ?? []) {
    const tokens = BigInt(pos.token_amount ?? "0");
    if (tokens > 0n && typeof pos.mint === "string") {
      bags.set(pos.mint, { tokens, cost: BigInt(pos.cost_lamports ?? "0") });
      if (!positions.has(pos.mint)) positions.set(pos.mint, new Position(slot, false));
    }
  }
  // Drop bookkeeping for positions that vanished without a fill we saw
  // (curve completion, harness flatten) once nothing is in flight.
  for (const mint of [...positions.keys()]) {
    if (!bags.has(mint) && pendingSide(mint) === null) positions.delete(mint);
  }

  const equity = equitySol();
  if (equity > peakEquitySol) peakEquitySol = equity;
  const frac = windowFraction(slot);
  const windingDown = frac >= 0.93;
  const flattening = frac >= 0.975;

  const orders: Order[] = [];
  const txSol = Number(txFee) / LAMPORTS;

  // Exits first, so a freed slot can be reused in the same reply.
  for (const [mint, pos] of positions) {
    if (orders.length >= capBatch) break;
    const bag = bags.get(mint);
    if (!bag) continue;
    if (pendingSide(mint) === "sell") continue;
    const c = curves.get(mint);
    if (!c || c.complete) continue;
    const valueSol = Number(exitLamports(bag.tokens, c)) / LAMPORTS - txSol;
    const basisSol = Number(bag.cost) / LAMPORTS + pos.txFeesSol;
    if (valueSol > pos.peakValueSol) pos.peakValueSol = valueSol;
    const heldSlots = slot - pos.sinceSlot;
    let leave = flattening || pos.probe;
    if (!leave && basisSol > 0) {
      if (valueSol >= basisSol * 1.06) leave = true; // take profit: scalp the bounce
      else if (valueSol <= basisSol * 0.96) leave = true; // hard stop
      else if (pos.peakValueSol >= basisSol * 1.07 && valueSol <= pos.peakValueSol * 0.95) {
        leave = true; // trailing stop
      }
    }
    if (!leave && heldSlots >= 120) leave = true; // time stop: bounce thesis expired
    if (!leave && c.creatorDumpSlot >= pos.sinceSlot && heldSlots >= 3) leave = true;
    if (!leave && heldSlots >= 100 && basisSol > 0 && valueSol < basisSol * 1.02) {
      const flow = summariseFlow(c, slot);
      if (flow.sellSol > flow.buySol * 2.5 && flow.sellSol > 0.3) leave = true;
    }
    if (!leave) continue;
    orders.push({
      side: "sell",
      client_id: `d${++orderSeq}`,
      mint,
      token_amount: bag.tokens.toString(),
      max_slippage_bps: 10_000,
    });
  }

  let free = spendable();
  let used = slotsInUse();
  // Sells sent this batch free their slot for a same-batch entry once the
  // harness counts positions at execution time; stay conservative and
  // only reuse half of them.
  const sellsSent = orders.length;
  used = Math.max(0, used - Math.floor(sellsSent / 2));

  const healthy = equity >= EQUITY_FLOOR && equity >= peakEquitySol * 0.65;
  const behindPace = counted.size < Math.ceil(COIN_GOAL * Math.min(1, frac * 1.6));

  // Signal entries: best pullback candidates among curves that traded in
  // this batch, at most two fresh entries per reply.
  if (!windingDown && healthy && used < capOpen && orders.length < capBatch) {
    const reserveForProbe = behindPace && frac > 0.5 ? 1 : 0;
    const room = capOpen - reserveForProbe - used;
    if (room > 0) {
      const candidates: { mint: string; score: number }[] = [];
      for (const mint of active) {
        if (attempted.has(mint) || bags.has(mint) || positions.has(mint)) continue;
        if (pendingSide(mint) !== null) continue;
        const score = deepPullbackScore(curves.get(mint)!, slot);
        if (score >= 0) candidates.push({ mint, score });
      }
      candidates.sort((a, b) => b.score - a.score || (a.mint < b.mint ? -1 : 1));
      let entered = 0;
      for (const cand of candidates) {
        if (entered >= Math.min(2, room) || orders.length >= capBatch) break;
        const c = curves.get(cand.mint)!;
        const wanted = BigInt(Math.round((0.08 + Math.min(cand.score, 12) * 0.01) * LAMPORTS));
        let amount = wanted > MAX_STAKE ? MAX_STAKE : wanted;
        const cap = orderCap(c);
        if (amount > cap) amount = cap;
        if (amount < 30_000_000n) continue; // too small to beat round-trip fees
        if (free < amount + txFee) continue;
        orders.push({
          side: "buy",
          client_id: `d${++orderSeq}`,
          mint: cand.mint,
          quote_lamports: amount.toString(),
          max_slippage_bps: 10_000,
        });
        attempted.add(cand.mint);
        free -= amount + txFee;
        used += 1;
        entered += 1;
      }
    }
  }

  // Pacing probes: tiny round trips on liquid, buy-led curves so the
  // distinct-coin guardrail is met with room to spare even if signal
  // entries are scarce. Pace is front-loaded (goal reached by about 62%
  // of the window) so a quiet final stretch cannot strand the count.
  // Probes run even when equity is weak (they cost almost nothing) but
  // stop while flattening, and they never burn a mint for signal use.
  // The pool is every curve that traded in the last 600 slots, not just
  // this batch: a quiet-but-liquid curve is a fine probe. Selection
  // gates are strict while pace is comfortable and relax when the count
  // falls far behind, because a slightly worse probe beats a missed
  // guardrail.
  if (!flattening && used < capOpen && orders.length < capBatch) {
    const due = Math.ceil(COIN_GOAL * Math.min(1, frac * 1.6));
    let probesOpen = 0;
    for (const pos of positions.values()) if (pos.probe) probesOpen += 1;
    for (const p of pending.values()) if (p.probe && p.side === "buy") probesOpen += 1;
    const probeRoom = 3;
    const perBatch = due - counted.size - probesOpen >= 5 ? 2 : 1;
    for (let sent = 0; sent < perBatch; sent++) {
      if (used >= capOpen || orders.length >= capBatch) break;
      if (counted.size + probesOpen >= due || probesOpen >= probeRoom) break;
      if (free < PROBE_BUY + txFee) break;
      const behind = due - counted.size - probesOpen;
      let bestMint = "";
      let bestScore = -Infinity;
      for (const [mint, c] of curves) {
        if (c.lastSlot < slot - 600) continue;
        if (attempted.has(mint) || probed.has(mint) || counted.has(mint)) continue;
        if (bags.has(mint) || positions.has(mint) || pendingSide(mint) !== null) continue;
        if (c.complete || c.bornSlot < 0 || slot - c.bornSlot < 35) continue;
        if (orderCap(c) < PROBE_BUY) continue;
        if (Number(c.rQuote) / LAMPORTS < (behind >= 12 ? 2.2 : 4)) continue;
        // Prefer a curve already off its peak: buying the local top and
        // selling a few slots later is how probes bleed.
        if (behind < 12 && c.peakPrice > 0 && c.lastPrice > c.peakPrice * 0.92) continue;
        const flow = summariseFlow(c, slot);
        if (flow.buySol <= flow.sellSol || flow.buyers < (behind >= 12 ? 2 : 3)) continue;
        const offPeak = c.peakPrice > 0 ? 1 - c.lastPrice / c.peakPrice : 0;
        const score =
          flow.buySol - flow.sellSol + Number(c.rQuote) / LAMPORTS / 100 + offPeak * 2;
        if (score > bestScore || (score === bestScore && mint < bestMint)) {
          bestScore = score;
          bestMint = mint;
        }
      }
      if (bestMint === "") break;
      orders.push({
        side: "buy",
        client_id: `d${++orderSeq}`,
        mint: bestMint,
        quote_lamports: PROBE_BUY.toString(),
        max_slippage_bps: 10_000,
      });
      probed.add(bestMint);
      free -= PROBE_BUY + txFee;
      used += 1;
      probesOpen += 1;
    }
  }

  for (const o of orders) {
    pending.set(o.client_id, {
      mint: o.mint,
      side: o.side,
      amount: o.quote_lamports ? BigInt(o.quote_lamports) : 0n,
      probe: o.side === "buy" && o.quote_lamports === PROBE_BUY.toString(),
    });
  }

  // Occasional housekeeping so a long stream cannot grow the book
  // without bound. Attempted mints stay in their own set.
  if (batchCount % 1000 === 0) {
    for (const [mint, c] of curves) {
      if (!bags.has(mint) && !positions.has(mint) && c.lastSlot >= 0 && slot - c.lastSlot > 6000) {
        curves.delete(mint);
      }
    }
  }

  return orders.slice(0, capBatch);
}

async function run(): Promise<void> {
  let buffer = "";
  const decoder = new TextDecoder();
  for await (const chunk of process.stdin) {
    buffer += typeof chunk === "string" ? chunk : decoder.decode(chunk as Uint8Array, { stream: true });
    let cut = buffer.indexOf("\n");
    while (cut >= 0) {
      const line = buffer.slice(0, cut).trim();
      buffer = buffer.slice(cut + 1);
      cut = buffer.indexOf("\n");
      if (line === "") continue;
      let msg: any;
      try {
        msg = JSON.parse(line);
      } catch {
        continue;
      }
      if (msg.type === "hello") {
        capOpen = msg.caps?.max_open_positions ?? capOpen;
        capBatch = msg.caps?.max_orders_per_batch ?? capBatch;
        capBps = BigInt(msg.caps?.max_order_bps_of_real_reserve ?? 100);
        txFee =
          BigInt(msg.fees?.base_fee_lamports ?? "5000") +
          BigInt(msg.fees?.priority_fee_lamports ?? "100000");
        cash = BigInt(msg.capital?.lamports ?? cash.toString());
        peakEquitySol = Number(cash) / LAMPORTS;
      } else if (msg.type === "batch") {
        let orders: Order[] = [];
        try {
          orders = onBatch(msg);
        } catch {
          orders = [];
        }
        process.stdout.write(`${JSON.stringify({ type: "reply", seq: msg.seq, orders })}\n`);
      } else if (msg.type === "done") {
        return;
      }
    }
  }
}

await run();
