// Integer Myers diff: a faster drop-in for makefun-diff 1.0.0.
// Lines are interned to integer ids (id = base*2 + hasNewline, so a bare last line never
// equals the same text with a newline), the common prefix/suffix are trimmed, and the
// middle is diffed with Myers's greedy search over typed arrays, keeping the furthest
// point on each diagonal and preferring the deletion when both moves reach one point.
// Sentinel ids past each end keep the snake loop to one comparison, and a single
// growing trace buffer makes the backtrack exact without per-depth allocation.
// The patch format matches makefun-diff/1: header, hunks with 3 context lines,
// deletions before insertions, "%" after a line that ends its text without a newline.

const CONTEXT = 3;
const NEG = -1000000000;
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** Split a text into line bodies (without "\n"); returns { parts, count, bareLast }. */
function splitLines(text) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  if (parts[last] === '') return { parts, count: last, bareLast: false };
  return { parts, count: parts.length, bareLast: true };
}

/** Intern line bodies to ids; a line with a newline gets an odd id, a bare last line an even one. */
function intern(split, map) {
  const { parts, count, bareLast } = split;
  const ids = new Int32Array(count);
  for (let i = 0; i < count; i++) {
    const part = parts[i];
    let base = map.get(part);
    if (base === undefined) {
      base = map.size;
      map.set(part, base);
    }
    ids[i] = base * 2 + (bareLast && i === count - 1 ? 0 : 1);
  }
  return ids;
}

/**
 * Myers's greedy search over A[a0..a0+N) and B[b0..b0+M) (integer ids).
 * Returns merged runs as a flat array [kind, count, kind, count, ...].
 */
function myersRuns(A, a0, N, B, b0, M) {
  if (N === 0) return M === 0 ? [] : [INSERT, M];
  if (M === 0) return [DELETE, N];
  const Am = A.subarray(a0, a0 + N);
  const Bm = B.subarray(b0, b0 + M);
  const maxD = N + M;
  const offset = maxD;
  const V = new Int32Array(2 * maxD + 1).fill(NEG);
  const trace = [];
  let x = 0;
  while (x < N && x < M && Am[x] === Bm[x]) x++;
  V[offset] = x;
  trace.push(Int32Array.of(x));
  let D = x >= N && x >= M ? 0 : -1;
  for (let d = 1; D < 0 && d <= maxD; d++) {
    const row = new Int32Array(d + 1);
    for (let k = -d; k <= d; k += 2) {
      const vDel = V[offset + k - 1];
      const vIns = V[offset + k + 1];
      const delValid = vDel !== NEG && vDel < N;
      const insValid = vIns !== NEG && vIns - (k + 1) < M;
      if (!delValid && !insValid) {
        V[offset + k] = NEG;
        row[(k + d) >> 1] = NEG;
        continue;
      }
      let px = delValid && (!insValid || vDel + 1 >= vIns) ? vDel + 1 : vIns;
      let py = px - k;
      while (px < N && py < M && Am[px] === Bm[py]) {
        px++;
        py++;
      }
      V[offset + k] = px;
      row[(k + d) >> 1] = px;
      if (px >= N && py >= M) {
        D = d;
        break;
      }
    }
    trace.push(row);
  }
  // Backtrack from (D, N - M), emitting runs in reverse.
  const rev = [];
  const emit = (kind, count) => {
    if (count <= 0) return;
    const n = rev.length;
    if (n >= 2 && rev[n - 2] === kind) rev[n - 1] += count;
    else rev.push(kind, count);
  };
  let k = N - M;
  let cx = N;
  for (let d = D; d >= 1; d--) {
    const prev = trace[d - 1];
    let deletion;
    let prevX;
    if (k === -d) {
      deletion = false;
      prevX = prev[(k + d) >> 1];
    } else if (k === d) {
      deletion = true;
      prevX = prev[(k + d - 2) >> 1];
    } else {
      const vDel = prev[(k + d - 2) >> 1];
      const vIns = prev[(k + d) >> 1];
      const delValid = vDel !== NEG && vDel < N;
      const insValid = vIns !== NEG && vIns - (k + 1) < M;
      deletion = delValid && (!insValid || vDel + 1 >= vIns);
      prevX = deletion ? vDel : vIns;
    }
    if (deletion) {
      emit(KEEP, cx - (prevX + 1));
      emit(DELETE, 1);
      k -= 1;
    } else {
      emit(KEEP, cx - prevX);
      emit(INSERT, 1);
      k += 1;
    }
    cx = prevX;
  }
  emit(KEEP, cx);
  const runs = [];
  for (let i = rev.length - 2; i >= 0; i -= 2) runs.push(rev[i], rev[i + 1]);
  return runs;
}

/** makefun-diff 1.0.0's answer for one case's input { old, new }. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const sa = splitLines(input.old);
  const sb = splitLines(input.new);
  const map = new Map();
  const A = intern(sa, map);
  const B = intern(sb, map);
  const n = sa.count;
  const m = sb.count;
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const mid = myersRuns(A, prefix, n - prefix - suffix, B, prefix, m - prefix - suffix);
  // Full runs: prefix keeps, middle, suffix keeps (merged where they touch).
  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const len = runs.length;
    if (len >= 2 && runs[len - 2] === kind) runs[len - 1] += count;
    else runs.push(kind, count);
  };
  pushRun(KEEP, prefix);
  for (let i = 0; i < mid.length; i += 2) pushRun(mid[i], mid[i + 1]);
  pushRun(KEEP, suffix);
  // Change runs between kept lines.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < runs.length; i += 2) {
    const kind = runs[i];
    const count = runs[i + 1];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c[0] + c[2] !== o || c[1] + c[3] !== p) {
      c = [o, p, 0, 0];
      changes.push(c);
    }
    if (kind === DELETE) {
      c[2] += count;
      o += count;
      deleted += count;
    } else {
      c[3] += count;
      p += count;
      inserted += count;
    }
  }
  // Hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h === undefined ? undefined : h[h.length - 1];
    if (prev !== undefined && c[0] - (prev[0] + prev[2]) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  const writeLine = (op, split, idx) => {
    out.push(op, split.parts[idx], split.bareLast && idx === split.count - 1 ? '\n%\n' : '\n');
  };
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first[0] - CONTEXT);
    const newStart = first[1] - (first[0] - oldStart);
    const after = Math.min(CONTEXT, n - (last[0] + last[2]));
    const oldEnd = last[0] + last[2] + after;
    const newEnd = last[1] + last[3] + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c[0]; at++) writeLine('=', sa, at);
      for (let i = 0; i < c[2]; i++) writeLine('-', sa, c[0] + i);
      for (let i = 0; i < c[3]; i++) writeLine('+', sb, c[1] + i);
      at = c[0] + c[2];
    }
    for (; at < oldEnd; at++) writeLine('=', sa, at);
  }
  return out.join('');
}
