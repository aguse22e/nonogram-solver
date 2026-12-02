// Nonogram solver: exact line solving by forward/backward dynamic programming,
// iterated to a fixed point, probing (each unknown cell tried both ways; a
// value that contradicts is ruled out, cells both trials agree on are set),
// then depth-first search that branches on whole lines: at each search node
// it picks the row or column with the fewest consistent placements and tries
// each placement in turn (falling back to a single-cell guess when every
// line has too many placements).
// Reads MAKEFUN_INPUT_DIR/<id>/puzzle.txt, writes MAKEFUN_OUTPUT_DIR/<id>/solution.txt.
// Deterministic: the search is bounded by counted work (line solves and
// search nodes), never by the wall clock, so two executions on the same set
// write the same bytes.
//
// Cell states: 0 = unknown, 1 = filled, 2 = empty.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Work budgets, counted in line solves (one solveLine call) and in search
// nodes (one placement or cell trial). Counted, not timed, so runs are
// reproducible. A single propagation is bounded, so checking the budgets
// between trials keeps the total work inside them up to one propagation.
// Probing and searching get separate per-puzzle caps, so a futile search on
// one puzzle cannot starve the probing of the puzzles after it.
const GLOBAL_WORK_BUDGET = 550000;
const PER_PUZZLE_PROBE_WORK = 120000;
const PER_PUZZLE_SEARCH_WORK = 40000;
const GLOBAL_NODE_BUDGET = 60000;
const PER_PUZZLE_NODE_BUDGET = 15000;
// Branch on a line's placements only while it has at most this many.
const MAX_PLACEMENTS_TO_BRANCH = 32;
let workUsed = 0;
let nodesUsed = 0;

// ---------------------------------------------------------------------------
// Line solver
//
// For one line of length n with block clue c[0..k-1] and known cells, decide
// for every cell whether it can be filled / can be empty in some placement
// consistent with the known cells. Four tables, all indexed [i][b]:
//   F[i][b]: prefix cells [0,i) can use the first b blocks (any last cell)
//   E[i][b]: prefix cells [0,i) can use the first b blocks and cell i-1 is
//            empty (i == 0 counts as empty, only for b == 0)
//   S[i][b]: suffix cells [i,n) can use blocks b..k-1 (any first cell)
//   G[i][b]: suffix cells [i,n) can use blocks b..k-1 and cell i is empty
// A block placed at [s, s+L) needs E[s][b] before it (separator) and
// G[s+L][b+1] after it (separator). A cell is forced when only one of
// canFill / canEmpty holds.

const MAX_N = 80;
const MAX_K = 80;
const TAB = (MAX_N + 1) * (MAX_K + 1);
const F = new Uint8Array(TAB);
const E = new Uint8Array(TAB);
const S = new Uint8Array(TAB);
const G = new Uint8Array(TAB);
const emptyPref = new Int32Array(MAX_N + 1);
const knownLine = new Int8Array(MAX_N);
const canFillMark = new Int32Array(MAX_N + 1);
const dedIdx = new Int32Array(MAX_N);
const dedVal = new Int8Array(MAX_N);
// Scratch for placement counting (same shape as F/E, but counts, capped).
const FC = new Int32Array(TAB);
const EC = new Int32Array(TAB);

// Solves one line. `clue` is the block list, `known` the line's cells.
// Returns the number of deductions written into dedIdx/dedVal, or the
// string 'contradiction' when no placement matches the known cells.
function solveLine(clue, known, n) {
  const k = clue.length;
  const W = k + 1;
  const size = (n + 1) * W;
  F.fill(0, 0, size);
  E.fill(0, 0, size);
  S.fill(0, 0, size);
  G.fill(0, 0, size);
  for (let i = 0; i < n; i++) knownLine[i] = known[i];
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (knownLine[i] === EMPTY ? 1 : 0);
  const noEmpty = (s, e) => emptyPref[e + 1] - emptyPref[s] === 0; // inclusive s..e

  F[0] = 1;
  E[0] = 1;
  for (let i = 1; i <= n; i++) {
    const row = i * W;
    const prev = (i - 1) * W;
    const cellEmpty = knownLine[i - 1] !== FILLED;
    for (let b = 0; b <= k; b++) {
      if (cellEmpty && F[prev + b]) E[row + b] = 1;
    }
    for (let b = 0; b <= k; b++) {
      let v = E[row + b];
      if (!v && b > 0) {
        const L = clue[b - 1];
        const s = i - L;
        if (s >= 0 && E[s * W + (b - 1)] && noEmpty(s, i - 1)) v = 1;
      }
      F[row + b] = v;
    }
  }
  if (!F[n * W + k]) return 'contradiction';

  S[n * W + k] = 1;
  G[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const row = i * W;
    const next = (i + 1) * W;
    const cellEmpty = knownLine[i] !== FILLED;
    for (let b = 0; b <= k; b++) {
      if (cellEmpty && S[next + b]) G[row + b] = 1;
    }
    for (let b = 0; b <= k; b++) {
      let v = G[row + b];
      if (!v && b < k) {
        const L = clue[b];
        const e = i + L;
        if (e <= n && G[e * W + (b + 1)] && noEmpty(i, e - 1)) v = 1;
      }
      S[row + b] = v;
    }
  }

  // canFill via difference marking: for each block b and each start s that
  // can host it, mark [s, s+L).
  canFillMark.fill(0, 0, n + 1);
  for (let b = 0; b < k; b++) {
    const L = clue[b];
    for (let s = 0; s + L <= n; s++) {
      if (E[s * W + b] && G[(s + L) * W + (b + 1)] && noEmpty(s, s + L - 1)) {
        canFillMark[s] += 1;
        canFillMark[s + L] -= 1;
      }
    }
  }
  let count = 0;
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += canFillMark[i];
    const canFill = run > 0;
    let canEmpty = false;
    if (knownLine[i] !== FILLED) {
      for (let b = 0; b <= k; b++) {
        if (F[i * W + b] && S[(i + 1) * W + b]) {
          canEmpty = true;
          break;
        }
      }
    }
    if (knownLine[i] === UNKNOWN) {
      if (!canFill && !canEmpty) return 'contradiction';
      if (!canFill) {
        dedIdx[count] = i;
        dedVal[count] = EMPTY;
        count++;
      } else if (!canEmpty) {
        dedIdx[count] = i;
        dedVal[count] = FILLED;
        count++;
      }
    }
  }
  return count;
}

// Counts the placements of one line consistent with its known cells, capped
// at cap + 1 (the caller only needs to know "few" versus "many").
function countPlacements(clue, known, n, cap) {
  const k = clue.length;
  const W = k + 1;
  const size = (n + 1) * W;
  const lim = cap + 1;
  FC.fill(0, 0, size);
  EC.fill(0, 0, size);
  for (let i = 0; i < n; i++) knownLine[i] = known[i];
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (knownLine[i] === EMPTY ? 1 : 0);
  const noEmpty = (s, e) => emptyPref[e + 1] - emptyPref[s] === 0;
  FC[0] = 1;
  EC[0] = 1;
  for (let i = 1; i <= n; i++) {
    const row = i * W;
    const prev = (i - 1) * W;
    const cellEmpty = knownLine[i - 1] !== FILLED;
    for (let b = 0; b <= k; b++) {
      if (cellEmpty) EC[row + b] = FC[prev + b];
    }
    for (let b = 0; b <= k; b++) {
      let v = EC[row + b];
      if (b > 0) {
        const L = clue[b - 1];
        const s = i - L;
        if (s >= 0 && EC[s * W + (b - 1)] && noEmpty(s, i - 1)) {
          v += EC[s * W + (b - 1)];
          if (v > lim) v = lim;
        }
      }
      FC[row + b] = v;
    }
  }
  return FC[n * W + k];
}

// Enumerates the placements of one line consistent with its known cells
// (at most `cap` of them). Each placement is a Uint8Array of 0/1 over the
// line, 1 = filled. Assumes the count is small.
function enumPlacements(clue, known, n, cap) {
  const k = clue.length;
  const placements = [];
  const pv = new Uint8Array(n);
  const minLen = new Int32Array(k + 1);
  for (let b = k - 1; b >= 0; b--) minLen[b] = minLen[b + 1] + clue[b] + (b < k - 1 ? 1 : 0);
  function rec(b, start) {
    if (placements.length >= cap) return;
    if (b === k) {
      for (let i = start; i < n; i++) if (known[i] === FILLED) return;
      placements.push(pv.slice());
      return;
    }
    const L = clue[b];
    const lastStart = n - minLen[b];
    for (let s = start; s <= lastStart; s++) {
      let ok = true;
      for (let i = start; i < s; i++) {
        if (known[i] === FILLED) {
          ok = false;
          break;
        }
      }
      if (!ok) break; // the gap only grows with s, so no later s works
      for (let i = s; i < s + L; i++) {
        if (known[i] === EMPTY) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      for (let i = s; i < s + L; i++) pv[i] = 1;
      if (b === k - 1) {
        let ok2 = true;
        for (let i = s + L; i < n; i++) {
          if (known[i] === FILLED) {
            ok2 = false;
            break;
          }
        }
        if (ok2) placements.push(pv.slice());
      } else if (known[s + L] !== FILLED) {
        rec(b + 1, s + L + 1);
      }
      for (let i = s; i < s + L; i++) pv[i] = 0;
      if (placements.length >= cap) return;
    }
  }
  rec(0, 0);
  return placements;
}

// ---------------------------------------------------------------------------
// Whole-grid propagation

const lineBuf = new Int8Array(MAX_N);
// Cells a propagate call deduced, in order (reset at each call).
const changedList = [];

// Copies one line of the grid into lineBuf and returns its length.
function extractLine(puzzle, grid, isRow, index) {
  const { width, height } = puzzle;
  if (isRow) {
    const base = index * width;
    for (let x = 0; x < width; x++) lineBuf[x] = grid[base + x];
    return width;
  }
  for (let y = 0; y < height; y++) lineBuf[y] = grid[y * width + index];
  return height;
}

// Propagates deductions on `grid` until a fixed point. `dirty` lists the
// line ids to (re)solve first; line id < height is a row, otherwise a column
// (id - height). Returns 'solved' | 'stuck' | 'contradiction'. Every line
// is solved after its last change, so a grid with no unknown cell left has
// every line matching its clue.
function propagate(puzzle, grid, dirty) {
  const { width, height, rows, cols } = puzzle;
  const total = height + width;
  const inQueue = new Uint8Array(total);
  const queue = [];
  let head = 0;
  changedList.length = 0;
  for (const id of dirty) {
    if (!inQueue[id]) {
      inQueue[id] = 1;
      queue.push(id);
    }
  }
  while (head < queue.length) {
    const id = queue[head++];
    inQueue[id] = 0;
    const isRow = id < height;
    const clue = isRow ? rows[id] : cols[id - height];
    const n = extractLine(puzzle, grid, isRow, isRow ? id : id - height);
    workUsed++;
    const r = solveLine(clue, lineBuf, n);
    if (r === 'contradiction') return 'contradiction';
    for (let d = 0; d < r; d++) {
      const i = dedIdx[d];
      const v = dedVal[d];
      if (isRow) {
        const cell = id * width + i;
        grid[cell] = v;
        changedList.push(cell);
        const colId = height + i;
        if (!inQueue[colId]) {
          inQueue[colId] = 1;
          queue.push(colId);
        }
      } else {
        const cell = i * width + (id - height);
        grid[cell] = v;
        changedList.push(cell);
        if (!inQueue[i]) {
          inQueue[i] = 1;
          queue.push(i);
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] === UNKNOWN) return 'stuck';
  }
  return 'solved';
}

// ---------------------------------------------------------------------------
// Probing

// One trial: `grid` copied, `cell` set to `value`, propagated. Returns
// { status, grid, changed } with `changed` the cells propagation deduced.
function trial(puzzle, grid, cell, value) {
  const g = grid.slice();
  g[cell] = value;
  const { width, height } = puzzle;
  const status = propagate(puzzle, g, [Math.floor(cell / width), height + (cell % width)]);
  return { status, grid: g, changed: changedList.slice() };
}

// Probing on `grid` (changed in place): every unknown cell tried filled and
// empty; a value that contradicts is ruled out (the other trial's grid is
// adopted), the cells both trials agree on are set, and passes repeat until
// one moves nothing. Stops at `workLimit` (counted line solves) with
// 'stuck', keeping the progress made. Returns 'solved' | 'stuck' |
// 'contradiction'.
function probe(puzzle, grid, workLimit) {
  const { width, height } = puzzle;
  const all = [];
  for (let i = 0; i < height + width; i++) all.push(i);
  let status = propagate(puzzle, grid, all);
  if (status !== 'stuck') return status;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (workUsed >= workLimit) return 'stuck';
      const a = trial(puzzle, grid, cell, FILLED);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      if (workUsed >= workLimit) return 'stuck';
      const b = trial(puzzle, grid, cell, EMPTY);
      if (b.status === 'solved') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        moved = true;
        continue;
      }
      if (b.status === 'contradiction') {
        grid.set(a.grid);
        moved = true;
        continue;
      }
      // Agreement: cells both trials deduced to the same value.
      const inB = new Set(b.changed);
      const agreed = [];
      for (const c of a.changed) {
        if (inB.has(c) && a.grid[c] === b.grid[c]) agreed.push(c);
      }
      if (agreed.length > 0) {
        const dirty = [];
        const seen = new Set();
        for (const c of agreed) {
          grid[c] = a.grid[c];
          const r = Math.floor(c / width);
          const col = height + (c % width);
          if (!seen.has(r)) {
            seen.add(r);
            dirty.push(r);
          }
          if (!seen.has(col)) {
            seen.add(col);
            dirty.push(col);
          }
        }
        const s2 = propagate(puzzle, grid, dirty);
        if (s2 !== 'stuck') return s2;
        moved = true;
      }
    }
  }
  return 'stuck';
}

// ---------------------------------------------------------------------------
// Search

// Picks the branch: the line with the fewest consistent placements among
// the lines with the fewest unknown cells. Returns null when solved,
// { kind: 'line', isRow, index, placements } when the line's placements are
// enumerable, or { kind: 'cell', cell } as a fallback.
function pickBranch(puzzle, grid) {
  const { width, height, rows, cols } = puzzle;
  // Unknown counts per line; keep the 6 most constrained lines.
  const cand = []; // { isRow, index, unknowns }
  const consider = (isRow, index, unknowns) => {
    if (unknowns === 0) return;
    cand.push({ isRow, index, unknowns });
    cand.sort((a, b) => a.unknowns - b.unknowns);
    if (cand.length > 6) cand.length = 6;
  };
  for (let y = 0; y < height; y++) {
    let u = 0;
    const base = y * width;
    for (let x = 0; x < width; x++) if (grid[base + x] === UNKNOWN) u++;
    consider(true, y, u);
  }
  for (let x = 0; x < width; x++) {
    let u = 0;
    for (let y = 0; y < height; y++) if (grid[y * width + x] === UNKNOWN) u++;
    consider(false, x, u);
  }
  if (cand.length === 0) return null;
  let best = null;
  let bestCount = Infinity;
  for (const c of cand) {
    const clue = c.isRow ? rows[c.index] : cols[c.index];
    const n = extractLine(puzzle, grid, c.isRow, c.index);
    const cnt = countPlacements(clue, lineBuf, n, MAX_PLACEMENTS_TO_BRANCH);
    if (cnt < bestCount) {
      bestCount = cnt;
      best = c;
      if (cnt <= 2) break;
    }
  }
  if (bestCount <= MAX_PLACEMENTS_TO_BRANCH && bestCount >= 2) {
    const clue = best.isRow ? rows[best.index] : cols[best.index];
    const n = extractLine(puzzle, grid, best.isRow, best.index);
    const placements = enumPlacements(clue, lineBuf, n, MAX_PLACEMENTS_TO_BRANCH + 1);
    if (placements.length >= 2 && placements.length <= MAX_PLACEMENTS_TO_BRANCH) {
      return { kind: 'line', isRow: best.isRow, index: best.index, placements };
    }
  }
  // Fallback: guess one cell of the most constrained line, filled first.
  const c = best;
  let cell = -1;
  if (c.isRow) {
    const base = c.index * width;
    for (let x = 0; x < width; x++) {
      if (grid[base + x] === UNKNOWN) {
        cell = base + x;
        break;
      }
    }
  } else {
    for (let y = 0; y < height; y++) {
      if (grid[y * width + c.index] === UNKNOWN) {
        cell = y * width + c.index;
        break;
      }
    }
  }
  return { kind: 'cell', cell };
}

// Depth-first search with propagation. `budget` caps the nodes and the work
// this puzzle may spend. Returns the solved grid, or null when a budget ran
// out.
function search(puzzle, grid, budget) {
  const pick = pickBranch(puzzle, grid);
  if (!pick) return grid; // no unknowns left: solved
  const { width, height } = puzzle;
  if (pick.kind === 'line') {
    const dirty = [];
    for (const pv of pick.placements) {
      if (budget.nodes <= 0 || workUsed >= budget.workLimit) return null;
      budget.nodes--;
      nodesUsed++;
      const trialGrid = grid.slice();
      dirty.length = 0;
      if (pick.isRow) {
        const base = pick.index * width;
        for (let x = 0; x < width; x++) {
          const v = pv[x] ? FILLED : EMPTY;
          if (trialGrid[base + x] !== v) {
            trialGrid[base + x] = v;
            dirty.push(height + x);
          }
        }
      } else {
        for (let y = 0; y < height; y++) {
          const v = pv[y] ? FILLED : EMPTY;
          if (trialGrid[y * width + pick.index] !== v) {
            trialGrid[y * width + pick.index] = v;
            dirty.push(y);
          }
        }
      }
      const status = propagate(puzzle, trialGrid, dirty);
      if (status === 'solved') return trialGrid;
      if (status === 'stuck') {
        const done = search(puzzle, trialGrid, budget);
        if (done) return done;
        if (budget.nodes <= 0 || workUsed >= budget.workLimit) return null;
      }
    }
    return null;
  }
  const cell = pick.cell;
  const row = Math.floor(cell / width);
  const col = cell % width;
  // Filled first: planted densities are around one half and above.
  for (const value of [FILLED, EMPTY]) {
    if (budget.nodes <= 0 || workUsed >= budget.workLimit) return null;
    budget.nodes--;
    nodesUsed++;
    const trialGrid = grid.slice();
    trialGrid[cell] = value;
    const status = propagate(puzzle, trialGrid, [row, height + col]);
    if (status === 'solved') return trialGrid;
    if (status === 'stuck') {
      const done = search(puzzle, trialGrid, budget);
      if (done) return done;
      if (budget.nodes <= 0 || workUsed >= budget.workLimit) return null;
    }
  }
  return null;
}

// Solves one puzzle. Always returns a grid (partial when unsolved).
function solvePuzzle(puzzle) {
  const { width, height } = puzzle;
  const grid = new Uint8Array(width * height);
  const probeLimit = Math.min(
    workUsed + PER_PUZZLE_PROBE_WORK,
    GLOBAL_WORK_BUDGET
  );
  const status = probe(puzzle, grid, probeLimit);
  if (status === 'solved') return grid;
  if (status === 'contradiction') return grid;
  const searchLimit = Math.min(
    workUsed + PER_PUZZLE_SEARCH_WORK,
    GLOBAL_WORK_BUDGET
  );
  const budget = {
    nodes: Math.min(PER_PUZZLE_NODE_BUDGET, GLOBAL_NODE_BUDGET - nodesUsed),
    workLimit: searchLimit,
  };
  if (budget.nodes <= 0 || workUsed >= searchLimit) return grid;
  const solved = search(puzzle, grid, budget);
  return solved ?? grid;
}

// ---------------------------------------------------------------------------
// I/O

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    const base = y * puzzle.width;
    for (let x = 0; x < puzzle.width; x++) row += grid[base + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

for (const id of readdirSync(INPUT_DIR).sort()) {
  const puzzle = readPuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(puzzle);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(puzzle, grid));
}
