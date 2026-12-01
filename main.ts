// Geometry-derived cubie moves, two-phase upper bounds, and optimal HTM search.
// Pattern databases and the phase-two perimeter are rebuilt on each run.
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const faces = 'URFDLB';
const suffixes = ['', '2', "'"];
const inverseMove = m => m + 2 - 2 * (m % 3);
const normal = [[0,1,0], [1,0,0], [0,0,1], [0,-1,0], [-1,0,0], [0,0,-1]];
const right = [[1,0,0], [0,0,-1], [1,0,0], [1,0,0], [0,0,1], [-1,0,0]];
const down = [[0,0,1], [0,-1,0], [0,-1,0], [0,0,-1], [0,-1,0], [0,-1,0]];
const dot = (a, b) => a[0]*b[0] + a[1]*b[1] + a[2]*b[2];
const cross = (a, b) => [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]];

const corners = [], edges = [];
for (const y of [1, -1, 0]) for (const x of [-1, 0, 1]) for (const z of [-1, 0, 1]) {
  const point = [x,y,z];
  const stickers = [0,3,2,5,1,4].filter(f => dot(point, normal[f]) === 1);
  if (stickers.length === 3) {
    const [a,b,c] = stickers;
    if (dot(cross(normal[a], normal[b]), normal[c]) < 0) [stickers[1], stickers[2]] = [c,b];
    corners.push(stickers);
  } else if (stickers.length === 2) edges.push(stickers);
}
const facelets = layout => layout.map(stickers => {
  const point = [0,0,0].map((_, i) => stickers.reduce((sum,f) => sum + normal[f][i], 0));
  return stickers.map(f => f*9 + 3*(1 + dot(point, down[f])) + 1 + dot(point, right[f]));
});

function mapping(layout, faceMap) {
  return layout.map(stickers => {
    const mapped = stickers.map(f => faceMap[f]);
    const to = layout.findIndex(other => mapped.every(f => other.includes(f)));
    return [to, layout[to].indexOf(mapped[0])];
  });
}

const turnMaps = normal.map(axis => normal.map(v => {
  return normal.findIndex(w => dot(w, axis) === dot(v, axis)
    && (Math.abs(dot(v, axis)) === 1 || dot(cross(v, w), axis) === -1));
}));

function solved(n, base) {
  return Uint8Array.from({ length: n }, (_, i) => i * base);
}

function multiply(a, b, base) {
  return b.map(value => {
    const piece = a[(value / base) | 0];
    return piece - piece % base + (piece + value) % base;
  });
}

function movePieces(layout) {
  const base = layout[0].length;
  return turnMaps.flatMap((map, face) => {
    const quarter = solved(layout.length, base);
    mapping(layout, map).forEach(([to, orient], from) => {
      if (layout[from].includes(face)) quarter[to] = from * base + orient;
    });
    const half = multiply(quarter, quarter, base);
    return [quarter, half, multiply(half, quarter, base)];
  });
}

const cm = movePieces(corners), em = movePieces(edges);

function readPieces(text, layout) {
  return Uint8Array.from(facelets(layout), indices => {
    const letters = indices.map(i => faces.indexOf(text[i]));
    const piece = layout.findIndex(other => letters.every(f => other.includes(f)));
    return piece * letters.length + letters.indexOf(layout[piece][0]);
  });
}

function inverse(pieces, base) {
  const result = new Uint8Array(pieces.length);
  pieces.forEach((v, i) => { result[(v / base) | 0] = i * base + (base - v % base) % base; });
  return result;
}

function orient(pieces, base) {
  let value = 0;
  for (let i = pieces.length - 2; i >= 0; i--) value = value * base + pieces[i] % base;
  return value;
}

function digits(value, n, base) {
  const a = new Uint8Array(n);
  let sum = 0;
  for (let i = 0; i < n-1; i++) {
    a[i] = value % base;
    sum += a[i];
    value = (value / base) | 0;
  }
  a[n-1] = (base - sum % base) % base;
  return a;
}

const sliceMasks = [], maskIndex = new Uint16Array(4096);
for (let mask = 4095; mask >= 0; mask--) {
  let count = 0;
  for (let v = mask; v; v &= v - 1) count++;
  if (count === 4) {
    maskIndex[mask] = sliceMasks.length;
    sliceMasks.push(mask);
  }
}
const slice = edges => maskIndex[edges.reduce((mask, v, i) => mask | (+(v >= 16) << i), 0)];
const TWISTS = 2187, FLIPS = 2048, SLICES = 495;
const PHASE_ONE_LIMIT = 9, PHASE_ONE_DIAMETER = 12;

function transitions(size, moves, transform, Type = Uint16Array) {
  const table = new Type(size * moves.length);
  for (let i = 0; i < size; i++) {
    const step = transform(i);
    for (let m = 0; m < moves.length; m++) table[i*moves.length+m] = step(moves[m]);
  }
  return table;
}

function orientations(size, moves, base) {
  return transitions(size, moves, i => {
    const a = digits(i, moves[0].length, base);
    return m => orient(m.map(v => a[(v / base) | 0] + v % base), base);
  });
}

const twistMove = orientations(TWISTS, cm, 3);
const flipMove = orientations(FLIPS, em, 2);
const sliceMove = transitions(SLICES, em, i => m => {
  let mask = 0;
  for (let j = 0; j < 12; j++) mask |= ((sliceMasks[i] >> (m[j] >> 1)) & 1) << j;
  return maskIndex[mask];
});

function conjugate(pieces, map, base, direction) {
  const result = new Uint8Array(pieces.length);
  for (let i = 0; i < pieces.length; i++) {
    const v = pieces[i], [to, shift] = map[i], [piece, pieceShift] = map[(v / base) | 0];
    result[to] = piece * base + (2*base + shift - pieceShift + direction*(v % base)) % base;
  }
  return result;
}

const symmetryMaps = [];
for (const up of [0,3]) for (const front of [2,1,5,4]) for (const side of [1,-1]) {
  const n = cross(normal[up], normal[front]);
  const r = normal.findIndex(v => dot(n,v) === side);
  symmetryMaps.push([up,r,front,(up+3)%6,(r+3)%6,(front+3)%6]);
}

const twistSym = new Uint16Array(16 * TWISTS);
for (let s = 0; s < 16; s++) {
  const map = mapping(corners, symmetryMaps[s]);
  for (let t = 0; t < TWISTS; t++) {
    const from = digits(t,8,3), to = new Uint8Array(8);
    for (let i = 0; i < 8; i++) to[map[i][0]] = s%2 ? (3 - from[i])%3 : from[i];
    twistSym[s*TWISTS+t] = orient(to,3);
  }
}

const twistStep = new Uint16Array(TWISTS*18*16);
for (let i = 0; i < twistMove.length; i++) for (let s = 0; s < 16; s++) {
  twistStep[i*16+s] = twistSym[s*TWISTS+twistMove[i]];
}

function phaseOneTable(limit) {
  const flips = new Uint16Array(16 * FLIPS);
  const slices = new Uint16Array(16 * SLICES);
  const sliceShift = new Uint16Array(16 * SLICES);
  for (let s = 0; s < 16; s++) {
    const e = mapping(edges, symmetryMaps[s]);
    for (let f = 0; f < FLIPS; f++) {
      let mask = 0;
      for (let i = 0; i < 11; i++) mask |= ((f >> i) & 1) << e[i][0];
      // The omitted final flip is the parity of the other eleven.
      let parity = 0;
      for (let v = f; v; v &= v-1) parity ^= 1;
      flips[s*FLIPS+f] = (mask | (parity << e[11][0])) & 2047;
    }
    let sliceOffset = 0;
    for (let i = 8; i < 12; i++) sliceOffset |= e[i][1] << e[i][0];
    for (let j = 0; j < SLICES; j++) {
      let mask = 0, shift = sliceOffset;
      for (let i = 0; i < 12; i++) if (sliceMasks[j] & (1 << i)) {
        mask |= 1 << e[i][0];
        shift ^= e[8][1] << e[i][0];
      }
      slices[s*SLICES+j] = maskIndex[mask];
      sliceShift[s*SLICES+j] = shift & 2047;
    }
  }

  return orbitTable(SLICES * FLIPS, (raw,s) => {
    const f = raw & 2047, j = raw >>> 11;
    return (slices[s*SLICES+j] << 11) | (flips[s*FLIPS+f] ^ sliceShift[s*SLICES+j]);
  }, (raw,m) => (sliceMove[(raw >>> 11)*18+m] << 11) | flipMove[(raw & 2047)*18+m], twistSym, limit, 10_000_000);
}

function orbitTable(size, transform, move, twists, limit, queueSize) {
  const classes = new Uint32Array(size);
  const reps = [], stabilizers = [];
  const invert = symmetryMaps.map(a => symmetryMaps.findIndex(b => a.every((f,i) => b[f] === i)));
  // Store the symmetry taking each raw coordinate back to its representative.
  for (let raw = 0; raw < size; raw++) {
    if (classes[raw]) continue;
    const same = [];
    const base = (reps.length + 1) * 16;
    for (let s = 0; s < 16; s++) {
      const to = transform(raw,s);
      if (!classes[to]) classes[to] = base + invert[s];
      if (s && to === raw) same.push(s * TWISTS);
    }
    reps.push(raw);
    stabilizers.push(same);
  }
  for (let i = 0; i < size; i++) classes[i] -= 16;

  const repMove = new Uint32Array(reps.length*18);
  for (let i = 0; i < reps.length; i++) for (let m = 0; m < 18; m++) {
    repMove[i*18+m] = classes[move(reps[i],m)];
  }

  // Unknown entries have a lower bound of limit + 1.
  const distance = new Uint8Array(reps.length * TWISTS).fill(limit + 1);
  const queue = new Uint32Array(queueSize);
  let head = 0, tail = 1;
  distance[0] = 0;
  for (let depth = 1; depth <= limit; depth++) {
    const end = tail;
    queue.subarray(head,end).sort();
    while (head < end) {
      const rep = (queue[head] / TWISTS) | 0;
      const base = rep*TWISTS;
      let stop = head + 1;
      while (stop < end && queue[stop] < base+TWISTS) stop++;
      const row = rep*18;
      for (let m = 0; m < 18; m++) {
        const pair = repMove[row+m];
        const nextRep = pair >>> 4, nextBase = nextRep*TWISTS;
        const step = 16*m + (pair & 15);
        const stable = stabilizers[nextRep];
        for (let i = head; i < stop; i++) {
          const t = twistStep[(queue[i]-base)*288+step];
          const next = nextBase+t;
          if (distance[next] !== limit+1) continue;
          distance[next] = depth;
          if (depth < limit) queue[tail++] = next;
          for (let k = 0; k < stable.length; k++) {
            const other = nextBase+twists[stable[k]+t];
            if (distance[other] !== limit+1) continue;
            distance[other] = depth;
            if (depth < limit) queue[tail++] = other;
          }
        }
      }
      head = stop;
    }
  }
  if (tail > queue.length) throw new Error('Pattern queue capacity exceeded');
  return { classes, twists, distance, repMove };
}

const phaseTwo = [0,1,2,4,7,9,10,11,13,16];
const p2Moves = phaseTwo.length;
const factorial = [1,1,2,6,24,120,720,5040,40320];

// Factor the eight-piece rank into an ordered prefix and a relative suffix.
const prefixRank = new Uint16Array(4096), suffixRank = new Uint8Array(4096);
for (let i = 0; i < 8; i++) for (let j = 0; j < 8; j++) {
  if (i===j) continue;
  for (let k = 0; k < 8; k++) {
    if (k===i || k===j) continue;
    for (let l = 0; l < 8; l++) {
      if (l===i || l===j || l===k) continue;
      const key = i | (j<<3) | (k<<6) | (l<<9);
      const b = j-(i<j), c = k-(i<k)-(j<k), d = l-(i<l)-(j<l)-(k<l);
      prefixRank[key] = (((i*7+b)*6+c)*5+d)*24;
      suffixRank[key] = 6*((i>j)+(i>k)+(i>l))+2*((j>k)+(j>l))+(k>l);
    }
  }
}
function rank(a) {
  const first = a[0] | (a[1]<<3) | (a[2]<<6) | (a[3]<<9);
  if (a.length === 4) return suffixRank[first];
  return prefixRank[first]+suffixRank[a[4] | (a[5]<<3) | (a[6]<<6) | (a[7]<<9)];
}

function unrank(value, n) {
  const remaining = Array.from({length:n}, (_,i) => i);
  return Uint8Array.from({length:n}, (_,i) => {
    const unit = factorial[n-i-1];
    const index = (value / unit) | 0;
    value %= unit;
    return remaining.splice(index,1)[0];
  });
}

function permutationMoves(n, from, base, moves) {
  const perms = phaseTwo.map(m => moves[m].slice(from, from+n).map(v => ((v / base) | 0) - from));
  return transitions(factorial[n], perms, i => {
    const a = unrank(i,n);
    return p => rank(p.map(v => a[v]));
  });
}

function permutationDistance(a, b) {
  const distance = new Uint8Array(a.length * 24 / p2Moves).fill(255);
  const queue = new Uint32Array(distance.length);
  let tail = 1;
  distance[0] = 0;
  for (let head = 0; head < tail; head++) {
    const i = queue[head], depth = distance[i]+1;
    const x = ((i/24)|0)*p2Moves, y = (i%24)*p2Moves;
    for (let m = 0; m < p2Moves; m++) {
      const next = 24*a[x+m]+b[y+m];
      if (distance[next] !== 255) continue;
      distance[next] = depth;
      queue[tail++] = next;
    }
  }
  return distance;
}

function legal(previous, move) {
  const a = (previous/3)|0, b = (move/3)|0;
  return previous < 0 || (a !== b && a-3 !== b);
}

const allowed = Array.from({length:19}, (_,i) => Array.from({length:18}, (_,m) => m).filter(m => legal(i-1,m)));
const allowedTwo = allowed.map(moves => phaseTwo.map((m,i) => moves.includes(m) ? i : -1).filter(i => i >= 0));

const cpMove = permutationMoves(8,0,3,cm);
const epMove = permutationMoves(8,0,2,em);
const spMove = permutationMoves(4,8,2,em);
const cpDistance = permutationDistance(cpMove,spMove);
const epDistance = permutationDistance(epMove,spMove);

const {classes, twists, distance, repMove} = phaseOneTable(PHASE_ONE_LIMIT);

function phaseOneBound(t, f, s) {
  const pair = classes[(s << 11) | f];
  return distance[(pair >>> 4)*TWISTS+twists[(pair & 15)*TWISTS+t]];
}

function coordinates(c,e) {
  return [orient(c,3),orient(e,2),slice(e)];
}

let cycles;
function edgeCycles() {
  // R2 F2 R2 and U2 commute on the corners and slice. On the other
  // edges, their commutator cycles three positions.
  const seed = [4,7,4,1,4,7,4,1];
  let effect = solved(12,2);
  for (const m of seed) effect = multiply(effect,em[m],2);
  const a = effect.findIndex((v,i) => v !== i*2), b = effect[a]>>1, c = effect[b]>>1;
  const words = new Array(512);
  const queue = [];
  function add(a,b,c,word) {
    const key = (a<<6)|(b<<3)|c;
    if (words[key]) return;
    words[key] = words[(b<<6)|(c<<3)|a] = words[(c<<6)|(a<<3)|b] = word;
    queue.push([a,b,c,word]);
  }
  add(a,b,c,seed);
  for (let i = 0; i < queue.length; i++) {
    const [a,b,c,word] = queue[i];
    for (const m of phaseTwo) {
      const p = em[m];
      add(p[a]>>1,p[b]>>1,p[c]>>1,[m,...word,inverseMove(m)]);
    }
  }
  return words;
}

function finishConstructively(c,e,s,path) {
  let h = cpDistance[c*24+s];
  while (h) {
    for (let m = 0; m < p2Moves; m++) {
      const nextC = cpMove[c*p2Moves+m], nextS = spMove[s*p2Moves+m];
      if (cpDistance[nextC*24+nextS] !== h-1) continue;
      path.push(phaseTwo[m]);
      c = nextC;
      e = epMove[e*p2Moves+m];
      s = nextS;
      h--;
      break;
    }
  }
  // The remaining edge permutation is even. A three-cycle fixes one
  // misplaced edge without disturbing any edge already in place.
  if (e && !cycles) cycles = edgeCycles();
  const perm = unrank(e,8);
  for (let a = 0; a < 8; a++) {
    if (perm[a] === a) continue;
    const b = perm.indexOf(a);
    const c = perm.findIndex((v,i) => v !== i && i !== a && i !== b);
    path.push(...cycles[(a<<6)|(b<<3)|c]);
    [perm[a],perm[b],perm[c]] = [perm[b],perm[c],perm[a]];
  }
  return path;
}
function fallback(c,e) {
  const path = [];
  function enter(t,f,s,left,last) {
    const bound = phaseOneBound(t,f,s);
    if (!bound) return true;
    if (bound > left) return false;
    const known = bound <= PHASE_ONE_LIMIT;
    for (const m of known ? allowed[0] : allowed[last+1]) {
      const tt=twistMove[t*18+m], ff=flipMove[f*18+m], ss=sliceMove[s*18+m];
      if (known && phaseOneBound(tt,ff,ss) !== bound-1) continue;
      path.push(m);
      if (enter(tt,ff,ss,left-1,m)) return true;
      path.pop();
    }
    return false;
  }
  // The table is exact through depth nine. Complete the last three layers by search.
  const [t,f,s] = coordinates(c,e);
  let depth=phaseOneBound(t,f,s);
  while (depth<=PHASE_ONE_DIAMETER && !enter(t,f,s,depth,-1)) depth++;
  if (depth>PHASE_ONE_DIAMETER) throw new Error('Phase one diameter exceeded');
  for (const m of path) {
    c = multiply(c,cm[m],3);
    e = multiply(e,em[m],2);
  }
  const cp = rank(c.map(v => v/3)), ep = rank(e.slice(0,8).map(v => v/2));
  const sp = rank(e.slice(8).map(v => v/2-8));
  let quota = 1_000_000;
  const phaseOneLength = path.length;
  function finish(c,e,s,left,last) {
    if (!c && !e && !s) return true;
    if (cpDistance[c*24+s] > left || epDistance[e*24+s] > left) return false;
    for (const i of allowedTwo[last+1]) {
      if (--quota < 0) return true;
      const m = phaseTwo[i];
      path.push(m);
      if (finish(cpMove[c*p2Moves+i],epMove[e*p2Moves+i],spMove[s*p2Moves+i],left-1,m)) return true;
      path.pop();
    }
    return false;
  }
  for (let depth = Math.max(cpDistance[cp*24+sp],epDistance[ep*24+sp]); !finish(cp,ep,sp,depth,-1); depth++) {}
  if (quota >= 0) return path;
  path.length = phaseOneLength;
  return finishConstructively(cp,ep,sp,path);
}

// The process grader supplies mount aliases. Local arguments take precedence.
const input = process.argv[2] ?? process.env.MAKEFUN_INPUT_DIR ?? '/input';
const output = process.argv[3] ?? process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const jobs = [];
function save(job, moves) {
  const reduced = [];
  for (let m of moves) {
    const f = (m/3)|0, last = reduced.at(-1), prev = reduced.at(-2);
    if (last !== undefined && (last/3|0) === f) {
      reduced.pop();
      const p = (m%3+last%3+2)%4;
      if (p) reduced.push(f*3+p-1);
    } else if (prev !== undefined && (prev/3|0) === f && Math.abs((last/3|0)-f)===3) {
      reduced.pop();
      reduced.pop();
      const p = (m%3+prev%3+2)%4;
      if (p) reduced.push(f*3+p-1);
      reduced.push(last);
    } else reduced.push(m);
  }
  if (job.best && reduced.length >= job.best.length) return;
  let c=job.c, e=job.e;
  for (const m of reduced) {
    c=multiply(c,cm[m],3);
    e=multiply(e,em[m],2);
  }
  if (!c.every((v,i)=>v===i*3) || !e.every((v,i)=>v===i*2)) {
    if (job.best) return;
    throw new Error('Invalid fallback for '+job.id);
  }
  moves = reduced;
  job.best = moves;
  const text = moves.map(m => faces[(m/3)|0]+suffixes[m%3]).join(' ');
  const dir = join(output,job.id);
  mkdirSync(dir,{recursive:true});
  writeFileSync(join(dir,'solution.txt'),text+'\n');
}

for (let i = 1; i <= 10; i++) {
  const id = 'i'+String(i).padStart(3,'0');
  const text = readFileSync(join(input,id,'cube.txt'),'utf8').trim();
  const c = readPieces(text,corners), e = readPieces(text,edges);
  const job = { id, c, e, best: null };
  save(job,fallback(c,e));
  jobs.push(job);
}

const axes = [[0,1,2,3,4,5], [1,2,0,4,5,3], [2,0,1,5,3,4]];
const axisCorners = axes.map(a => mapping(corners,a));
const axisEdges = axes.map(a => mapping(edges,a));
const frameMove = new Uint8Array(3*16*18);
const frameAfter = new Uint8Array(256);
for (let s = 0; s < 16; s++) {
  for (let k = 0; k < 16; k++) {
    frameAfter[s*16+k] = symmetryMaps.findIndex(a => a.every((f,i) => f === symmetryMaps[k][symmetryMaps[s][i]]));
  }
  for (let a = 0; a < 3; a++) for (let m = 0; m < 18; m++) {
    const v = symmetryMaps[s][axes[a][(m/3)|0]]*3 + m%3;
    frameMove[(a*16+s)*18+m] = s%2 ? inverseMove(v) : v;
  }
}
function start(c,e) {
  return axes.map((_,a) => {
    const [t,f,j] = coordinates(conjugate(c,axisCorners[a],3,1),conjugate(e,axisEdges[a],2,1));
    const p = classes[(j<<11)|f], tw = twists[(p&15)*TWISTS+t];
    return [p,tw,distance[(p>>>4)*TWISTS+tw]];
  });
}

// A phase-two key spans 36 bits. Store its high nibble with the
// route's decimal move indices and its length.
const phaseTwoTail = 7;
function phaseTwoPerimeter() {
  const keys = new Uint32Array(1<<21), words = new Uint32Array(keys.length);
  const mask = keys.length-1;
  function address(lo,hi) {
    let index = Math.imul(lo,0x9e3779b9) ^ Math.imul(hi,0x85ebca6b);
    index = (index ^ (index>>>16)) & mask;
    while (words[index] && (keys[index] !== lo || words[index]>>>28 !== hi)) index = (index+1)&mask;
    return index;
  }
  function visit(c,e,s,word,depth,last) {
    const key = (c*40320+e)*24+s, lo = key>>>0, hi = (key/4294967296)|0;
    const at = address(lo,hi), old = words[at]&15;
    if (!old || old > depth+1) {
      keys[at] = lo;
      words[at] = (hi<<28)|(word<<4)|(depth+1);
    }
    if (depth===phaseTwoTail) return;
    for (const i of allowedTwo[last+1]) {
      visit(cpMove[c*p2Moves+i],epMove[e*p2Moves+i],spMove[s*p2Moves+i],
        10*word+i,depth+1,phaseTwo[i]);
    }
  }
  visit(0,0,0,0,0,-1);
  return (c,e,s) => {
    const key = (c*40320+e)*24+s;
    return (words[address(key>>>0,(key/4294967296)|0)]&0xfffffff)-1;
  };
}

function makePremoves(max) {
  const ranges = Array.from({length:max+1},()=>[]);
  const corner = new Uint8Array(810_000*8), edge = new Uint8Array(810_000*12);
  const code = new Uint32Array(810_000);
  let count = 0;
  function visit(c,e,word,depth,last) {
    const row = count++;
    corner.set(c,row*8);
    edge.set(e,row*12);
    code[row] = word;
    ranges[depth].push(row);
    if (depth === max) return;
    // Sample one eighth of the longest prefix layer, using a fixed word hash.
    if (depth === 5 && (Math.imul(word^(word>>>11),0x9e3779b9)>>>29)) return;
    for (const m of allowed[last+1]) {
      if (!depth && phaseTwo.includes(m)) continue;
      visit(multiply(c,cm[m],3),multiply(e,em[m],2),(word<<5)|m,depth+1,m);
    }
  }
  visit(solved(8,3),solved(12,2),0,0,-1);
  if (count > code.length) throw new Error('Premove capacity exceeded');
  return {corner,edge,code,ranges};
}

// All short routes from a phase-one quotient back to its subgroup, in the
// representative frame. Distinct routes can leave different permutations.
const phaseOneTail = 6;
// Corner slots are followed by edge slots in the permutation rows.
const permSources = new Uint8Array(18*20);
for (let m = 0; m < 18; m++) {
  for (let i = 0; i < 8; i++) permSources[20*m+i] = (cm[m][i]/3)|0;
  for (let i = 0; i < 12; i++) permSources[20*m+8+i] = 8+(em[m][i]>>1);
}
const permFrame = new Uint8Array(16*20), permUnframe = new Uint8Array(16*20);
for (let s = 0; s < 16; s++) {
  const c = mapping(corners,symmetryMaps[s]), e = mapping(edges,symmetryMaps[s]);
  for (let i = 0; i < 20; i++) {
    const next = i < 8 ? c[i][0] : 8+e[i-8][0];
    permFrame[20*s+i] = next;
    permUnframe[20*s+next] = i;
  }
}
function phaseOnePerimeter() {
  const keys = new Uint32Array(1 << 19), heads = new Uint32Array(keys.length);
  const words = new Uint32Array(500_000), links = new Uint32Array(words.length);
  const mask = keys.length - 1;
  const cornerSources = new Uint32Array(words.length);
  const edgeSources = new Float64Array(words.length);
  let count = 1;
  function slot(key) {
    let h = Math.imul(key, 0x9e3779b9);
    h = (h ^ (h >>> 16)) & mask;
    while (keys[h] && keys[h] !== key) h = (h + 1) & mask;
    return h;
  }
  function visit(t,f,s,word,depth,last) {
    const pair = classes[(s << 11) | f];
    if ((pair & 15) === 0) {
      const key = ((pair >>> 4) * TWISTS + t) * 7 + depth + 1;
      const h = slot(key);
      if (count >= words.length) throw Error('Phase one perimeter capacity exceeded');
      keys[h] = key;
      words[count] = word;
      // Record where each corner and edge comes from after the route.
      let c = 0, e = 0;
      for (let i = 0; i < 20; i++) {
        let loc = i;
        // Compose the backward route's source maps in reverse move order.
        for (let k = depth-1; k >= 0; k--) loc = permSources[20*((word >>> (5*k)) & 31)+loc];
        if (i < 8) c |= loc << (4*i);
        else e += (loc-8) * 2**(4*(i-8));
      }
      cornerSources[count] = c;
      edgeSources[count] = e;
      links[count] = heads[h];
      heads[h] = count++;
    }
    if (depth === phaseOneTail) return;
    for (const m of allowed[last + 1]) {
      if (!depth && phaseTwo.includes(m)) continue;
      visit(twistMove[t*18+m], flipMove[f*18+m], sliceMove[s*18+m],
        (word << 5) | inverseMove(m), depth + 1, m);
    }
  }
  visit(0,0,0,0,0,-1);
  return { words, links, cornerSources, edgeSources, head(p,t,d) { return heads[slot(((p >>> 4)*TWISTS+t)*7+d+1)]; } };
}

function improveTwoPhase(jobs, limit) {
  const inH = new Uint8Array(18);
  for (const m of phaseTwo) inH[m] = 1;
  const finishWord = phaseTwoPerimeter();
  const tailOne = phaseOnePerimeter();
  const undoFrame = new Uint8Array(16*18);
  for (let s = 0; s < 16; s++) for (let m = 0; m < 18; m++) undoFrame[s*18+frameMove[s*18+m]] = m;
  const {corner,edge,code,ranges} = makePremoves(6);
  const pools = jobs.map(() => []);
  function buildVariants(job, lengths, cap, minBound, maxBound) {
    // Each pair stores a premove row, its frame and length, and the
    // normalized phase-one coordinates. Keep the smallest bounds first.
    const options = Array.from({length:PHASE_ONE_LIMIT+2},()=>[]);
    const frames = [];
    for (const reversed of [false,true]) {
      const c = reversed ? inverse(job.c,3) : job.c, e = reversed ? inverse(job.e,2) : job.e;
      for (let axis = 0; axis < 3; axis++) {
        const c0 = conjugate(c,axisCorners[axis],3,1), e0 = conjugate(e,axisEdges[axis],2,1);
        const frame = frames.length << 23;
        frames.push({c0,e0,axis,reversed});
        const cf = c0.map(v=>v/3), co = c0.map(v=>v%3), ef = e0.map(v=>v>>1);
        for (const len of lengths) {
          const buckets = len<4 ? options : options.map(()=>[]);
          const rows=ranges[len], stride=Math.max(1,Math.ceil(rows.length/cap));
          for (let k=0;k<rows.length;k+=stride) {
            const row=rows[k], cb=row*8, eb=row*12;
            let t=0, f=0, sm=0;
            for (let i=6;i>=0;i--) t=3*t+(corner[cb+cf[i]]+co[i])%3;
            for (let i=0;i<12;i++) {
              const piece=edge[eb+ef[i]];
              f|=((piece^e0[i])&1)<<i;
              sm|=+(piece>=16)<<i;
            }
            const p=classes[(maskIndex[sm]<<11)|(f&2047)], tw=twists[(p&15)*TWISTS+t];
            const bound=distance[(p>>>4)*TWISTS+tw];
            if (bound<minBound || bound>maxBound) continue;
            const bucket=buckets[bound];
            if (len<4 || bucket.length<7000) bucket.push(row|(len<<20)|frame|(bound<<26),p|(tw<<20));
          }
          if (len>=4) {
            let remaining=7000;
            for (let h=0;h<buckets.length && remaining;h++) {
              const length=Math.min(remaining,buckets[h].length);
              for (let i=0;i<length;i++) options[h].push(buckets[h][i]);
              remaining-=length;
            }
          }
        }
      }
    }
    const variants=new Uint32Array(options.reduce((size,bucket)=>size+bucket.length,0));
    let index=0;
    for (const bucket of options) {
      variants.set(bucket,index);
      index+=bucket.length;
    }
    return {variants,frames};
  }
  const path = [];
  let work, depth, max, frame, premoves, job, suffix, stateDepth;
  const states = new Uint8Array(20*24);
  const cornerOrder = new Uint8Array(8), edgeOrder = new Uint8Array(8), sliceOrder = new Uint8Array(4);
  function finish(c,e,s,left,last) {
    if (cpDistance[c*24+s] > left || epDistance[e*24+s] > left) return false;
    const hit = finishWord(c,e,s);
    if (hit >= 0) {
      const length = hit&15;
      if (length > left) return false;
      let word = hit>>>4;
      for (let i=0;i<length;i++) {
        path.push(inverseMove(phaseTwo[word%10]));
        word = (word/10)|0;
      }
      return true;
    }
    if (left <= phaseTwoTail) return false;
    for (const i of allowedTwo[last+1]) {
      if (--work < 0) return true;
      const m = phaseTwo[i];
      path.push(m);
      if (finish(cpMove[c*p2Moves+i],epMove[e*p2Moves+i],spMove[s*p2Moves+i],left-1,m)) return true;
      path.pop();
    }
    return false;
  }
  function reach(p,t,left,last) {
    const prefix = path.length;
    if (stateDepth >= prefix && prefix) stateDepth = prefix-1;
    if (left <= phaseOneTail) {
      // Replay the shared prefix only on a perimeter hit. Apply the
      // cached source maps while extracting the phase-two permutations.
      if (--work < 0) return true;
      const moveFrame = (p & 15)*18, slots = (p & 15)*20;
      const head = tailOne.head(p,t,left);
      if (!head) return false;
      while (stateDepth < prefix) {
        const step = path[stateDepth]*20, from = stateDepth++*20, to = from+20;
        for (let k=0;k<20;k++) states[to+k] = states[from+permSources[step+k]];
      }
      const base = prefix*20;
      for (let i = head; i; i = tailOne.links[i]) {
        const word = tailOne.words[i];
        if (left && last >= 0 && ((undoFrame[moveFrame+(word&31)]/3)|0) === ((last/3)|0)) continue;
        work -= 22;
        if (work < 0) return true;
        const tail = Math.min(10,max-depth-premoves);
        if (tail < 0) return true;

        const cw = tailOne.cornerSources[i], ew = tailOne.edgeSources[i];
        const lo = ew|0, hi = (ew/4294967296)|0;
        for (let k=0;k<4;k++) {
          const slot = permFrame[slots+16+k]-8;
          const from = slot < 8 ? (lo >>> (slot*4))&15 : (hi >>> ((slot-8)*4))&15;
          sliceOrder[k] = states[base+permUnframe[slots+8+from]]-8;
        }
        const sp = rank(sliceOrder);
        for (let k=0;k<8;k++) {
          const slot = permFrame[slots+k];
          cornerOrder[k] = states[base+permUnframe[slots+((cw >>> (slot*4))&15)]];
        }
        const cp = rank(cornerOrder);
        if (cpDistance[cp*24+sp] > tail) continue;
        for (let k=0;k<8;k++) {
          const slot = permFrame[slots+8+k]-8;
          const from = slot < 8 ? (lo >>> (slot*4))&15 : (hi >>> ((slot-8)*4))&15;
          edgeOrder[k] = states[base+permUnframe[slots+8+from]];
        }
        const ep = rank(edgeOrder);
        if (finish(cp,ep,sp,tail,-1) && work >= 0) {
          const ending = path.slice(prefix);
          path.length = prefix;
          for (let j = 0, bits = word; j < left; j++, bits >>>= 5) path.push(undoFrame[moveFrame+(bits&31)]);
          let answer = path.concat(ending,suffix).map(m => 3*axes[frame.axis].indexOf((m/3)|0)+m%3);
          if (frame.reversed) answer = answer.reverse().map(inverseMove);
          save(job,answer);
          max = job.best.length-1;
          path.length = prefix;
        }
        if (work < 0) return true;
      }
      return false;
    }
    const a = (p>>>4)*18, f = (p&15)*18, b = t*288, rem = left-1;
    const moves = allowed[last+1];
    work -= moves.length;
    if (work < 0) return true;
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i];
      if (!rem && inH[m]) continue;
      const k = frameMove[f+m], np = repMove[a+k], sym = np&15;
      const nt = twistStep[b+k*16+sym];
      if (distance[(np>>>4)*TWISTS+nt] > rem) continue;
      path.push(m);
      if (reach((np&~15)|frameAfter[(p&15)*16+sym],nt,rem,m)) return true;
      path.pop();
    }
    return false;
  }

  // Search shallow phase-one paths across axes before spending deeper probes.
  const stages = [
    [0,0,2_000_000,10_000],
    [0,1,4_000_000,60_000],
    [0,2,12_000_000,220_000],
    [1,0,10_000_000,4_000],
    [0,3,16_000_000,500_000],
    [1,1,22_000_000,12_000],
    [2,0,25_000_000,5_000],
    [3,0,28_000_000,8_000],
    [2,1,30_000_000,14_000],
    [1,2,35_000_000,20_000],
    [4,0,45_000_000,9_000],
    [0,4,16_000_000,700_000],
    [3,1,32_000_000,18_000],
    [2,2,28_000_000,25_000],
    [4,1,30_000_000,14_000],
    [5,0,25_000_000,10_000],
    [1,3,20_000_000,32_000],
    [0,5,16_000_000,1_200_000],
    [5,1,22_000_000,15_000],
    [6,0,32_000_000,10_000],
    [6,1,22_000_000,12_000]
  ];
  const finalPass = stages.length;
  stages.push(
    [2,3,25_000_000,48_000],
    [1,4,20_000_000,100_000],
    [3,2,28_000_000,30_000],
    [4,2,25_000_000,20_000],
    [5,2,20_000_000,18_000],
    [6,2,20_000_000,16_000]
  );
  const lastStage=new Map(stages.map(([pre],i)=>[pre,i]));
  for (let stage=0;stage<stages.length;stage++) {
    const [pre,slack,budget,probe]=stages[stage];

    if (limit <= 0) break;
    const weights=jobs.map(j=>{
      if (j.best.length<=15 || stage>=finalPass && j.best.length<=17 || pre>=3 && j.best.length<17 || pre===6 && j.best.length<18) return 0;
      return j.best.length<=16 ? 1 : j.best.length===17 ? 2 : 5;
    });
    const total=weights.reduce((a,b)=>a+b,0);
    for (let i=0;i<jobs.length && total;i++) {
      job = jobs[i];
      if (!weights[i] || limit<=0) continue;
      if (!pools[i][pre]) {
        const lengths=[[0],[1,2],[3],[4],[5],[4],[6]][pre];
        const bounds=[10,10,9,8,7,9,7][pre];
        pools[i][pre]=buildVariants(job,lengths,pre===6 ? 160_000 : pre===4 && total>15 ? 90_000 : Infinity,pre===5 ? 9 : 0,bounds);
      }
      let allot = Math.min(Math.floor(budget*weights[i]/total),limit);
      const {variants,frames}=pools[i][pre];
      for (let k=0;k<variants.length;k+=2) {
        if (allot <= 0 || limit <= 0 || job.best.length <= 15) break;
        const entry=variants[k], root=variants[k+1];
        premoves=(entry>>>20)&7;
        depth=(entry>>>26)+slack;
        max = Math.min(21,job.best.length-1);
        if (max < depth+premoves) continue;
        work = Math.min(allot,probe);
        const before = work;
        path.length = 0;
        frame=frames[(entry>>>23)&7];
        const {c0,e0}=frame, row=entry&0xfffff;
        for (let k=0;k<8;k++) states[k] = (corner[row*8+((c0[k]/3)|0)]/3)|0;
        for (let k=0;k<12;k++) states[8+k] = edge[row*12+(e0[k]>>1)]>>1;
        stateDepth = 0;
        suffix=new Array(premoves);
        let bits=code[row];
        for(let j=premoves-1;j>=0;j--) { suffix[j]=bits&31; bits>>>=5; }
        reach(root&0xfffff,root>>>20,depth,-1);
        limit -= before-work;
        allot -= before-work;
      }
    }
    if (lastStage.get(pre)===stage) for (const pool of pools) pool[pre]=null;
  }
}

improveTwoPhase(jobs, 425_000_000);
const cornerPerm = c => rank(c.map(v => v/3));
const cpAllMove = transitions(40320,cm,i => {
  const a = unrank(i,8);
  return m => rank(m.map(v => a[(v/3)|0]));
});
const symCornerPerm = symmetryMaps.map(a => {
  const to = mapping(corners,a).map(p => p[0]);
  return [to, to.map((_,i) => to.indexOf(i))];
});
const cornerTable = orbitTable(40320,(cp,s) => {
  const a = unrank(cp,8), [to,from] = symCornerPerm[s];
  return rank(from.map(i => to[a[i]]));
},(cp,m) => cpAllMove[cp*18+m],twistSym,12,7_500_000);

function cornerBound(cp,t) {
  const p = cornerTable.classes[cp];
  return cornerTable.distance[(p>>>4)*TWISTS+twists[(p&15)*TWISTS+t]];
}

function pairTransitions(turns, base) {
  const table = new Uint16Array(18*1024);
  for (let m = 0; m < 18; m++) {
    const move = turns[inverseMove(m)];
    const next = Array.from({length:32}, (_,v) => {
      const p = move[(v/base)|0] ?? 0;
      return p - p%base + (p+v)%base;
    });
    for (let i = 0; i < 1024; i++) table[m*1024+i] = next[i&31] | (next[i>>>5]<<5);
  }
  return table;
}

const pairCornerMove = pairTransitions(cm,3), pairEdgeMove = pairTransitions(em,2);
const cornerPowers = [1,3,9,27,81,243,729,0];
const inverseCornerCoords = new Uint16Array(3*4*1024);
const inverseEdgeCoords = new Uint32Array(3*6*1024);
for (let axis = 0; axis < 3; axis++) {
  for (let slot = 0; slot < 8; slot++) {
    const map = axisCorners[axis], [at, shift] = map[slot];
    for (let v = 0; v < 24; v++) {
      const orient = (v%3 + shift - map[(v/3)|0][1] + 3)%3;
      const weight = orient*cornerPowers[at];
      const off = (4*axis+(slot>>1))*1024;
      for (let k = 0; k < 32; k++) inverseCornerCoords[off+(slot%2 ? v*32+k : k*32+v)] += weight;
    }
  }
  for (let slot = 0; slot < 12; slot++) {
    const map = axisEdges[axis], [at, shift] = map[slot];
    for (let v = 0; v < 24; v++) {
      const [piece, twist] = map[v>>1];
      const orient = (v&1) ^ shift ^ twist;
      const weight = (piece >= 8 ? 1<<(at+11) : 0) | (at < 11 ? orient<<at : 0);
      const off = (6*axis+(slot>>1))*1024;
      for (let k = 0; k < 32; k++) inverseEdgeCoords[off+(slot%2 ? v*32+k : k*32+v)] |= weight;
    }
  }
}

const packed = new Uint16Array(32*10);
const maskOf = moves => moves.reduce((mask,m) => mask|(1<<m),0);
const legalMask = Uint32Array.from(allowed,maskOf);
const outside = axes.map(a => maskOf(Array.from({length:18},(_,m)=>m)
  .filter(m => !phaseTwo.includes(3*a[(m/3)|0]+m%3))));

function initializePacked(c,e) {
  c = inverse(c,3);
  e = inverse(e,2);
  for (let i = 0; i < 8; i+=2) packed[i>>1] = c[i] | (c[i+1]<<5);
  for (let i = 0; i < 12; i+=2) packed[4+(i>>1)] = e[i] | (e[i+1]<<5);
}

const quickDistance = new Uint8Array((distance.length+3)>>>2);
for (let i=0; i<distance.length; i++) {
  quickDistance[i>>>2] |= Math.max(0,distance[i]-7) << ((i&3)*2);
}

// Above depth seven the low distances can share one two-bit value.
// Almost all search probes fall in this range.
function searchBound(p,t,left) {
  if (left > 10) return 0;
  const i = (p>>>4)*TWISTS+t;
  return left >= 8 ? 7 + ((quickDistance[i>>>2]>>>((i&3)*2))&3) : distance[i];
}
// If reaching a subgroup consumes every remaining move, the last move
// cannot belong to that subgroup. On the inverse cube this bans first moves.
function inverseMask(left, offset, mask) {
  for (let a = 0; a < 3; a++) {
    const c = a*4096, e = a*6144;
    const flipSlice = inverseEdgeCoords[e+packed[offset+4]]
      | inverseEdgeCoords[e+1024+packed[offset+5]]
      | inverseEdgeCoords[e+2048+packed[offset+6]]
      | inverseEdgeCoords[e+3072+packed[offset+7]]
      | inverseEdgeCoords[e+4096+packed[offset+8]]
      | inverseEdgeCoords[e+5120+packed[offset+9]];
    const t = inverseCornerCoords[c+packed[offset]]
      + inverseCornerCoords[c+1024+packed[offset+1]]
      + inverseCornerCoords[c+2048+packed[offset+2]]
      + inverseCornerCoords[c+3072+packed[offset+3]];
    const pair = classes[(maskIndex[flipSlice>>>11]<<11)|(flipSlice&2047)];
    const bound = searchBound(pair,twists[(pair&15)*TWISTS+t],left);
    if (bound > left) return 0;

    if (bound === left) {
      mask &= outside[a];
      if (!mask) return 0;
    }
  }
  return mask;
}

const path = new Int8Array(32);
let work, solution, resume, orderAtRoot;

function optimal(p,t,q,u,r,v,cp,co,left,last) {
  const prev = last ? path[last-1]+1 : 0;
  const offset = last*10;
  if (last) {
    const parent = offset-10, step = (prev-1)*1024;
    for (let i = 0; i < 4; i++) packed[offset+i] = pairCornerMove[step+packed[parent+i]];
    for (let i = 4; i < 10; i++) packed[offset+i] = pairEdgeMove[step+packed[parent+i]];
  }
  if (cp===0 && co===0) {
    let solved=true;
    for (let i=0;i<6;i++) {
      if (packed[offset+4+i] === (4*i | ((4*i+2)<<5))) continue;
      solved=false;
      break;
    }
    if (solved) {
      solution=Array.from(path.subarray(0,last));
      return true;
    }
  }
  if (!left) return false;
  let mask = legalMask[prev];
  if (left <= 10) mask = inverseMask(left,offset,mask);
  // A saved prefix points to the first branch still to visit.
  if (resume && resume.length === last) resume = null;
  if (--work < 0) {
    if (!resume) resume = path.slice(0,last);
    return true;
  }
  if (!mask) return false;
  const order = last===0 ? orderAtRoot : null;
  let next = 0;
  if (resume) {
    if (order) next = order.indexOf(resume[last]);
    else mask &= ~((1<<resume[last])-1);
  }
  const pa = (p>>>4)*18, qa = (q>>>4)*18, ra = (r>>>4)*18;
  const pf = (p&15)*18, qf = (16+(q&15))*18, rf = (32+(r&15))*18;
  const ta = t*288, ua = u*288, va = v*288;
  const remaining = left - 1;
  while (mask && (!order || next<order.length)) {
    const m = order ? order[next++] : 31-Math.clz32(mask&-mask);
    const bit = 1<<m;
    if (!(mask&bit)) continue;
    mask ^= bit;
    if (--work < 0) {
      if (!resume) {
        path[last] = m;
        resume = path.slice(0,last+1);
      }
      return true;
    }
    if (resume && last === resume.length-1) resume = null;
    const nextCp = cpAllMove[cp*18+m], nextCo = twistMove[co*18+m];
    if (cornerBound(nextCp,nextCo) > remaining) continue;
    const mp = frameMove[pf+m];
    const pp = repMove[pa+mp], sp = pp&15;
    const tp = twistStep[ta+16*mp+sp];
    const hp = searchBound(pp,tp,remaining);
    if (hp > remaining) continue;
    const mq = frameMove[qf+m], qq = repMove[qa+mq], sq = qq&15;
    const uq = twistStep[ua+16*mq+sq];
    const hq = searchBound(qq,uq,remaining);
    if (hq > remaining) continue;
    const mr = frameMove[rf+m], rr = repMove[ra+mr], sr = rr&15;
    const vr = twistStep[va+16*mr+sr];
    const hr = searchBound(rr,vr,remaining);
    if (hr > remaining || (hp === remaining && hq === remaining && hr === remaining && remaining)) continue;
    path[last] = m;
    if (optimal(
      (pp&~15)|frameAfter[(p&15)*16+sp],tp,
      (qq&~15)|frameAfter[(q&15)*16+sq],uq,
      (rr&~15)|frameAfter[(r&15)*16+sr],vr,nextCp,nextCo,remaining,last+1
    )) return true;
  }
  return false;
}

function jobSearch(c,e,preferReverse) {
  const direct = start(c,e);
  const cc = inverse(c,3), ee = inverse(e,2);
  const reverse = start(cc,ee);
  const weight = states => states.reduce((sum,s) => sum + 2**s[2],0);
  const reversed = preferReverse ?? weight(reverse) > weight(direct);
  const root = reversed ? reverse : direct;
  const c0 = reversed ? cc : c, e0 = reversed ? ee : e;
  const cp = cornerPerm(c0), co = orient(c0,3);
  const phaseLower = states => {
    const [a,b,c]=states.map(s=>s[2]);
    return a && a===b && b===c ? a+1 : Math.max(a,b,c);
  };
  const lower = Math.max(cornerBound(cp,co),phaseLower(direct),phaseLower(reverse));
  function order(c,e,last) {
    return allowed[last+1].map(m=>{
      const cc=multiply(c,cm[m],3), ee=multiply(e,em[m],2);
      const a=start(cc,ee), b=start(inverse(cc,3),inverse(ee,2));
      const values=[...a,...b].map(x=>x[2]);
      const score=values.reduce((sum,h)=>sum+h,0)+2*cornerBound(cornerPerm(cc),orient(cc,3));
      return [m,score];
    }).sort((a,b)=>a[1]-b[1]).map(x=>x[0]);
  }
  const orderAtRoot=order(c0,e0,-1);

  return {root,c0,e0,cp,co,reversed,lower,orderAtRoot,frontiers:new Map()};
}

function attempt(search,depth,limit) {
  if (depth < search.lower) return { used:0, finished:true, moves:null };
  const [[p,t],[q,u],[r,v]] = search.root;
  solution = null;
  work = limit;
  resume = search.frontiers.get(depth) ?? null;
  orderAtRoot = search.orderAtRoot;
  initializePacked(search.c0,search.e0);
  optimal(p,t,q,u,r,v,search.cp,search.co,depth,0);
  if (resume) search.frontiers.set(depth,resume);
  else search.frontiers.delete(depth);
  if (solution && search.reversed) solution.reverse().forEach((m,i) => { solution[i] = inverseMove(m); });
  return {used:limit-work,finished:!resume,moves:solution};
}

function shortenExactly(jobs,budget) {
  // A shorter word for the same segment leaves the rest of the solution valid.
  function searchWindow(job,start,length,limit) {
    let c=solved(8,3), e=solved(12,2);
    for (let i=start;i<start+length;i++) {
      const m=job.best[i];
      c=multiply(c,cm[m],3);
      e=multiply(e,em[m],2);
    }
    const result=attempt(jobSearch(c,e),length-1,limit);
    budget-=result.used;
    if (result.moves) {
      const replacement=result.moves.reverse().map(inverseMove);
      const previous=job.best;
      save(job,previous.slice(0,start).concat(replacement,previous.slice(start+length)));
      return previous!==job.best;
    }
    return false;
  }
  function tryDepth(job,depth,limit) {
    const result=attempt(job.search,depth,limit);
    if (result.moves) save(job,result.moves);
    else if (result.finished) job.proven=Math.max(job.proven,depth+1);
    budget-=result.used;
    return result;
  }
  const initialBudget = budget;
  for (const job of jobs) {
    for (let length=12;length<=14 && job.best.length>15;length++) {
      for (let start=0;start+length<=job.best.length && budget>initialBudget-7_000_000;start++) {
        if (searchWindow(job,start,length,80_000)) start=-1;
      }
    }
    // Compare the two directions by the work to search a shallow depth.
    const f=jobSearch(job.c,job.e,false), b=jobSearch(job.c,job.e,true);
    const depth=Math.min(13,job.best.length-1);
    const a=attempt(f,depth,350_000), z=attempt(b,depth,350_000);
    budget-=a.used+z.used;
    job.search=z.used < a.used ? b : f;
    job.proven=job.search.lower;
    const answer=a.moves ?? z.moves;
    if (answer) save(job,answer);
    else if (a.finished || z.finished) job.proven=Math.max(job.proven,depth+1);
  }
  for (const job of jobs) {
    const depth = Math.min(15,job.best.length-1);
    if (depth < job.proven || budget <= 0) continue;
    const result = tryDepth(job,depth,Math.min(8_000_000,budget));
    job.proofCost = result.used;
  }

  for (const job of jobs) {
    const depth = job.best.length-1;
    if (depth>15 || depth<job.proven || budget<=0) continue;
    tryDepth(job,depth,Math.min(6_000_000,budget));
  }

  // The generator guarantees a witness of at most 18 moves. Search for
  // shorter witnesses before using the larger, deeper search trees.
  const witnessFloor = budget-Math.min(40_000_000,Math.floor(budget/3));
  for (let depth=16; depth<=18 && budget>witnessFloor; depth++) {
    for (const job of jobs) {
      if (job.best.length<=18 || depth<job.proven || budget<=witnessFloor) continue;
      const cap = depth===16 ? Math.min(18_000_000,5*(job.proofCost ?? 0)) : 8_000_000;
      if (cap) tryDepth(job,depth,Math.min(cap,budget-witnessFloor));
    }
  }

  // Work at depth 15 predicts the cost of completing the next depth.
  // Leave some work for shorter witnesses on cubes with longer incumbents.
  const reserve = Math.min(30_000_000, Math.floor(budget/3));
  const cheapest = jobs.filter(job=>job.best.length>job.proven)
    .sort((a,b)=>(a.proofCost ?? 0)-(b.proofCost ?? 0));
  for (const job of cheapest) {
    if (job.best.length !== 17 || job.proven !== 16) continue;
    const allotment = budget-reserve;
    if (allotment < 10*job.proofCost) break;
    tryDepth(job,16,Math.min(allotment,16*job.proofCost));
  }

  const rounds = [
    [17,7_000_000,2], [18,10_000_000,2], [16,5_000_000,8],
    [17,9_000_000,10], [18,12_000_000,10]
  ];
  for (const [depth,quantum,count] of rounds) for (let round=0;round<count && budget>0;round++) {
    const order = depth === 16 ? cheapest : jobs.slice().sort((a,b)=>b.best.length-a.best.length);
    for (const job of order) {
      if (budget<=0) break;
      if (depth>=job.best.length || depth<job.proven) continue;
      tryDepth(job,depth,Math.min(quantum,budget));
    }
  }
}
shortenExactly(jobs,190_000_000);
