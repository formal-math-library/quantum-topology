import Canon.Complexity.BQP

/-!
# Circuit acceptance over a gate set with NOT, SWAP and FREDKIN: definitions

For a finite gate set `G : Fin N → Quantum.Gate` the *circuit acceptance problem* asks, given a
quantum circuit over `G`, whether it sends the all-zero basis state to a state whose first qubit
is measured as `1` with probability at least `2/3`, or at most `1/3`. A circuit is presented by a
*program*, a word of one-hot flags over the symbols "rotate left", "rotate right" and "apply the
gate `i`" (`Complexity.CircuitAcceptance.progCode`).

This file holds the definitions that the proof of BQP-completeness of this problem rests on:

* the permutation gates `notGate`, `swapGate`, `fredkinGate`;
* words of instructions for a pointer that walks along the register and places gates
  (`Instr`, `decodeFrom`), and the word `uword n` of the universal circuit for programs of
  length `n`: the flags are taken one by one from the right end of the program, each of them
  slides through a block of `5n + 26` work qubits (a majority counter of six qubits, a bench of
  three qubits for each of five copies, and five interleaved copies of a ring of `n + 1`
  simulated qubits) and, when it is set, rotates the rings or exchanges the first three qubits
  of every ring with the bench around an application of its gate to the bench;
* a symbolic executor of instruction words on lists of slots (`sstep`, `srun`), which records
  the gates applied to the simulated qubits.
-/

namespace Complexity.CircuitAcceptance

open Quantum

/-! ### Permutation gates -/

/-- The matrix that sends the basis state of a bit string `y` to the basis state of `e y`. -/
def permMatrix {k : ℕ} (e : Equiv.Perm (Fin k → Bool)) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  Matrix.of fun x y => if x = e y then 1 else 0

/-- The matrix of a permutation of the basis states is unitary. -/
theorem permMatrix_mem_unitaryGroup {k : ℕ} (e : Equiv.Perm (Fin k → Bool)) :
    permMatrix e ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_apply, permMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, if_false]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h₁ : z = e x
    · have h₂ : z ≠ e y := fun h => hxy (e.injective (h₁.symm.trans h))
      simp [h₂]
    · simp [h₁]

/-- The gate that permutes the basis states of `k` qubits by `e`. -/
def permGate {k : ℕ} (e : Equiv.Perm (Fin k → Bool)) : Gate :=
  ⟨k, permMatrix e, permMatrix_mem_unitaryGroup e⟩

/-- Negation of the bit of one qubit. -/
def notPerm : Equiv.Perm (Fin 1 → Bool) :=
  Function.Involutive.toPerm (fun x i => !x i) fun x => by funext i; simp

/-- Exchange of the bits of two qubits. -/
def swapPerm : Equiv.Perm (Fin 2 → Bool) :=
  Function.Involutive.toPerm (fun x i => x (Equiv.swap 0 1 i)) fun x => by funext i; simp

/-- Exchange of the bits of the qubits `1` and `2` when the bit of the qubit `0` is `true`. -/
def fredkinPerm : Equiv.Perm (Fin 3 → Bool) :=
  Function.Involutive.toPerm (fun x i => if x 0 then x (Equiv.swap 1 2 i) else x i) fun x => by
    funext i
    by_cases h : x 0 <;> simp [h, Equiv.swap_apply_of_ne_of_ne]

/-- The NOT gate (Pauli `X`) as a permutation gate. -/
def notGate : Gate := permGate notPerm

/-- The SWAP gate. -/
def swapGate : Gate := permGate swapPerm

/-- The FREDKIN gate (controlled SWAP, the control being the first qubit). -/
def fredkinGate : Gate := permGate fredkinPerm

/-! ### Instruction words and their circuits -/

/-- An instruction for a pointer on a register over a gate set of `N` gates: move the pointer
one qubit to the right or to the left, place a SWAP or a FREDKIN at the pointer, or place the
gate `i` at the pointer. -/
inductive Instr (N : ℕ) : Type
  | inc : Instr N
  | dec : Instr N
  | sw : Instr N
  | fr : Instr N
  | gate (i : Fin N) : Instr N
  deriving DecidableEq, Fintype

/-- The circuit of a word of instructions, the pointer starting at the qubit `p`: the SWAP gate
has index `iS`, the FREDKIN gate index `iF`. A move to the left at the qubit `0` does nothing. -/
def decodeFrom {N : ℕ} (iS iF : Fin N) : ℕ → List (Instr N) → List (Fin N × ℕ)
  | _, [] => []
  | p, .inc :: w => decodeFrom iS iF (p + 1) w
  | p, .dec :: w => decodeFrom iS iF (p - 1) w
  | p, .sw :: w => (iS, p) :: decodeFrom iS iF p w
  | p, .fr :: w => (iF, p) :: decodeFrom iS iF p w
  | p, .gate i :: w => (i, p) :: decodeFrom iS iF p w

/-- The word `w` repeated `k` times. -/
def rep {α : Type} (k : ℕ) (w : List α) : List α :=
  (List.replicate k w).flatten

variable {N : ℕ}

/-- Move the qubit at the pointer `k` places to the right, the pointer following it. -/
def slide (k : ℕ) : List (Instr N) := rep k [.sw, .inc]

/-- Move the qubit at the pointer `k` places to the left, the pointer following it. -/
def slideL (k : ℕ) : List (Instr N) := rep k [.dec, .sw]

/-- The control qubit at the pointer passes through the `m` qubits to its right and, when it is
set, rotates them cyclically by one place to the left. -/
def crot (m : ℕ) : List (Instr N) := rep (m - 1) [.fr, .sw, .inc] ++ [.sw, .inc]

/-- The control qubit at the pointer exchanges, when it is set, the two blocks of `m` qubits to
its right; the pointer returns to the control qubit. -/
def cswap (m : ℕ) : List (Instr N) := rep m (crot (2 * m) ++ slideL (2 * m))

/-- Move the qubit `16 + x` places to the right of the pointer `d` places to the left; the
pointer returns. -/
def moveL (x d : ℕ) : List (Instr N) :=
  List.replicate (16 + x) .inc ++ slideL d ++ List.replicate (16 + x - d) .dec

/-- The inverse of `moveL x d`. -/
def moveR (x d : ℕ) : List (Instr N) :=
  List.replicate (16 + x - d) .inc ++ slide d ++ List.replicate (16 + x) .dec

/-- The moves that reorder three groups of five qubits (one qubit of each copy) into five
groups of three qubits (three qubits of one copy). -/
def copyMoves : List (ℕ × ℕ) :=
  [(5, 4), (10, 8), (7, 3), (11, 6), (9, 2), (12, 4), (11, 1), (13, 2)]

/-- Reorder the first three groups of the rings, which begin `16` places to the right of the
pointer, copy by copy. -/
def toCopy : List (Instr N) := copyMoves.flatMap fun m => moveL m.1 m.2

/-- The inverse of `toCopy`. -/
def fromCopy : List (Instr N) := copyMoves.reverse.flatMap fun m => moveR m.1 m.2

/-- The work of the flag of the gate `i`, from its place to the left of the counter to its place
between the bench and the rings: when the flag is set, the gate is applied to the first three
qubits of every ring, otherwise to the bench of every copy. -/
def gateGadget (i : Fin N) : List (Instr N) :=
  slide 6 ++ toCopy ++ cswap 15 ++ [.inc] ++ rep 5 [.gate i, .inc, .inc, .inc] ++
    List.replicate 16 .dec ++ cswap 15 ++ fromCopy ++ slide 15

/-- One step of a rotation to the left: exchange the next two groups when the flag is set, and
pass the first of them. -/
def rotStep : List (Instr N) := cswap 5 ++ slide 5

/-- One step of a rotation to the right: go back over two groups, exchange them when the flag is
set, and pass the first of them. -/
def unrotStep : List (Instr N) := slideL 10 ++ cswap 5 ++ slide 5

/-- A pattern: a list of pairs `(u, v)` of words, standing for the words `u ++ vⁿ`. -/
abbrev Pattern (N : ℕ) : Type := List (List (Instr N) × List (Instr N))

/-- The word of a pattern at the parameter `n`: the concatenation of the words `u ++ vⁿ`. -/
def evalP (P : Pattern N) (n : ℕ) : List (Instr N) :=
  P.flatMap fun s => s.1 ++ rep n s.2

/-- The pointer goes to the first work qubit, just after the last flag of the program. -/
def prePattern : Pattern N := [([], [.inc])]

/-- The work of a flag "rotate left", the pointer starting and ending just after the last flag
that is left: the flag passes the counter and the benches, carries the first group of the rings
to their end when it is set, and stays behind the rings. -/
def rotPattern : Pattern N :=
  [(.dec :: slide 21, rotStep), (slide 5 ++ List.replicate 26 .dec, List.replicate 5 .dec)]

/-- The work of a flag "rotate right", the pointer starting and ending just after the last flag
that is left: the flag passes the counter, the benches and the rings, carries the last group of
the rings to their beginning when it is set, and returns behind the rings. -/
def unrotPattern : Pattern N :=
  [(.dec :: (slide 21 ++ slide 5), slide 5), ([], unrotStep), ([], slide 5),
    (List.replicate 26 .dec, List.replicate 5 .dec)]

/-- The work of the flag of the gate `i`, the pointer starting and ending just after the last
flag that is left. -/
def gatePattern (i : Fin N) : Pattern N :=
  [(.dec :: (gateGadget i ++ slide 5), slide 5), (List.replicate 26 .dec, List.replicate 5 .dec)]

/-- The work of the `N + 2` flags of one symbol of the program. -/
def cellPattern : Pattern N :=
  rotPattern ++ unrotPattern ++ (List.finRange N).flatMap gatePattern

/-- The end of the universal circuit, the pointer being at the qubit `0`: the counter is set to
`011100`, each of the five answers is brought next to it, rotates it by one place to the right
when it is `1`, and is put aside to its left; at the end the first qubit of the counter, which
is the majority of the answers, is brought to the qubit `0`. The NOT gate has index `iX`, the
FREDKIN gate index `iF`. -/
def finalWord (iX iF : Fin N) : List (Instr N) :=
  [.inc, .gate iX, .inc, .gate iX, .inc, .gate iX, .dec, .dec, .dec] ++
    ((List.range 5).flatMap fun t =>
      List.replicate (21 + t) .inc ++ slideL 15 ++
        rep 5 [.dec, .sw, .dec, .sw, .gate iF, .sw, .inc] ++ [.dec, .sw] ++
        List.replicate t .dec) ++
    List.replicate 5 .inc ++ slideL 5

/-- The word of instructions of the universal circuit for programs of length `n`. -/
def uword (iX iF : Fin N) (n : ℕ) : List (Instr N) :=
  evalP prePattern n ++ rep (n / (N + 2)) (evalP cellPattern n) ++ finalWord iX iF

/-- The universal circuit for programs of length `n`, on `6n + 26` qubits: the program, then
`5n + 26` work qubits. The NOT, SWAP and FREDKIN gates have the indices `iX`, `iS`, `iF`. -/
def ucircuit (iX iS iF : Fin N) (n : ℕ) : List (Fin N × ℕ) :=
  decodeFrom iS iF 0 (uword iX iF n)

/-! ### Programs -/

/-- A symbol of a program: rotate the ring of simulated qubits by one place to the left or to
the right, or apply the gate `i` to its first qubits. -/
inductive Sym (N : ℕ) : Type
  | rot : Sym N
  | unrot : Sym N
  | gate (i : Fin N) : Sym N
  deriving DecidableEq

/-- The symbols of a circuit: the step `(i, p)` is `p` rotations to the left, the gate `i`, and
`p` rotations to the right. -/
def stream (c : List (Fin N × ℕ)) : List (Sym N) :=
  c.flatMap fun s => List.replicate s.2 .rot ++ .gate s.1 :: List.replicate s.2 .unrot

/-- The `N + 2` flags of a symbol: one flag is set, the first for a rotation to the left, the
second for a rotation to the right, the flag `2 + i` for the gate `i`. -/
def onehot : Sym N → List Bool
  | .rot => true :: false :: List.replicate N false
  | .unrot => false :: true :: List.replicate N false
  | .gate i => false :: false :: (List.finRange N).map fun j => decide (j = i)

/-- The program of a circuit: the flags of its symbols, written from right to left. -/
def progCode (c : List (Fin N × ℕ)) : List Bool :=
  ((stream c).flatMap onehot).reverse

/-! ### The problem -/

/-- The number of qubits that a circuit uses, at least `1`. -/
def width (G : Fin N → Gate) (c : List (Fin N × ℕ)) : ℕ :=
  c.foldr (fun s m => max (s.2 + (G s.1).1) m) 1

/-- The probability that the circuit `c`, on `W` qubits in the all-zero state, gives `1` when
its first qubit is measured. -/
noncomputable def accAt (G : Fin N → Gate) (W : ℕ) (c : List (Fin N × ℕ)) : ℝ :=
  measureProb (circuitMatrix G W c) (fun _ => false) {y | (List.ofFn y).take 1 = [true]}

/-- The acceptance probability of the circuit `c`, on the qubits that it uses. -/
noncomputable def acc (G : Fin N → Gate) (c : List (Fin N × ℕ)) : ℝ :=
  accAt G (width G c) c

/-- The circuit acceptance problem over the gate set `G`: on the program of a circuit that
accepts with probability at least `2/3` the answer is `true`, on the program of a circuit that
accepts with probability at most `1/3` the answer is `false`; all other words carry no
requirement. -/
def problem (G : Fin N → Gate) : List Bool → List Bool → Prop :=
  fun w y => ∀ c : List (Fin N × ℕ), w = progCode c →
    (1 - 1 / 3 ≤ acc G c → y = [true]) ∧ (acc G c ≤ 1 / 3 → y = [false])

/-! ### Symbolic execution -/

/-- What a qubit of the register holds: a bit of the program, or the simulated qubit `e`. -/
inductive Slot (X : Type) : Type
  | bit (b : Bool) : Slot X
  | coord (e : X) : Slot X
  deriving DecidableEq

/-- A symbolic state: the position of the pointer, the contents of the qubits of the register,
and the gates applied so far to simulated qubits. -/
structure SymState (N : ℕ) (X : Type) : Type where
  /-- The position of the pointer. -/
  pos : ℕ
  /-- The contents of the qubits. -/
  slots : List (Slot X)
  /-- The gates applied to simulated qubits, each with the three qubits at the pointer. -/
  log : List (Fin N × X × X × X)

/-- The effect of one instruction on a symbolic state. The pointer may not move to the left of
the qubit `0`; a SWAP exchanges two slots; a FREDKIN needs a bit of the program as its control
and exchanges two slots when the bit is set; a gate needs three simulated qubits at the pointer
and is recorded. -/
def sstep {X : Type} : Instr N → SymState N X → Option (SymState N X)
  | .inc, s => some { s with pos := s.pos + 1 }
  | .dec, s => if s.pos = 0 then none else some { s with pos := s.pos - 1 }
  | .sw, s =>
    match s.slots[s.pos]?, s.slots[s.pos + 1]? with
    | some a, some b => some { s with slots := (s.slots.set s.pos b).set (s.pos + 1) a }
    | _, _ => none
  | .fr, s =>
    match s.slots[s.pos]?, s.slots[s.pos + 1]?, s.slots[s.pos + 2]? with
    | some (.bit c), some a, some b =>
      some (if c then { s with slots := (s.slots.set (s.pos + 1) b).set (s.pos + 2) a } else s)
    | _, _, _ => none
  | .gate i, s =>
    match s.slots[s.pos]?, s.slots[s.pos + 1]?, s.slots[s.pos + 2]? with
    | some (.coord e₀), some (.coord e₁), some (.coord e₂) =>
      some { s with log := s.log ++ [(i, e₀, e₁, e₂)] }
    | _, _, _ => none

/-- The effect of a word of instructions on a symbolic state. -/
def srun {X : Type} (w : List (Instr N)) (s : SymState N X) : Option (SymState N X) :=
  w.foldlM (fun s i => sstep i s) s

/-! ### The simulated qubits and the gates applied to them -/

/-- The labels of the work qubits of the universal circuit with rings of `L` qubits: the six
qubits of the majority counter and, for each of the five copies, a register of `L + 3` qubits,
whose qubits `0, 1, 2` are the bench and whose qubit `p + 3` is the qubit `p` of the ring. -/
abbrev Coord (L : ℕ) : Type := Fin 6 ⊕ Fin 5 × Fin (L + 3)

/-- The qubit `q` (modulo `L + 3`) of the register of the copy `j`. -/
def rcoord (L : ℕ) (j : Fin 5) (q : ℕ) : Coord L := .inr (j, Fin.ofNat (L + 3) q)

/-- The work qubits in the order in which they follow the program in the register: the counter,
the benches copy by copy, and the rings position by position. -/
def coordList (L : ℕ) : List (Coord L) :=
  (List.finRange 6).map Sum.inl ++
    ((List.finRange 5).flatMap fun j => (List.range 3).map (rcoord L j)) ++
    (List.range L).flatMap fun p => (List.finRange 5).map fun j => rcoord L j (p + 3)

/-- The gates recorded while the flags of one symbol of a program are worked off, the rings being
rotated by `p` places: each gate `i'` in turn is applied, in each copy, to the bench, except the
gate of the symbol `some (i, p)`, which is applied to the qubits `p, p + 1, p + 2` of the ring. -/
def symTrace (L : ℕ) (σ : Option (Fin N × ℕ)) : List (Fin N × Coord L × Coord L × Coord L) :=
  (List.finRange N).flatMap fun i' => (List.finRange 5).map fun j =>
    match σ with
    | some (i, p) =>
      if i' = i then (i, rcoord L j (p + 3), rcoord L j (p + 4), rcoord L j (p + 5))
      else (i', rcoord L j 0, rcoord L j 1, rcoord L j 2)
    | none => (i', rcoord L j 0, rcoord L j 1, rcoord L j 2)

/-- The gates recorded while the program of the circuit `c` is worked off. -/
def gateTrace (L : ℕ) (c : List (Fin N × ℕ)) : List (Fin N × Coord L × Coord L × Coord L) :=
  c.flatMap fun s => rep s.2 (symTrace L none) ++ symTrace L (some s) ++ rep s.2 (symTrace L none)

/-- The gates recorded by the end of the universal circuit: three NOT gates set the counter to
`011100`, and the first qubit of the ring of each copy controls five exchanges of neighbouring
qubits of the counter. -/
def majTrace (L : ℕ) (iX iF : Fin N) : List (Fin N × Coord L × Coord L × Coord L) :=
  [(iX, .inl 1, .inl 2, .inl 3), (iX, .inl 2, .inl 3, .inl 4), (iX, .inl 3, .inl 4, .inl 5)] ++
    (List.finRange 5).flatMap fun j =>
      [(iF, rcoord L j 3, .inl 4, .inl 5), (iF, rcoord L j 3, .inl 3, .inl 4),
        (iF, rcoord L j 3, .inl 2, .inl 3), (iF, rcoord L j 3, .inl 1, .inl 2),
        (iF, rcoord L j 3, .inl 0, .inl 1)]

/-- All the gates recorded by the universal circuit on the program of the circuit `c`. -/
def fullTrace (L : ℕ) (iX iF : Fin N) (c : List (Fin N × ℕ)) :
    List (Fin N × Coord L × Coord L × Coord L) :=
  gateTrace L c ++ majTrace L iX iF

/-- The circuit that one copy runs, on its register of `L + 3` qubits, while the program of the
circuit `c` is worked off: the step `(i, p)` of `c` is applied to the ring, as the step
`(i, p + 3)`, and all the other gates are applied to the bench, as steps `(i', 0)`. -/
def copyCircuit (c : List (Fin N × ℕ)) : List (Fin N × ℕ) :=
  c.flatMap fun s =>
    rep s.2 ((List.finRange N).map fun i' => (i', 0)) ++
      ((List.finRange N).map fun i' => if i' = s.1 then (s.1, s.2 + 3) else (i', 0)) ++
      rep s.2 ((List.finRange N).map fun i' => (i', 0))

/-- The matrix, on a register with qubits labelled by `X`, of the matrix `g` on `k` qubits
applied to the qubits `ι 0, …, ι (k - 1)`: its entry at the bit strings `(x, y)` is the entry of
`g` at their restrictions along `ι` when `x` and `y` agree at all the other qubits, and `0`
otherwise. It is meant for injective `ι`. -/
noncomputable def opAt {X : Type} {k : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (ι : Fin k → X) :
    Matrix (X → Bool) (X → Bool) ℂ :=
  Matrix.of fun x y =>
    open Classical in
    if ∀ e : X, (∀ m, ι m ≠ e) → x e = y e then g (fun m => x (ι m)) (fun m => y (ι m)) else 0

/-- The qubit number `m` of a triple of qubits (the last one for `m ≥ 2`). -/
def pick {X : Type} (e : X × X × X) (m : ℕ) : X :=
  if m = 0 then e.1 else if m = 1 then e.2.1 else e.2.2

/-- The effect on a state of the simulated qubits of a recorded gate: the gate `i` acts on the
first qubits of the recorded triple, as many as it has qubits. -/
noncomputable def applyEntry {X : Type} [Fintype X] [DecidableEq X] (G : Fin N → Gate) (s : Fin N × X × X × X)
    (φ : (X → Bool) → ℂ) : (X → Bool) → ℂ :=
  Matrix.mulVec (opAt (G s.1).2.1 fun m => pick s.2 m.val) φ

/-- The effect on a state of the simulated qubits of a list of recorded gates, the first of the
list being applied first. -/
noncomputable def applyTrace {X : Type} [Fintype X] [DecidableEq X] (G : Fin N → Gate)
    (t : List (Fin N × X × X × X)) (φ : (X → Bool) → ℂ) : (X → Bool) → ℂ :=
  t.foldl (fun φ s => applyEntry G s φ) φ

/-- The bit of a bit string at the place `k`, `false` beyond its end. -/
def bitAt {W : ℕ} (x : Fin W → Bool) (k : ℕ) : Bool :=
  if h : k < W then x ⟨k, h⟩ else false

/-- The state of a register of `W` qubits described by a list of slots and a state `φ` of the
simulated qubits: its amplitude at a bit string `x` is `0` unless `x` shows the bits of the
program at their slots, and then it is the amplitude of `φ` at the bits that `x` shows at the
slots of the simulated qubits. -/
noncomputable def embed {X : Type} [DecidableEq X] (W : ℕ) (S : List (Slot X))
    (φ : (X → Bool) → ℂ) : (Fin W → Bool) → ℂ :=
  fun x =>
    open Classical in
    if ∀ (k : ℕ) (b : Bool), S[k]? = some (.bit b) → bitAt x k = b then
      φ fun e => bitAt x (S.idxOf (.coord e))
    else 0

/-- The probability of five independent trials of probability `p` to succeed at least three
times. -/
def maj5 (p : ℝ) : ℝ := p ^ 3 * (6 * p ^ 2 - 15 * p + 10)

/-! ### The reduction -/

/-- The NOT gates (index `iX`) that turn the all-zero state into the basis state of the bit
string `x`: one at each qubit `j` with `x j = true`, from left to right. -/
def hardwire (iX : Fin N) : ℕ → List Bool → List (Fin N × ℕ)
  | _, [] => []
  | j, true :: x => (iX, j) :: hardwire iX (j + 1) x
  | j, false :: x => hardwire iX (j + 1) x

/-- The circuit on `W` qubits that first writes the bit string `x` and then runs the steps of
`c` that fit into `W` qubits, `ar i` being the number of qubits of the gate `i`. -/
def reduct (ar : Fin N → ℕ) (iX : Fin N) (W : ℕ) (x : List Bool) (c : List (Fin N × ℕ)) :
    List (Fin N × ℕ) :=
  hardwire iX 0 x ++ c.filter fun s => s.2 + ar s.1 ≤ W

end Complexity.CircuitAcceptance
