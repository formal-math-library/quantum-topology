import Canon.Lemmas.Complexity.CircuitAcceptance.Defs
import Canon.Lemmas.Complexity.SeqComp
import Canon.Lemmas.TM2.Repeat
import Canon.Lemmas.TM2.Square

/-!
# A stack machine that writes the words of a pattern

The word of the universal circuit for programs of length `n` is made of three parts: the word of
a pattern `pre` at the parameter `n`, then `n / d` copies of the word of a pattern `cell` at the
parameter `n`, then a fixed word `post`. This file builds a deterministic multi-stack machine
that writes such a word on the input `1ⁿ`, within a number of steps polynomial in `n`
(`Complexity.CircuitAcceptance.exists_patternMachine`).

The machine has five stacks over the alphabet of the words: the input `0`, the output `1`, a
counter `2`, and two stacks `3`, `4` between which a block of `n` letters is moved back and
forth. It first puts a letter on the counter and on the block for each letter of the input and
writes `post`. Then, as long as `d` letters can be taken off the counter, it writes the word of
`cell`; finally it writes the word of `pre`. The word `u ++ vⁿ` of a pair `(u, v)` of a pattern
is written by moving the block to the stack `4`, writing `v` for each letter, and moving it
back; the pairs of a pattern are treated from the last to the first, since the output stack
receives its word from the end.

## Main declarations

* `Turing.TM2.Stmt.popCount`: a statement that takes a fixed number of letters off a stack.
* `Complexity.CircuitAcceptance.patProg`, `Complexity.CircuitAcceptance.patMachine`: the program
  and the machine; `Complexity.CircuitAcceptance.patProg_stepsTo`: its run.
* `Complexity.CircuitAcceptance.exists_patternMachine`: the machine on the alphabet of bits,
  with its polynomial time bound.
-/

namespace Turing.TM2

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ : Type*}

/-- The statement that pops `d` letters from the stack `k` and continues with `q`; when the stack
has fewer than `d` letters it is emptied and the statement continues with `r`. The state records
whether the last pop found a letter. -/
def Stmt.popCount (k : K) : ℕ → Stmt Γ Λ Bool → Stmt Γ Λ Bool → Stmt Γ Λ Bool
  | 0, q, _ => q
  | d + 1, q, r => Stmt.pop k (fun _ o => o.isSome) (Stmt.branch id (Stmt.popCount k d q r) r)

/-- On a stack with at least `d` letters, `popCount k d q r` removes `d` letters and continues
with `q`. -/
theorem stepAux_popCount_of_le (k : K) (q r : Stmt Γ Λ Bool) :
    ∀ (d : ℕ) (f : Bool) (S : ∀ k, List (Γ k)), d ≤ (S k).length →
      stepAux (Stmt.popCount k d q r) f S =
        stepAux q (if d = 0 then f else true) (Function.update S k ((S k).drop d)) := by
  intro d
  induction d with
  | zero =>
    intro f S _
    simp [Stmt.popCount]
  | succ d ih =>
    intro f S h
    cases hS : S k with
    | nil => rw [hS] at h; simp at h
    | cons a l =>
      rw [hS] at h
      have hl : d ≤ ((Function.update S k l) k).length := by
        simpa using Nat.le_of_succ_le_succ h
      simp only [Stmt.popCount, stepAux, hS, List.head?_cons, Option.isSome_some, id,
        List.tail_cons, cond_true]
      rw [ih true _ hl]
      simp

/-- On a stack with fewer than `d` letters, `popCount k d q r` empties the stack and continues
with `r`. -/
theorem stepAux_popCount_of_lt (k : K) (q r : Stmt Γ Λ Bool) :
    ∀ (d : ℕ) (f : Bool) (S : ∀ k, List (Γ k)), (S k).length < d →
      stepAux (Stmt.popCount k d q r) f S = stepAux r false (Function.update S k []) := by
  intro d
  induction d with
  | zero => intro f S h; simp at h
  | succ d ih =>
    intro f S h
    cases hS : S k with
    | nil =>
      simp [Stmt.popCount, stepAux, hS]
    | cons a l =>
      rw [hS] at h
      have hl : ((Function.update S k l) k).length < d := by
        simpa using Nat.lt_of_succ_lt_succ h
      simp only [Stmt.popCount, stepAux, hS, List.head?_cons, Option.isSome_some, id,
        List.tail_cons, cond_true]
      rw [ih true _ hl]
      simp

end Turing.TM2

namespace Complexity.CircuitAcceptance

open Turing StateTransition Complexity.TM2

section Emit

variable {A Λ : Type} (a₀ : A)

/-- The statement of the loop that moves the block from the stack `3` to the stack `4` and writes
the word `v` on the output for each letter moved; it stays at the label `self` while the stack
`3` has letters and then goes to `exit`. -/
def fwdStmt (v : List A) (self exit : Λ) : TM2.Stmt (fun _ : Fin 5 => A) Λ Bool :=
  .pop 3 (fun _ o => o.isSome)
    (.branch id (.push 4 (fun _ => a₀) (TM2.Stmt.pushWord 1 v (.goto fun _ => self)))
      (.goto fun _ => exit))

/-- The statement of the loop that moves the block back from the stack `4` to the stack `3`; it
stays at the label `self` while the stack `4` has letters, and then writes the word `u` on the
output and goes to `exit`. -/
def bwdStmt (u : List A) (self exit : Λ) : TM2.Stmt (fun _ : Fin 5 => A) Λ Bool :=
  .pop 4 (fun _ o => o.isSome)
    (.branch id (.push 3 (fun _ => a₀) (.goto fun _ => self))
      (TM2.Stmt.pushWord 1 u (.goto fun _ => exit)))

variable {a₀} {m : Λ → TM2.Stmt (fun _ : Fin 5 => A) Λ Bool}

/-- With a letter on the stack `3`, the loop of `fwdStmt` moves it to the stack `4` and writes
`v`. -/
theorem step_fwd_cons {l e : Λ} {v : List A} (hm : m l = fwdStmt a₀ v l e) (f : Bool)
    (i o r p q : List A) (a : A) :
    TM2.step m ⟨some l, f, sqStk i o r (a :: p) q⟩ =
      some ⟨some l, true, sqStk i (v ++ o) r p (a₀ :: q)⟩ := by
  simp [TM2.step, hm, fwdStmt, TM2.stepAux, TM2.stepAux_pushWord]

/-- With the stack `3` empty, the loop of `fwdStmt` ends. -/
theorem step_fwd_nil {l e : Λ} {v : List A} (hm : m l = fwdStmt a₀ v l e) (f : Bool)
    (i o r q : List A) :
    TM2.step m ⟨some l, f, sqStk i o r [] q⟩ = some ⟨some e, false, sqStk i o r [] q⟩ := by
  simp [TM2.step, hm, fwdStmt, TM2.stepAux]

/-- With a letter on the stack `4`, the loop of `bwdStmt` moves it back to the stack `3`. -/
theorem step_bwd_cons {l e : Λ} {u : List A} (hm : m l = bwdStmt a₀ u l e) (f : Bool)
    (i o r p q : List A) (a : A) :
    TM2.step m ⟨some l, f, sqStk i o r p (a :: q)⟩ =
      some ⟨some l, true, sqStk i o r (a₀ :: p) q⟩ := by
  simp [TM2.step, hm, bwdStmt, TM2.stepAux]

/-- With the stack `4` empty, the loop of `bwdStmt` writes `u` and ends. -/
theorem step_bwd_nil {l e : Λ} {u : List A} (hm : m l = bwdStmt a₀ u l e) (f : Bool)
    (i o r p : List A) :
    TM2.step m ⟨some l, f, sqStk i o r p []⟩ = some ⟨some e, false, sqStk i (u ++ o) r p []⟩ := by
  simp [TM2.step, hm, bwdStmt, TM2.stepAux, TM2.stepAux_pushWord]

/-- The loop of `fwdStmt`: a block of `n` letters passes from the stack `3` to the stack `4`,
and `n` copies of `v` are written on the output. -/
theorem stepsTo_fwd {l e : Λ} {v : List A} (hm : m l = fwdStmt a₀ v l e) (n : ℕ) :
    ∀ (f : Bool) (i o r : List A) (q : ℕ),
      StepsTo (TM2.step m) (n + 1)
        ⟨some l, f, sqStk i o r (List.replicate n a₀) (List.replicate q a₀)⟩
        ⟨some e, false, sqStk i (rep n v ++ o) r [] (List.replicate (q + n) a₀)⟩ := by
  induction n with
  | zero =>
    intro f i o r q
    exact StepsTo.single (step_fwd_nil hm f i o r _)
  | succ n ih =>
    intro f i o r q
    have h := StepsTo.head (step_fwd_cons hm f i o r (List.replicate n a₀)
      (List.replicate q a₀) a₀) (ih true i (v ++ o) r (q + 1))
    have e₁ : q + 1 + n = q + (n + 1) := by omega
    have e₂ : rep n v ++ (v ++ o) = rep (n + 1) v ++ o := by
      simp [rep, List.replicate_succ']
    rw [e₁, e₂] at h
    exact h

/-- The loop of `bwdStmt`: a block of `n` letters passes back from the stack `4` to the stack
`3`, and then `u` is written on the output. -/
theorem stepsTo_bwd {l e : Λ} {u : List A} (hm : m l = bwdStmt a₀ u l e) (n : ℕ) :
    ∀ (f : Bool) (i o r : List A) (p : ℕ),
      StepsTo (TM2.step m) (n + 1)
        ⟨some l, f, sqStk i o r (List.replicate p a₀) (List.replicate n a₀)⟩
        ⟨some e, false, sqStk i (u ++ o) r (List.replicate (p + n) a₀) []⟩ := by
  induction n with
  | zero =>
    intro f i o r p
    exact StepsTo.single (step_bwd_nil hm f i o r _)
  | succ n ih =>
    intro f i o r p
    have h := StepsTo.head (step_bwd_cons hm f i o r (List.replicate p a₀)
      (List.replicate n a₀) a₀) (ih true i o r (p + 1))
    have e₁ : p + 1 + n = p + (n + 1) := by omega
    rw [e₁] at h
    exact h

/-- The two loops of a pair `(u, v)` of a pattern: with a block of `n` letters on the stack `3`,
the word `u ++ vⁿ` is written on the output, and the block is back on the stack `3`. -/
theorem stepsTo_pair {l b e : Λ} {u v : List A} (hl : m l = fwdStmt a₀ v l b)
    (hb : m b = bwdStmt a₀ u b e) (n : ℕ) (f : Bool) (i o r : List A) :
    StepsTo (TM2.step m) (2 * n + 2)
      ⟨some l, f, sqStk i o r (List.replicate n a₀) []⟩
      ⟨some e, false, sqStk i (u ++ rep n v ++ o) r (List.replicate n a₀) []⟩ := by
  have h₁ := stepsTo_fwd hl n f i o r 0
  have h₂ := stepsTo_bwd hb n false i (rep n v ++ o) r 0
  simp only [List.replicate_zero, Nat.zero_add] at h₁ h₂
  have h := h₁.trans h₂
  have e₁ : n + 1 + (n + 1) = 2 * n + 2 := by omega
  rw [e₁, ← List.append_assoc] at h
  exact h

/-- The loops of the first `j + 1` pairs of a pattern `P`, run from the pair `j` down to the
pair `0`: the word of these pairs at the parameter `n` is written on the output. The labels of
the loops of the pair `j` are `F j` and `B j`, and `next` is the label after the pair `0`. -/
theorem stepsTo_pairs (P : List (List A × List A)) (F B : ℕ → Λ) (next : Λ)
    (hF : ∀ (j : ℕ) (h : j < P.length), m (F j) = fwdStmt a₀ P[j].2 (F j) (B j))
    (hB : ∀ (j : ℕ) (h : j < P.length),
      m (B j) = bwdStmt a₀ P[j].1 (B j) (if j = 0 then next else F (j - 1)))
    (n : ℕ) (i r : List A) : ∀ (j : ℕ), j < P.length → ∀ (f : Bool) (o : List A),
      StepsTo (TM2.step m) ((j + 1) * (2 * n + 2))
        ⟨some (F j), f, sqStk i o r (List.replicate n a₀) []⟩
        ⟨some next, false,
          sqStk i (((P.take (j + 1)).flatMap fun s => s.1 ++ rep n s.2) ++ o) r
            (List.replicate n a₀) []⟩ := by
  intro j
  induction j with
  | zero =>
    intro h f o
    have h₁ := stepsTo_pair (hF 0 h) (hB 0 h) n f i o r
    rw [if_pos rfl] at h₁
    have e : (P.take (0 + 1)).flatMap (fun s => s.1 ++ rep n s.2) = P[0].1 ++ rep n P[0].2 := by
      rw [List.take_succ_eq_append_getElem h, List.flatMap_append, List.flatMap_singleton]
      simp
    rw [e, Nat.zero_add, Nat.one_mul]
    exact h₁
  | succ j ih =>
    intro h f o
    have h₁ := stepsTo_pair (hF (j + 1) h) (hB (j + 1) h) n f i o r
    rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel] at h₁
    have h₂ := ih (Nat.lt_of_succ_lt h) false (P[j + 1].1 ++ rep n P[j + 1].2 ++ o)
    have h₃ := h₁.trans h₂
    have e₁ : 2 * n + 2 + (j + 1) * (2 * n + 2) = (j + 1 + 1) * (2 * n + 2) := by ring
    have e₂ : ((P.take (j + 1)).flatMap fun s => s.1 ++ rep n s.2) ++
        (P[j + 1].1 ++ rep n P[j + 1].2 ++ o) =
        ((P.take (j + 1 + 1)).flatMap fun s => s.1 ++ rep n s.2) ++ o := by
      rw [List.take_succ_eq_append_getElem h, List.flatMap_append, List.flatMap_singleton]
      simp only [List.append_assoc]
    rw [e₁, e₂] at h₃
    exact h₃

end Emit

/-- The labels of the pattern machine for a pattern `pre` of `kp` pairs and a pattern `cell` of
`kc` pairs: reading the input, the test of the outer loop, the final emptying of the block, and
the two loops of each pair of the two patterns. -/
inductive PatLabel (kp kc : ℕ) : Type
  | split : PatLabel kp kc
  | outer : PatLabel kp kc
  | drain : PatLabel kp kc
  | cellF (j : Fin kc) : PatLabel kp kc
  | cellB (j : Fin kc) : PatLabel kp kc
  | preF (j : Fin kp) : PatLabel kp kc
  | preB (j : Fin kp) : PatLabel kp kc
  deriving Fintype

/-- The label of the first loop of the pair `j` of `cell`; the test of the outer loop when there
is no such pair. -/
def cellFwd (kp kc j : ℕ) : PatLabel kp kc :=
  if h : j < kc then .cellF ⟨j, h⟩ else .outer

/-- The label of the second loop of the pair `j` of `cell`; the test of the outer loop when
there is no such pair. -/
def cellBwd (kp kc j : ℕ) : PatLabel kp kc :=
  if h : j < kc then .cellB ⟨j, h⟩ else .outer

/-- The label of the first loop of the pair `j` of `pre`; the final label when there is no such
pair. -/
def preFwd (kp kc j : ℕ) : PatLabel kp kc :=
  if h : j < kp then .preF ⟨j, h⟩ else .drain

/-- The label of the second loop of the pair `j` of `pre`; the final label when there is no such
pair. -/
def preBwd (kp kc j : ℕ) : PatLabel kp kc :=
  if h : j < kp then .preB ⟨j, h⟩ else .drain

section Program

variable {A : Type} (a₀ : A) (pre cell : List (List A × List A)) (post : List A) (d : ℕ)

/-- The program of the pattern machine. The state records whether the last pop found a letter.

* `split`: for each letter of the input, put a letter on the counter and a letter on the block;
  at the end of the input write `post`.
* `outer`: take `d` letters off the counter and write the word of `cell`; when fewer than `d`
  letters are left, go on to the word of `pre`.
* `cellF j`, `cellB j`, `preF j`, `preB j`: the two loops of the pair `j` of `cell` or of `pre`.
* `drain`: empty the block and halt. -/
def patProg : PatLabel pre.length cell.length →
    TM2.Stmt (fun _ : Fin 5 => A) (PatLabel pre.length cell.length) Bool
  | .split =>
    .pop 0 (fun _ o => o.isSome)
      (.branch id (.push 2 (fun _ => a₀) (.push 3 (fun _ => a₀) (.goto fun _ => .split)))
        (TM2.Stmt.pushWord 1 post (.goto fun _ => .outer)))
  | .outer =>
    TM2.Stmt.popCount 2 d (.goto fun _ => cellFwd pre.length cell.length (cell.length - 1))
      (.goto fun _ => preFwd pre.length cell.length (pre.length - 1))
  | .drain => .pop 3 (fun _ o => o.isSome) (.branch id (.goto fun _ => .drain) .halt)
  | .cellF j => fwdStmt a₀ cell[j].2 (.cellF j) (.cellB j)
  | .cellB j =>
    bwdStmt a₀ cell[j].1 (.cellB j)
      (if (j : ℕ) = 0 then .outer else cellFwd pre.length cell.length (j - 1))
  | .preF j => fwdStmt a₀ pre[j].2 (.preF j) (.preB j)
  | .preB j =>
    bwdStmt a₀ pre[j].1 (.preB j)
      (if (j : ℕ) = 0 then .drain else preFwd pre.length cell.length (j - 1))

/-- The first phase reads a letter of the input. -/
theorem patProg_split_cons (f : Bool) (i o r p q : List A) (a : A) :
    TM2.step (patProg a₀ pre cell post d) ⟨some .split, f, sqStk (a :: i) o r p q⟩ =
      some ⟨some .split, true, sqStk i o (a₀ :: r) (a₀ :: p) q⟩ := by
  simp [TM2.step, TM2.stepAux, patProg]

/-- At the end of the input the first phase writes `post`. -/
theorem patProg_split_nil (f : Bool) (o r p q : List A) :
    TM2.step (patProg a₀ pre cell post d) ⟨some .split, f, sqStk [] o r p q⟩ =
      some ⟨some .outer, false, sqStk [] (post ++ o) r p q⟩ := by
  simp [TM2.step, TM2.stepAux, patProg, TM2.stepAux_pushWord]

/-- The first phase: a letter is put on the counter and on the block for each letter of the
input, and `post` is written. -/
theorem patProg_split_loop (u : List A) : ∀ (f : Bool) (o : List A) (r p : ℕ) (q : List A),
    StepsTo (TM2.step (patProg a₀ pre cell post d)) (u.length + 1)
      ⟨some .split, f, sqStk u o (List.replicate r a₀) (List.replicate p a₀) q⟩
      ⟨some .outer, false, sqStk [] (post ++ o) (List.replicate (r + u.length) a₀)
        (List.replicate (p + u.length) a₀) q⟩ := by
  induction u with
  | nil =>
    intro f o r p q
    exact StepsTo.single (patProg_split_nil a₀ pre cell post d f o _ _ q)
  | cons a u ih =>
    intro f o r p q
    have h := StepsTo.head (patProg_split_cons a₀ pre cell post d f u o _ _ q a)
      (ih true o (r + 1) (p + 1) q)
    have e₁ : r + 1 + u.length = r + (a :: u).length := by simp; omega
    have e₂ : p + 1 + u.length = p + (a :: u).length := by simp; omega
    rw [e₁, e₂] at h
    exact h

/-- With at least `d` letters on the counter, the test of the outer loop takes `d` letters off
and starts the word of `cell`. -/
theorem patProg_outer_of_le (hd : 0 < d) (f : Bool) (i o p q : List A) {c : ℕ} (h : d ≤ c) :
    TM2.step (patProg a₀ pre cell post d) ⟨some .outer, f, sqStk i o (List.replicate c a₀) p q⟩ =
      some ⟨some (cellFwd pre.length cell.length (cell.length - 1)), true,
        sqStk i o (List.replicate (c - d) a₀) p q⟩ := by
  have h' : d ≤ (sqStk i o (List.replicate c a₀) p q 2).length := by simpa using h
  simp only [TM2.step, patProg, Option.some.injEq]
  rw [TM2.stepAux_popCount_of_le _ _ _ _ _ _ h']
  simp [TM2.stepAux, Nat.pos_iff_ne_zero.1 hd]

/-- With fewer than `d` letters on the counter, the test of the outer loop empties the counter
and starts the word of `pre`. -/
theorem patProg_outer_of_lt (f : Bool) (i o p q : List A) {c : ℕ} (h : c < d) :
    TM2.step (patProg a₀ pre cell post d) ⟨some .outer, f, sqStk i o (List.replicate c a₀) p q⟩ =
      some ⟨some (preFwd pre.length cell.length (pre.length - 1)), false, sqStk i o [] p q⟩ := by
  have h' : (sqStk i o (List.replicate c a₀) p q 2).length < d := by simpa using h
  simp only [TM2.step, patProg, Option.some.injEq]
  rw [TM2.stepAux_popCount_of_lt _ _ _ _ _ _ h']
  simp [TM2.stepAux]

/-- The loops of the pairs of `cell` write the word of `cell` and return to the test of the outer
loop. -/
theorem patProg_cell (n : ℕ) (f : Bool) (i o r : List A) :
    StepsTo (TM2.step (patProg a₀ pre cell post d)) (cell.length * (2 * n + 2))
      ⟨some (cellFwd pre.length cell.length (cell.length - 1)), f,
        sqStk i o r (List.replicate n a₀) []⟩
      ⟨some .outer, if cell.length = 0 then f else false,
        sqStk i ((cell.flatMap fun s => s.1 ++ rep n s.2) ++ o) r (List.replicate n a₀) []⟩ := by
  rcases Nat.eq_zero_or_pos cell.length with h0 | hpos
  · have hc : cell = [] := List.length_eq_zero_iff.1 h0
    subst hc
    have h := StepsTo.refl (TM2.step (patProg a₀ pre [] post d))
      ⟨some .outer, f, sqStk i o r (List.replicate n a₀) []⟩
    simpa [cellFwd] using h
  · have h := stepsTo_pairs (a₀ := a₀) (m := patProg a₀ pre cell post d) cell
      (cellFwd pre.length cell.length) (cellBwd pre.length cell.length) .outer
      (fun j hj => by simp [cellFwd, cellBwd, hj, patProg])
      (fun j hj => by simp [cellBwd, hj, patProg]) n i r (cell.length - 1) (by omega) f o
    have e₁ : cell.length - 1 + 1 = cell.length := by omega
    rw [e₁, List.take_length] at h
    rw [if_neg (by omega)]
    exact h

/-- The loops of the pairs of `pre` write the word of `pre` and go to the final phase. -/
theorem patProg_pre (n : ℕ) (f : Bool) (i o r : List A) :
    StepsTo (TM2.step (patProg a₀ pre cell post d)) (pre.length * (2 * n + 2))
      ⟨some (preFwd pre.length cell.length (pre.length - 1)), f,
        sqStk i o r (List.replicate n a₀) []⟩
      ⟨some .drain, if pre.length = 0 then f else false,
        sqStk i ((pre.flatMap fun s => s.1 ++ rep n s.2) ++ o) r (List.replicate n a₀) []⟩ := by
  rcases Nat.eq_zero_or_pos pre.length with h0 | hpos
  · have hc : pre = [] := List.length_eq_zero_iff.1 h0
    subst hc
    have h := StepsTo.refl (TM2.step (patProg a₀ [] cell post d))
      ⟨some .drain, f, sqStk i o r (List.replicate n a₀) []⟩
    simpa [preFwd] using h
  · have h := stepsTo_pairs (a₀ := a₀) (m := patProg a₀ pre cell post d) pre
      (preFwd pre.length cell.length) (preBwd pre.length cell.length) .drain
      (fun j hj => by simp [preFwd, preBwd, hj, patProg])
      (fun j hj => by simp [preBwd, hj, patProg]) n i r (pre.length - 1) (by omega) f o
    have e₁ : pre.length - 1 + 1 = pre.length := by omega
    rw [e₁, List.take_length] at h
    rw [if_neg (by omega)]
    exact h

/-- The outer loop: with `c` letters on the counter, the word of `cell` is written `c / d`
times. -/
theorem patProg_outer_loop (hd : 0 < d) (n : ℕ) (i : List A) : ∀ (c : ℕ) (f : Bool) (o : List A),
    ∃ f', StepsTo (TM2.step (patProg a₀ pre cell post d))
      (c / d * (cell.length * (2 * n + 2) + 1) + 1)
      ⟨some .outer, f, sqStk i o (List.replicate c a₀) (List.replicate n a₀) []⟩
      ⟨some (preFwd pre.length cell.length (pre.length - 1)), f',
        sqStk i (rep (c / d) (cell.flatMap fun s => s.1 ++ rep n s.2) ++ o) []
          (List.replicate n a₀) []⟩ := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro f o
    rcases Nat.lt_or_ge c d with hlt | hge
    · refine ⟨false, ?_⟩
      have h := StepsTo.single (patProg_outer_of_lt a₀ pre cell post d f i o
        (List.replicate n a₀) [] hlt)
      rw [Nat.div_eq_of_lt hlt]
      simpa [rep] using h
    · have h₁ := StepsTo.single (patProg_outer_of_le a₀ pre cell post d hd f i o
        (List.replicate n a₀) [] hge)
      have h₂ := patProg_cell a₀ pre cell post d n true i o (List.replicate (c - d) a₀)
      obtain ⟨f', h₃⟩ := ih (c - d) (by omega) (if cell.length = 0 then true else false)
        ((cell.flatMap fun s => s.1 ++ rep n s.2) ++ o)
      refine ⟨f', ?_⟩
      have h := (h₁.trans h₂).trans h₃
      have e₀ : c / d = (c - d) / d + 1 := by
        rw [Nat.div_eq_sub_div hd hge]
      have e₁ : 1 + cell.length * (2 * n + 2) +
          ((c - d) / d * (cell.length * (2 * n + 2) + 1) + 1) =
          c / d * (cell.length * (2 * n + 2) + 1) + 1 := by
        rw [e₀]; ring
      have e₂ : rep ((c - d) / d) (cell.flatMap fun s => s.1 ++ rep n s.2) ++
          ((cell.flatMap fun s => s.1 ++ rep n s.2) ++ o) =
          rep (c / d) (cell.flatMap fun s => s.1 ++ rep n s.2) ++ o := by
        rw [e₀]
        simp [rep, List.replicate_succ']
      rw [e₁, e₂] at h
      exact h

/-- The last phase takes a letter off the block. -/
theorem patProg_drain_cons (f : Bool) (i o r p q : List A) (a : A) :
    TM2.step (patProg a₀ pre cell post d) ⟨some .drain, f, sqStk i o r (a :: p) q⟩ =
      some ⟨some .drain, true, sqStk i o r p q⟩ := by
  simp [TM2.step, TM2.stepAux, patProg]

/-- When the block is empty the machine halts. -/
theorem patProg_drain_nil (f : Bool) (i o r q : List A) :
    TM2.step (patProg a₀ pre cell post d) ⟨some .drain, f, sqStk i o r [] q⟩ =
      some ⟨none, false, sqStk i o r [] q⟩ := by
  simp [TM2.step, TM2.stepAux, patProg]

/-- The last phase empties the block and halts. -/
theorem patProg_drain_loop (p : ℕ) : ∀ (f : Bool) (i o r q : List A),
    StepsTo (TM2.step (patProg a₀ pre cell post d)) (p + 1)
      ⟨some .drain, f, sqStk i o r (List.replicate p a₀) q⟩
      ⟨none, false, sqStk i o r [] q⟩ := by
  induction p with
  | zero =>
    intro f i o r q
    exact StepsTo.single (patProg_drain_nil a₀ pre cell post d f i o r q)
  | succ p ih =>
    intro f i o r q
    exact StepsTo.head (patProg_drain_cons a₀ pre cell post d f i o r (List.replicate p a₀) q a₀)
      (ih true i o r q)

/-- The number of steps of the pattern machine on a word of length `n`. -/
def patTime (kp kc d n : ℕ) : ℕ :=
  n + 1 + (n / d * (kc * (2 * n + 2) + 1) + 1) + kp * (2 * n + 2) + (n + 1)

/-- The whole run of the program on a word `u` of length `n`: it halts with the word of `pre` at
the parameter `n`, then `n / d` copies of the word of `cell`, then `post` on the output, and
nothing else. -/
theorem patProg_stepsTo (hd : 0 < d) (u : List A) :
    StepsTo (TM2.step (patProg a₀ pre cell post d))
      (patTime pre.length cell.length d u.length)
      ⟨some .split, false, sqStk u [] [] [] []⟩
      ⟨none, false, sqStk []
        ((pre.flatMap fun s => s.1 ++ rep u.length s.2) ++
          rep (u.length / d) (cell.flatMap fun s => s.1 ++ rep u.length s.2) ++ post)
        [] [] []⟩ := by
  have h₁ := patProg_split_loop a₀ pre cell post d u false [] 0 0 []
  simp only [List.replicate_zero, Nat.zero_add, List.append_nil] at h₁
  obtain ⟨f', h₂⟩ := patProg_outer_loop a₀ pre cell post d hd u.length [] u.length false post
  have h₃ := patProg_pre a₀ pre cell post d u.length f' []
    (rep (u.length / d) (cell.flatMap fun s => s.1 ++ rep u.length s.2) ++ post) []
  have h₄ := patProg_drain_loop a₀ pre cell post d u.length
    (if pre.length = 0 then f' else false) []
    ((pre.flatMap fun s => s.1 ++ rep u.length s.2) ++
      (rep (u.length / d) (cell.flatMap fun s => s.1 ++ rep u.length s.2) ++ post)) [] []
  have h := ((h₁.trans h₂).trans h₃).trans h₄
  rw [← List.append_assoc] at h
  exact h

end Program

section Machine

variable {A : Type} [Fintype A] (a₀ : A) (pre cell : List (List A × List A)) (post : List A)
  (d : ℕ)

/-- The pattern machine: on a word of length `n` it outputs the word of `pre` at the parameter
`n`, then `n / d` copies of the word of `cell` at the parameter `n`, then `post`. Its program is
`patProg a₀ pre cell post d`. -/
abbrev patMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 1
  Γ := fun _ => A
  Λ := PatLabel pre.length cell.length
  main := .split
  σ := Bool
  initialState := false
  Γk₀Fin := ‹Fintype A›
  m := patProg a₀ pre cell post d

/-- The initial configuration of the pattern machine. -/
theorem patMachine_initList (u : List A) :
    initList (patMachine a₀ pre cell post d) u = ⟨some .split, false, sqStk u [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  fin_cases k
  · exact FinTM2.initList_stk_k₀ (patMachine a₀ pre cell post d) u
  · exact FinTM2.initList_stk_of_ne (patMachine a₀ pre cell post d) u (k := 1)
      (show (1 : Fin 5) ≠ 0 by decide)
  · exact FinTM2.initList_stk_of_ne (patMachine a₀ pre cell post d) u (k := 2)
      (show (2 : Fin 5) ≠ 0 by decide)
  · exact FinTM2.initList_stk_of_ne (patMachine a₀ pre cell post d) u (k := 3)
      (show (3 : Fin 5) ≠ 0 by decide)
  · exact FinTM2.initList_stk_of_ne (patMachine a₀ pre cell post d) u (k := 4)
      (show (4 : Fin 5) ≠ 0 by decide)

/-- The halting configurations of the pattern machine. -/
theorem patMachine_haltList (v : List A) :
    haltList (patMachine a₀ pre cell post d) v = ⟨none, false, sqStk [] v [] [] []⟩ := by
  unfold haltList
  congr 1
  funext k
  fin_cases k
  · exact FinTM2.haltList_stk_of_ne (patMachine a₀ pre cell post d) v (k := 0)
      (show (0 : Fin 5) ≠ 1 by decide)
  · exact FinTM2.haltList_stk_k₁ (patMachine a₀ pre cell post d) v
  · exact FinTM2.haltList_stk_of_ne (patMachine a₀ pre cell post d) v (k := 2)
      (show (2 : Fin 5) ≠ 1 by decide)
  · exact FinTM2.haltList_stk_of_ne (patMachine a₀ pre cell post d) v (k := 3)
      (show (3 : Fin 5) ≠ 1 by decide)
  · exact FinTM2.haltList_stk_of_ne (patMachine a₀ pre cell post d) v (k := 4)
      (show (4 : Fin 5) ≠ 1 by decide)

/-- The pattern machine, bundled with its alphabets. -/
abbrev patAux : TM2ComputableAux A A :=
  ⟨patMachine a₀ pre cell post d, Equiv.refl A, Equiv.refl A⟩

/-- The run of the pattern machine, in the terms of Mathlib. -/
theorem patAux_outputsInTime (hd : 0 < d) (u : List A) :
    Nonempty (TM2OutputsInTime (patAux a₀ pre cell post d).tm
      (u.map (patAux a₀ pre cell post d).inputAlphabet.invFun)
      (some (((pre.flatMap fun s => s.1 ++ rep u.length s.2) ++
        rep (u.length / d) (cell.flatMap fun s => s.1 ++ rep u.length s.2) ++ post).map
          (patAux a₀ pre cell post d).outputAlphabet.invFun))
      (patTime pre.length cell.length d u.length)) := by
  refine FinTM2.nonempty_outputsInTime_iff.2 ⟨_, le_rfl, ?_⟩
  have e₁ : u.map (patAux a₀ pre cell post d).inputAlphabet.invFun = u := List.map_id u
  have e₂ : ∀ w : List A, w.map (patAux a₀ pre cell post d).outputAlphabet.invFun = w :=
    fun w => List.map_id w
  rw [e₁, e₂]
  show StepsTo (TM2.step (patProg a₀ pre cell post d)) _ _ _
  rw [patMachine_initList, patMachine_haltList]
  exact patProg_stepsTo a₀ pre cell post d hd u

end Machine

variable {N : ℕ}

/-- **The pattern machine.** For patterns `pre` and `cell`, a word `post` and a number `d > 0`,
a deterministic multi-stack machine writes, on the input `1ⁿ`, the word of `pre` at the
parameter `n`, then `n / d` copies of the word of `cell` at the parameter `n`, then `post`,
within a number of steps polynomial in `n`. -/
theorem exists_patternMachine (pre cell : Pattern N) (post : List (Instr N)) (d : ℕ) (hd : 0 < d) :
    ∃ (M : Turing.TM2ComputableAux Bool (Instr N)) (p : Polynomial ℕ), ∀ n : ℕ,
      OutputsWithin M (List.replicate n true)
        (evalP pre n ++ rep (n / d) (evalP cell n) ++ post) (p.eval n) := by
  classical
  refine ⟨(FinTM2.repeatAux Bool [Instr.inc]).seq (patAux Instr.inc pre cell post d),
    (Polynomial.X + 1) + 2 * Polynomial.X + 2 +
      (Polynomial.X + 1 + (Polynomial.X *
        (Polynomial.C cell.length * (2 * Polynomial.X + 2) + 1) + 1) +
        Polynomial.C pre.length * (2 * Polynomial.X + 2) + (Polynomial.X + 1)), fun n => ?_⟩
  have h₁ := FinTM2.repeatAux_outputsInTime (αΓ := Bool) [(Instr.inc : Instr N)]
    (List.replicate n true)
  have h₂ := patAux_outputsInTime (Instr.inc : Instr N) pre cell post d hd
    (List.replicate (List.replicate n true).length [(Instr.inc : Instr N)]).flatten
  have h := TM2ComputableAux.seq_outputsInTime _ _ h₁ h₂
  have hlen : (List.replicate (List.replicate n true).length
      [(Instr.inc : Instr N)]).flatten.length = n := by
    simp
  rw [hlen] at h
  refine FinTM2.nonempty_outputsInTime_mono h ?_
  have hdiv : n / d ≤ n := Nat.div_le_self n d
  have hmul : n / d * (cell.length * (2 * n + 2) + 1) ≤ n * (cell.length * (2 * n + 2) + 1) :=
    Nat.mul_le_mul_right _ hdiv
  simp only [List.length_replicate, patTime, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat]
  omega

end Complexity.CircuitAcceptance
