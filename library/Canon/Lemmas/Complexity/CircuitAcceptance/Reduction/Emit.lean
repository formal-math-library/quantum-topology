import Canon.Lemmas.Complexity.CircuitAcceptance.Reduction.Records
import Canon.Lemmas.Complexity.PolyFun.Forward
import Canon.Lemmas.TM2.Table

/-!
# A stack machine that writes the program of a circuit given by its records

There is a machine that, on the records `Complexity.CircuitAcceptance.recCode c` of a circuit
`c`, writes the program `Complexity.CircuitAcceptance.progCode c` in polynomial time
(`Complexity.CircuitAcceptance.exists_emitMachine`).

The machine is given by a table (`Complexity.TM2.Table`) over the letters of the records and
the bits, with three stacks: the input, the output and a counter. It reads the records from
left to right and writes the flags of the symbols of the circuit in their order, so that the
program, which lists the flags from right to left, is left on the output stack. While the
letters `none` of a record `(i, p)` are read, the flags of a rotation to the left are written
for each of them and a letter is put on the counter; at the end of the record the flags of the
gate `i` are written, and then the flags of a rotation to the right for each letter of the
counter. The word left on the output stack is described by a function on words
(`Complexity.CircuitAcceptance.emitRun`), which is computed on the records of a circuit in
`Complexity.CircuitAcceptance.emitRun_recCode`.
-/

namespace Complexity.CircuitAcceptance

open Turing Complexity.TM2 Polynomial

variable {N : ℕ}

/-- The word that the machine puts on its output stack for a symbol: the mirror image of its
flags, as letters of the working alphabet. -/
def emitWord (s : Sym N) : List (Option (Fin N) ⊕ Bool) :=
  (onehot s).reverse.map Sum.inr

/-- The words of the symbol `s` written `n` times. -/
def emitWords (s : Sym N) (n : ℕ) : List (Option (Fin N) ⊕ Bool) :=
  (List.replicate n (emitWord s)).flatten

/-- No word. -/
@[simp]
theorem emitWords_zero (s : Sym N) : emitWords s 0 = [] := rfl

/-- One more word behind. -/
theorem emitWords_succ' (s : Sym N) (n : ℕ) :
    emitWords s (n + 1) = emitWords s n ++ emitWord s := by
  rw [emitWords, List.replicate_succ', List.flatten_append]
  simp [emitWords]

/-- The words of a symbol written `n` times are the image of the mirror images of its flags
written `n` times. -/
theorem emitWords_eq_map (s : Sym N) (n : ℕ) :
    emitWords s n = ((List.replicate n (onehot s).reverse).flatten).map Sum.inr := by
  rw [emitWords, emitWord, List.map_flatten, List.map_replicate]

/-- The word left on the output stack by the machine that is in the state `g` (`none` before
the first record, `some i` inside a record of the gate `i`), has `n` letters on its counter,
`w` on its input stack and `o` on its output stack. -/
def emitRun : Option (Fin N) → ℕ → List (Option (Fin N) ⊕ Bool) →
    List (Option (Fin N) ⊕ Bool) → List (Option (Fin N) ⊕ Bool)
  | none, _, [], o => o
  | some i, n, [], o => emitWords .unrot n ++ (emitWord (.gate i) ++ o)
  | none, _, Sum.inl (some j) :: w, o => emitRun (some j) 0 w o
  | none, n, Sum.inl none :: w, o => emitRun none n w o
  | none, n, Sum.inr _ :: w, o => emitRun none n w o
  | some i, n, Sum.inl none :: w, o => emitRun (some i) (n + 1) w (emitWord .rot ++ o)
  | some i, n, Sum.inl (some j) :: w, o =>
    emitRun (some j) 0 w (emitWords .unrot n ++ (emitWord (.gate i) ++ o))
  | some i, n, Sum.inr _ :: w, o => emitRun (some i) n w o

/-- Inside a record, `p` letters `none` are counted and the flags of `p` rotations to the left
are written. -/
theorem emitRun_replicate_none (i : Fin N) (p n : ℕ) (w o : List (Option (Fin N) ⊕ Bool)) :
    emitRun (some i) n (List.replicate p (Sum.inl none) ++ w) o =
      emitRun (some i) (n + p) w (emitWords .rot p ++ o) := by
  induction p generalizing n o with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append, emitRun, ih, emitWords_succ', List.append_assoc,
      Nat.add_right_comm, Nat.add_assoc]

/-- The image of the program of a circuit with one step. -/
theorem map_progCode_singleton (i : Fin N) (p : ℕ) :
    (progCode [(i, p)]).map Sum.inr =
      emitWords .unrot p ++ (emitWord (.gate i) ++ emitWords .rot p) := by
  rw [progCode_singleton, List.map_append, List.map_append, emitWords_eq_map, emitWords_eq_map]
  rfl

/-- Inside a record, the machine writes the end of the record and then the program of the
circuit whose records are on its input stack. -/
theorem emitRun_some_recCode (c : List (Fin N × ℕ)) (i : Fin N) (n : ℕ)
    (o : List (Option (Fin N) ⊕ Bool)) :
    emitRun (some i) n ((recCode c).map Sum.inl) o =
      (progCode c).map Sum.inr ++ (emitWords .unrot n ++ (emitWord (.gate i) ++ o)) := by
  induction c generalizing i n o with
  | nil => rfl
  | cons s c ih =>
    rw [recCode_cons, List.map_cons, List.map_append, List.map_replicate, emitRun,
      emitRun_replicate_none, ih, progCode_cons, List.map_append, map_progCode_singleton]
    simp only [List.append_assoc, Nat.zero_add]

/-- On the records of a circuit the machine writes the program of the circuit. -/
theorem emitRun_recCode (c : List (Fin N × ℕ)) :
    emitRun none 0 ((recCode c).map Sum.inl) [] = (progCode c).map Sum.inr := by
  cases c with
  | nil => rfl
  | cons s c =>
    rw [recCode_cons, List.map_cons, List.map_append, List.map_replicate, emitRun,
      emitRun_replicate_none, emitRun_some_recCode, progCode_cons, List.map_append,
      map_progCode_singleton]
    simp only [List.append_nil, Nat.zero_add]

/-- Three stacks, as a record: input, output and counter. -/
def stk3 (i o n : List (Option (Fin N) ⊕ Bool)) : Fin 3 → List (Option (Fin N) ⊕ Bool)
  | 0 => i
  | 1 => o
  | 2 => n

/-- The table of the machine. Its labels are the states `Sum.inl g` in which it reads the
input (`g = none` before the first record, `g = some i` inside a record of the gate `i`) and
the states `Sum.inr x` in which it empties the counter before it goes on with the record of
the gate `j` (`x = some j`) or halts (`x = none`). -/
def emitTable (N : ℕ) :
    Table (Fin 3) (Option (Fin N) ⊕ Bool) (Option (Fin N) ⊕ Option (Fin N)) where
  stack
    | Sum.inl _ => 0
    | Sum.inr _ => 2
  act
    | Sum.inl none, some (Sum.inl (some j)) => ([], some (Sum.inl (some j)))
    | Sum.inl none, some (Sum.inl none) => ([], some (Sum.inl none))
    | Sum.inl none, some (Sum.inr _) => ([], some (Sum.inl none))
    | Sum.inl none, none => ([], none)
    | Sum.inl (some i), some (Sum.inl none) =>
      ([(1, emitWord .rot), (2, [Sum.inr true])], some (Sum.inl (some i)))
    | Sum.inl (some i), some (Sum.inl (some j)) =>
      ([(1, emitWord (.gate i))], some (Sum.inr (some j)))
    | Sum.inl (some i), some (Sum.inr _) => ([], some (Sum.inl (some i)))
    | Sum.inl (some i), none => ([(1, emitWord (.gate i))], some (Sum.inr none))
    | Sum.inr x, some _ => ([(1, emitWord .unrot)], some (Sum.inr x))
    | Sum.inr (some j), none => ([], some (Sum.inl (some j)))
    | Sum.inr none, none => ([], none)

section Table

variable (i j : Fin N) (b : Bool) (x : Option (Fin N)) (a : Option (Fin N) ⊕ Bool)
  (w o n : List (Option (Fin N) ⊕ Bool))

/-- Before the first record, the letter of a gate opens its record. -/
theorem emitTable_next_idle_some :
    (emitTable N).next (Sum.inl none) (stk3 (Sum.inl (some j) :: w) o n) =
      (some (Sum.inl (some j)), stk3 w o n) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- Before the first record, a letter `none` is skipped. -/
theorem emitTable_next_idle_none :
    (emitTable N).next (Sum.inl none) (stk3 (Sum.inl none :: w) o n) =
      (some (Sum.inl none), stk3 w o n) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- Before the first record, a bit is skipped. -/
theorem emitTable_next_idle_bit :
    (emitTable N).next (Sum.inl none) (stk3 (Sum.inr b :: w) o n) =
      (some (Sum.inl none), stk3 w o n) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- Before the first record, the machine halts at the end of the input. -/
theorem emitTable_next_idle_nil :
    (emitTable N).next (Sum.inl none) (stk3 [] o n) = (none, stk3 [] o n) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- Inside a record, a letter `none` is counted and the flags of a rotation to the left are
written. -/
theorem emitTable_next_rec_none :
    (emitTable N).next (Sum.inl (some i)) (stk3 (Sum.inl none :: w) o n) =
      (some (Sum.inl (some i)), stk3 w (emitWord .rot ++ o) (Sum.inr true :: n)) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- Inside a record, the letter of the next gate ends the record: the flags of its gate are
written and the counter is to be emptied. -/
theorem emitTable_next_rec_some :
    (emitTable N).next (Sum.inl (some i)) (stk3 (Sum.inl (some j) :: w) o n) =
      (some (Sum.inr (some j)), stk3 w (emitWord (.gate i) ++ o) n) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- Inside a record, a bit is skipped. -/
theorem emitTable_next_rec_bit :
    (emitTable N).next (Sum.inl (some i)) (stk3 (Sum.inr b :: w) o n) =
      (some (Sum.inl (some i)), stk3 w o n) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- Inside a record, the end of the input ends the record: the flags of its gate are written
and the counter is to be emptied. -/
theorem emitTable_next_rec_nil :
    (emitTable N).next (Sum.inl (some i)) (stk3 [] o n) =
      (some (Sum.inr none), stk3 [] (emitWord (.gate i) ++ o) n) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A letter of the counter is removed and the flags of a rotation to the right are written. -/
theorem emitTable_next_flush_cons :
    (emitTable N).next (Sum.inr x) (stk3 w o (a :: n)) =
      (some (Sum.inr x), stk3 w (emitWord .unrot ++ o) n) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- When the counter is empty, the machine goes on with the next record. -/
theorem emitTable_next_flush_some_nil :
    (emitTable N).next (Sum.inr (some j)) (stk3 w o []) = (some (Sum.inl (some j)), stk3 w o []) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- When the counter is empty and the input has ended, the machine halts. -/
theorem emitTable_next_flush_none_nil :
    (emitTable N).next (Sum.inr none) (stk3 w o []) = (none, stk3 w o []) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- Emptying a counter of `m` letters writes the flags of `m` rotations to the right. -/
theorem emitTable_runs_flush (m : ℕ) :
    (emitTable N).Runs m (some (Sum.inr x)) (stk3 w o (List.replicate m (Sum.inr true)))
      (some (Sum.inr x)) (stk3 w (emitWords .unrot m ++ o) []) := by
  induction m generalizing o with
  | zero => exact Table.Runs.refl _ _
  | succ m ih =>
    have h := ih (emitWord .unrot ++ o)
    rw [← List.append_assoc, ← emitWords_succ'] at h
    exact Table.Runs.head (emitTable_next_flush_cons x _ w o _) h

/-- From a reading state with `m` letters on the counter, none before the first record, the
machine halts within `m + 2 + 3 |w|` steps with `emitRun` on its output stack. -/
theorem emitTable_runs (g : Option (Fin N)) (m : ℕ) (hg : g = none → m = 0) :
    ∃ t, t ≤ m + 2 + 3 * w.length ∧
      (emitTable N).Runs t (some (Sum.inl g)) (stk3 w o (List.replicate m (Sum.inr true))) none
        (stk3 [] (emitRun g m w o) []) := by
  induction w generalizing g m o with
  | nil =>
    cases g with
    | none =>
      rw [hg rfl]
      exact ⟨1, by omega, Table.Runs.single (emitTable_next_idle_nil o _)⟩
    | some i =>
      have h₁ := emitTable_runs_flush (N := N) none [] (emitWord (.gate i) ++ o) m
      have h₂ := Table.Runs.single (emitTable_next_flush_none_nil (N := N) []
        (emitWords .unrot m ++ (emitWord (.gate i) ++ o)))
      exact ⟨m + 1 + 1, by omega, Table.Runs.head (emitTable_next_rec_nil i o _) (h₁.trans h₂)⟩
  | cons a w ih =>
    cases g with
    | none =>
      rw [hg rfl]
      rcases a with (_ | j) | b
      · obtain ⟨t, ht, h⟩ := ih o none 0 fun _ => rfl
        exact ⟨t + 1, by simp only [List.length_cons]; omega,
          Table.Runs.head (emitTable_next_idle_none w o _) h⟩
      · obtain ⟨t, ht, h⟩ := ih o (some j) 0 fun h => by cases h
        exact ⟨t + 1, by simp only [List.length_cons]; omega,
          Table.Runs.head (emitTable_next_idle_some j w o _) h⟩
      · obtain ⟨t, ht, h⟩ := ih o none 0 fun _ => rfl
        exact ⟨t + 1, by simp only [List.length_cons]; omega,
          Table.Runs.head (emitTable_next_idle_bit b w o _) h⟩
    | some i =>
      rcases a with (_ | j) | b
      · obtain ⟨t, ht, h⟩ := ih (emitWord .rot ++ o) (some i) (m + 1) fun h => by cases h
        exact ⟨t + 1, by simp only [List.length_cons]; omega,
          Table.Runs.head (emitTable_next_rec_none i w o _) h⟩
      · obtain ⟨t, ht, h⟩ := ih (emitWords .unrot m ++ (emitWord (.gate i) ++ o)) (some j) 0
          fun h => by cases h
        have h₁ := emitTable_runs_flush (N := N) (some j) w (emitWord (.gate i) ++ o) m
        have h₂ := Table.Runs.single (emitTable_next_flush_some_nil (N := N) j w
          (emitWords .unrot m ++ (emitWord (.gate i) ++ o)))
        exact ⟨m + 1 + t + 1, by simp only [List.length_cons]; omega,
          Table.Runs.head (emitTable_next_rec_some i j w o _) ((h₁.trans h₂).trans h)⟩
      · obtain ⟨t, ht, h⟩ := ih o (some i) m fun h => by cases h
        exact ⟨t + 1, by simp only [List.length_cons]; omega,
          Table.Runs.head (emitTable_next_rec_bit i b w o _) h⟩

end Table

/-- The stacks of the machine at its start. -/
theorem stk3_input (w : List (Option (Fin N) ⊕ Bool)) :
    (fun k : Fin 3 => if k = 0 then w else []) = stk3 w [] [] :=
  funext fun k => by fin_cases k <;> rfl

/-- The stacks of the machine at its end. -/
theorem stk3_output (w : List (Option (Fin N) ⊕ Bool)) :
    (fun k : Fin 3 => if k = 1 then w else []) = stk3 [] w [] :=
  funext fun k => by fin_cases k <;> rfl

/-- The word that the machine leaves on its output stack is computed in linear time. -/
theorem polyFun_emitRun (N : ℕ) :
    PolyFun fun w : List (Option (Fin N) ⊕ Bool) => emitRun none 0 w [] := by
  refine polyFun_iff.2 ⟨(emitTable N).aux 0 1 (Sum.inl none), 3 * X + 2, fun w => ?_⟩
  obtain ⟨t, ht, h⟩ := emitTable_runs w [] none 0 fun _ => rfl
  refine Table.aux_outputsInTime (emitTable N) 0 1 (Sum.inl none) (t := (3 * X + 2).eval w.length)
    (n := t) ?_ ?_
  · simp only [eval_add, eval_mul, eval_ofNat, eval_X]
    omega
  · rw [stk3_input, stk3_output]
    exact h

/-- There is a machine that writes the program of a circuit on the records of the circuit, in
time polynomial in their length. -/
theorem exists_emitMachine (N : ℕ) :
    ∃ (M : Turing.TM2ComputableAux (Option (Fin N)) Bool) (p : Polynomial ℕ),
      ∀ c : List (Fin N × ℕ),
        OutputsWithin M (recCode c) (progCode c) (p.eval (recCode c).length) := by
  have h₁ : PolyFun (List.map (Sum.inl : Option (Fin N) → Option (Fin N) ⊕ Bool)) :=
    polyFun_map _
  have h₃ : PolyFun (List.map (fun a : Option (Fin N) ⊕ Bool => a.elim (fun _ => false) id)) :=
    polyFun_map _
  obtain ⟨M, p, h⟩ := polyFun_iff.1 (h₃.comp ((polyFun_emitRun N).comp h₁))
  refine ⟨M, p, fun c => ?_⟩
  have hc := h (recCode c)
  rw [emitRun_recCode, List.map_map] at hc
  have e : (progCode c).map ((fun a : Option (Fin N) ⊕ Bool => a.elim (fun _ => false) id) ∘
      Sum.inr) = progCode c := by
    rw [show ((fun a : Option (Fin N) ⊕ Bool => a.elim (fun _ => false) id) ∘ Sum.inr) = id from
      rfl, List.map_id]
  rwa [e] at hc

end Complexity.CircuitAcceptance
