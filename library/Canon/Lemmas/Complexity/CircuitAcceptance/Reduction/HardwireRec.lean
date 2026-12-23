import Canon.Lemmas.Complexity.CircuitAcceptance.Reduction.LengthPoly
import Canon.Lemmas.Complexity.CircuitAcceptance.Reduction.Records
import Canon.Lemmas.Complexity.PolyFun.Forward

/-!
# A stack machine that writes the records of the NOT gates of an input

The circuit of the reduction to the circuit acceptance problem begins with the NOT gates that
write the input `x`: one at each qubit where `x` has the bit `true`
(`Complexity.CircuitAcceptance.hardwire`). This file builds a machine that writes the records of
these gates on the input `x`, in time polynomial in `|x|`
(`Complexity.CircuitAcceptance.exists_hardwireMachine`).

The machine is given by a table (`Complexity.TM2.Table`) over the alphabet of bits: it writes
the word `Complexity.CircuitAcceptance.hardwireBits 0 x`, in which the letter `true` stands for
the NOT gate and the letter `false` for a step to the right. It first turns the input around on
a second stack, counting its letters on a third one; then it takes the bits from the last one
to the first, the counter holding the position of the bit, and for each bit `true` writes as
many letters `false` as the counter says, moving the counter to a spare stack and back, and one
letter `true`. A translation of letters gives the records.
-/

namespace Complexity.CircuitAcceptance

open Turing StateTransition Complexity.TM2 Polynomial

variable {N : ℕ}

/-! ### Words -/

/-- The word of bits with, for each letter `true` of `x`, the letter `true` followed by as many
letters `false` as the position of the letter in `x` says, the positions being counted from
`j`. -/
def hardwireBits : ℕ → List Bool → List Bool
  | _, [] => []
  | j, true :: x => true :: (List.replicate j false ++ hardwireBits (j + 1) x)
  | j, false :: x => hardwireBits (j + 1) x

/-- The word of a concatenation: the positions of the second part are counted from the end of
the first. -/
theorem hardwireBits_append (j : ℕ) (u v : List Bool) :
    hardwireBits j (u ++ v) = hardwireBits j u ++ hardwireBits (j + u.length) v := by
  induction u generalizing j with
  | nil => rfl
  | cons b u ih =>
    have e : j + 1 + u.length = j + (b :: u).length := by
      rw [List.length_cons]
      omega
    cases b
    · change hardwireBits (j + 1) (u ++ v) = hardwireBits (j + 1) u ++ _
      rw [ih, e]
    · change true :: (List.replicate j false ++ hardwireBits (j + 1) (u ++ v)) =
        true :: (List.replicate j false ++ hardwireBits (j + 1) u) ++ _
      rw [ih, e, List.cons_append, List.append_assoc]

/-- The letter `true` read as the NOT gate and the letter `false` as a step to the right, the
word `hardwireBits j x` is the word of the records of the NOT gates that write `x` from the
qubit `j` on. -/
theorem map_hardwireBits (iX : Fin N) (j : ℕ) (x : List Bool) :
    (hardwireBits j x).map (fun b => if b then some iX else none) =
      recCode (hardwire iX j x) := by
  induction x generalizing j with
  | nil => rfl
  | cons b x ih =>
    cases b
    · exact ih (j + 1)
    · change (true :: (List.replicate j false ++ hardwireBits (j + 1) x)).map _ =
        recCode ((iX, j) :: hardwire iX (j + 1) x)
      rw [recCode_cons, ← ih (j + 1)]
      simp

/-! ### The table -/

/-- The labels of the machine that writes the records of the NOT gates of an input. -/
inductive HardwireLabel : Type
  | rev : HardwireLabel
  | main : HardwireLabel
  | bit : HardwireLabel
  | fwd : HardwireLabel
  | back : HardwireLabel
  deriving DecidableEq

/-- The type `HardwireLabel` of the labels of the machine is finite. -/
instance : Fintype HardwireLabel where
  elems := {.rev, .main, .bit, .fwd, .back}
  complete := fun x => by cases x <;> simp

/-- The table of the machine that writes `hardwireBits 0 x` on the input `x`. Its stacks are
the input, the output, the input turned around, the counter and a spare stack. At `rev` the
input is turned around and its letters are counted. At `main` the counter is decreased, and the
machine halts when it is used up; at `bit` the next bit is taken, the last one first. For a bit
`true` the counter is moved to the spare stack (`fwd`), a letter `false` being written on the
output for each of its letters, and moved back (`back`), and a letter `true` is written. -/
def hardwireTable : Table (Fin 5) Bool HardwireLabel where
  stack
    | .rev => 0
    | .main => 3
    | .bit => 2
    | .fwd => 3
    | .back => 4
  act
    | .rev, some b => ([(2, [b]), (3, [true])], some .rev)
    | .rev, none => ([], some .main)
    | .main, some _ => ([], some .bit)
    | .main, none => ([], none)
    | .bit, some true => ([], some .fwd)
    | .bit, some false => ([], some .main)
    | .bit, none => ([], none)
    | .fwd, some _ => ([(4, [true]), (1, [false])], some .fwd)
    | .fwd, none => ([], some .back)
    | .back, some _ => ([(3, [true])], some .back)
    | .back, none => ([(1, [true])], some .main)

/-- At `rev` with a letter `x` on the input, the table moves `x` to the stack of the input turned
around, puts a letter `true` on the counter and stays at `rev`. -/
theorem hardwireTable_next_rev_cons (x : Bool) (i o r c s : List Bool) :
    hardwireTable.next .rev (stk5 (x :: i) o r c s) =
      (some .rev, stk5 i o (x :: r) (true :: c) s) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- At `rev` with the input used up, the table goes to `main` and keeps the stacks. -/
theorem hardwireTable_next_rev_nil (o r c s : List Bool) :
    hardwireTable.next .rev (stk5 [] o r c s) = (some .main, stk5 [] o r c s) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- At `main` with a letter on the counter, the table takes this letter off and goes to `bit`. -/
theorem hardwireTable_next_main_cons (x : Bool) (i o r c s : List Bool) :
    hardwireTable.next .main (stk5 i o r (x :: c) s) = (some .bit, stk5 i o r c s) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- At `main` with the counter used up, the table halts and keeps the stacks. -/
theorem hardwireTable_next_main_nil (i o r s : List Bool) :
    hardwireTable.next .main (stk5 i o r [] s) = (none, stk5 i o r [] s) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- At `bit` with the bit `true` on the stack of the input turned around, the table takes this bit
off and goes to `fwd`. -/
theorem hardwireTable_next_bit_true (i o r c s : List Bool) :
    hardwireTable.next .bit (stk5 i o (true :: r) c s) = (some .fwd, stk5 i o r c s) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- At `bit` with the bit `false` on the stack of the input turned around, the table takes this bit
off and goes to `main`. -/
theorem hardwireTable_next_bit_false (i o r c s : List Bool) :
    hardwireTable.next .bit (stk5 i o (false :: r) c s) = (some .main, stk5 i o r c s) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- At `fwd` with a letter on the counter, the table takes this letter off, puts a letter `true` on
the spare stack, writes a letter `false` on the output and stays at `fwd`. -/
theorem hardwireTable_next_fwd_cons (x : Bool) (i o r c s : List Bool) :
    hardwireTable.next .fwd (stk5 i o r (x :: c) s) =
      (some .fwd, stk5 i (false :: o) r c (true :: s)) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- At `fwd` with the counter used up, the table goes to `back` and keeps the stacks. -/
theorem hardwireTable_next_fwd_nil (i o r s : List Bool) :
    hardwireTable.next .fwd (stk5 i o r [] s) = (some .back, stk5 i o r [] s) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- At `back` with a letter on the spare stack, the table takes this letter off, puts a letter
`true` on the counter and stays at `back`. -/
theorem hardwireTable_next_back_cons (x : Bool) (i o r c s : List Bool) :
    hardwireTable.next .back (stk5 i o r c (x :: s)) =
      (some .back, stk5 i o r (true :: c) s) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- At `back` with the spare stack used up, the table writes a letter `true` on the output and goes
to `main`. -/
theorem hardwireTable_next_back_nil (i o r c : List Bool) :
    hardwireTable.next .back (stk5 i o r c []) = (some .main, stk5 i (true :: o) r c []) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-! ### Runs -/

/-- A letter `false` in front of a word may be counted with the letters `false` before it. -/
theorem replicate_false_append_cons (n : ℕ) (o : List Bool) :
    List.replicate n false ++ false :: o = List.replicate (n + 1) false ++ o := by
  rw [List.replicate_succ', List.append_assoc]
  rfl

/-- The input is turned around and its letters are counted. -/
theorem hardwireTable_runs_rev (i o r c s : List Bool) :
    hardwireTable.Runs (i.length + 1) (some .rev) (stk5 i o r c s) (some .main)
      (stk5 [] o (i.reverse ++ r) (List.replicate i.length true ++ c) s) := by
  induction i generalizing r c with
  | nil => exact Table.Runs.single (hardwireTable_next_rev_nil o r c s)
  | cons x i ih =>
    have h := ih (x :: r) (true :: c)
    rw [replicate_true_append_cons] at h
    rw [List.reverse_cons, List.append_assoc]
    exact Table.Runs.head (hardwireTable_next_rev_cons x i o r c s) h

/-- The counter is moved to the spare stack, a letter `false` being written for each of its
letters. -/
theorem hardwireTable_runs_fwd (n : ℕ) (i o r s : List Bool) :
    hardwireTable.Runs (n + 1) (some .fwd) (stk5 i o r (List.replicate n true) s) (some .back)
      (stk5 i (List.replicate n false ++ o) r [] (List.replicate n true ++ s)) := by
  induction n generalizing o s with
  | zero => exact Table.Runs.single (hardwireTable_next_fwd_nil i o r s)
  | succ n ih =>
    have h := ih (false :: o) (true :: s)
    rw [replicate_true_append_cons, replicate_false_append_cons] at h
    exact Table.Runs.head (hardwireTable_next_fwd_cons true i o r _ s) h

/-- The counter is moved back, and a letter `true` is written. -/
theorem hardwireTable_runs_back (n : ℕ) (i o r c : List Bool) :
    hardwireTable.Runs (n + 1) (some .back) (stk5 i o r c (List.replicate n true)) (some .main)
      (stk5 i (true :: o) r (List.replicate n true ++ c) []) := by
  induction n generalizing c with
  | zero => exact Table.Runs.single (hardwireTable_next_back_nil i o r c)
  | succ n ih =>
    have h := ih (true :: c)
    rw [replicate_true_append_cons] at h
    exact Table.Runs.head (hardwireTable_next_back_cons true i o r c _) h

/-- A bit `true` at the position `n`: a letter `true` followed by `n` letters `false` is put in
front of the output. -/
theorem hardwireTable_runs_round_true (n : ℕ) (i o r : List Bool) :
    hardwireTable.Runs (2 * n + 4) (some .main)
      (stk5 i o (true :: r) (List.replicate (n + 1) true) []) (some .main)
      (stk5 i (true :: (List.replicate n false ++ o)) r (List.replicate n true) []) := by
  have h₁ : hardwireTable.Runs 1 (some .main)
      (stk5 i o (true :: r) (List.replicate (n + 1) true) []) (some .bit)
      (stk5 i o (true :: r) (List.replicate n true) []) :=
    Table.Runs.single (hardwireTable_next_main_cons true i o _ _ [])
  have h₂ : hardwireTable.Runs 1 (some .bit) (stk5 i o (true :: r) (List.replicate n true) [])
      (some .fwd) (stk5 i o r (List.replicate n true) []) :=
    Table.Runs.single (hardwireTable_next_bit_true i o r _ [])
  have h₃ := hardwireTable_runs_fwd n i o r []
  rw [List.append_nil] at h₃
  have h₄ := hardwireTable_runs_back n i (List.replicate n false ++ o) r []
  rw [List.append_nil] at h₄
  have h := ((h₁.trans h₂).trans h₃).trans h₄
  have e : 1 + 1 + (n + 1) + (n + 1) = 2 * n + 4 := by omega
  rw [e] at h
  exact h

/-- A bit `false`: the output does not change. -/
theorem hardwireTable_runs_round_false (n : ℕ) (i o r : List Bool) :
    hardwireTable.Runs 2 (some .main) (stk5 i o (false :: r) (List.replicate (n + 1) true) [])
      (some .main) (stk5 i o r (List.replicate n true) []) := by
  have h₁ : hardwireTable.Runs 1 (some .main)
      (stk5 i o (false :: r) (List.replicate (n + 1) true) []) (some .bit)
      (stk5 i o (false :: r) (List.replicate n true) []) :=
    Table.Runs.single (hardwireTable_next_main_cons true i o _ _ [])
  have h₂ : hardwireTable.Runs 1 (some .bit) (stk5 i o (false :: r) (List.replicate n true) [])
      (some .main) (stk5 i o r (List.replicate n true) []) :=
    Table.Runs.single (hardwireTable_next_bit_false i o r _ [])
  exact h₁.trans h₂

/-- The bits are taken from the last one to the first: the word of the input is put in front of
the output. -/
theorem hardwireTable_runs_main (r o : List Bool) :
    ∃ n, n ≤ r.length * (2 * r.length + 2) + 1 ∧
      hardwireTable.Runs n (some .main) (stk5 [] o r (List.replicate r.length true) []) none
        (stk5 [] (hardwireBits 0 r.reverse ++ o) [] [] []) := by
  induction r generalizing o with
  | nil => exact ⟨1, le_rfl, Table.Runs.single (hardwireTable_next_main_nil [] o [] [])⟩
  | cons b r ih =>
    have e : (r.length + 1) * (2 * (r.length + 1) + 2) =
        r.length * (2 * r.length + 2) + 4 * r.length + 4 := by ring
    rw [List.length_cons, List.reverse_cons, hardwireBits_append, Nat.zero_add,
      List.length_reverse, e]
    cases b
    · obtain ⟨n, hn, h⟩ := ih o
      refine ⟨2 + n, by omega, ?_⟩
      have h' := (hardwireTable_runs_round_false r.length [] o r).trans h
      change hardwireTable.Runs (2 + n) _ _ none
        (stk5 [] ((hardwireBits 0 r.reverse ++ []) ++ o) [] [] [])
      rwa [List.append_nil]
    · obtain ⟨n, hn, h⟩ := ih (true :: (List.replicate r.length false ++ o))
      refine ⟨2 * r.length + 4 + n, by omega, ?_⟩
      have h' := (hardwireTable_runs_round_true r.length [] o r).trans h
      change hardwireTable.Runs (2 * r.length + 4 + n) _ _ none
        (stk5 [] ((hardwireBits 0 r.reverse ++ true :: (List.replicate r.length false ++ [])) ++
          o) [] [] [])
      rwa [List.append_nil, List.append_assoc]

/-- The run of the machine on the input `x`. -/
theorem hardwireTable_runs (x : List Bool) :
    ∃ n, n ≤ 2 * x.length ^ 2 + 3 * x.length + 2 ∧
      hardwireTable.Runs n (some .rev) (stk5 x [] [] [] []) none
        (stk5 [] (hardwireBits 0 x) [] [] []) := by
  have h₁ := hardwireTable_runs_rev x [] [] [] []
  obtain ⟨n, hn, h₂⟩ := hardwireTable_runs_main x.reverse []
  rw [List.length_reverse] at hn h₂
  rw [List.reverse_reverse, List.append_nil] at h₂
  rw [List.append_nil, List.append_nil] at h₁
  have e : x.length * (2 * x.length + 2) = 2 * x.length ^ 2 + 2 * x.length := by ring
  exact ⟨x.length + 1 + n, by omega, h₁.trans h₂⟩

/-! ### The machine -/

/-- The word `hardwireBits 0 x` is computed from `x` in polynomial time. -/
theorem polyFun_hardwireBits : PolyFun (hardwireBits 0) :=
  polyFun_iff.2 ⟨hardwireTable.aux 0 1 .rev, 2 * X ^ 2 + 3 * X + 2, fun x => by
    obtain ⟨n, hn, h⟩ := hardwireTable_runs x
    refine Table.aux_outputsInTime hardwireTable 0 1 .rev ?_ ?_ (n := n)
    · simpa using hn
    · rw [stk5_input, stk5_output]
      exact h⟩

/-- There is a machine that writes, on every word `x` of bits, the records of the NOT gates
(index `iX`) that write `x` from the qubit `0` on, in time polynomial in `|x|`. -/
theorem exists_hardwireMachine (iX : Fin N) :
    ∃ (M : Turing.TM2ComputableAux Bool (Option (Fin N))) (p : Polynomial ℕ),
      ∀ x : List Bool, OutputsWithin M x (recCode (hardwire iX 0 x)) (p.eval x.length) :=
  polyFun_iff.1 (((polyFun_map fun b : Bool => if b then some iX else none).comp
    polyFun_hardwireBits).congr fun x => map_hardwireBits iX 0 x)

end Complexity.CircuitAcceptance
