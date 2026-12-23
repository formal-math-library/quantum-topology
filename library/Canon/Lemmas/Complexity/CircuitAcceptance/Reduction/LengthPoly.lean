import Canon.Complexity.Basic
import Canon.Lemmas.Complexity.SeqComp
import Canon.Lemmas.TM2.Table

/-!
# A stack machine that writes a polynomial of the length of its input in unary

For a polynomial `a` with natural coefficients there is a machine that, on a word `x` of bits,
writes `|x| + a(|x|)` letters `true`, in time polynomial in `|x|`
(`Complexity.CircuitAcceptance.exists_lengthPolyMachine`). This is the number of qubits of the
circuit of a uniform family on the inputs of length `|x|`, written in unary.

The machine evaluates `a` by Horner's rule on words `1^v 0 1^n`: a first machine turns `x` into
`0 1^|x|`, one machine for each coefficient `c` of `a`, from the leading one on, turns
`1^v 0 1^n` into `1^(v * n + c) 0 1^n`, and a last machine removes the separator. The machines
are given by tables (`Complexity.TM2.Table`) and run one after the other
(`Turing.TM2ComputableAux.seq`).
-/

namespace Complexity.CircuitAcceptance

/-- The labels of the machine of a step of Horner's rule. -/
inductive HornerLabel : Type
  | stash : HornerLabel
  | load : HornerLabel
  | unit : HornerLabel
  | fwd : HornerLabel
  | back : HornerLabel
  | clean : HornerLabel
  deriving DecidableEq

/-- The six labels of `HornerLabel` form a finite type. -/
instance : Fintype HornerLabel where
  elems := {.stash, .load, .unit, .fwd, .back, .clean}
  complete := fun x => by cases x <;> simp

open Turing StateTransition Complexity.TM2 Polynomial

/-! ### Words -/

/-- The word `1^v 0 1^n`: `v` letters `true`, one letter `false`, `n` letters `true`. -/
def hornerWord (v n : ℕ) : List Bool :=
  List.replicate v true ++ false :: List.replicate n true

/-- The word `hornerWord v n` has `v + n + 1` letters. -/
theorem length_hornerWord (v n : ℕ) : (hornerWord v n).length = v + n + 1 := by
  simp [hornerWord]
  omega

/-- A letter `true` in front of a word may be counted with the letters `true` before it. -/
theorem replicate_true_append_cons (n : ℕ) (o : List Bool) :
    List.replicate n true ++ true :: o = List.replicate (n + 1) true ++ o := by
  rw [List.replicate_succ', List.append_assoc]
  rfl

/-- Horner's rule: the value `v` is multiplied by `n` and increased by each coefficient of the
list in turn. -/
def hornerVal (n : ℕ) : List ℕ → ℕ → ℕ
  | [], v => v
  | c :: cs, v => hornerVal n cs (v * n + c)

/-- Horner's rule on the coefficients of a polynomial, the leading one first. -/
theorem hornerVal_coeff (a : Polynomial ℕ) (n d v : ℕ) :
    hornerVal n ((List.range (d + 1)).reverse.map a.coeff) v =
      v * n ^ (d + 1) + ∑ i ∈ Finset.range (d + 1), a.coeff i * n ^ i := by
  induction d generalizing v with
  | zero => simp [hornerVal]
  | succ d ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, hornerVal, ih, Finset.sum_range_succ _ (d + 1)]
    ring

/-- Horner's rule on all the coefficients of a polynomial gives its value. -/
theorem hornerVal_eq_eval (a : Polynomial ℕ) (n : ℕ) :
    hornerVal n ((List.range (a.natDegree + 1)).reverse.map a.coeff) 0 = a.eval n := by
  rw [hornerVal_coeff, zero_mul, zero_add, eval_eq_sum_range]

/-! ### The first machine: `x ↦ 0 1^|x|` -/

/-- Two stacks, as a record: input and output. -/
def stk2 (i o : List Bool) : Fin 2 → List Bool
  | 0 => i
  | 1 => o

/-- The table of the first machine: a letter `true` is written for each letter of the input,
and a letter `false` at the end. -/
def initTable : Table (Fin 2) Bool Unit where
  stack := fun _ => 0
  act
    | _, some _ => ([(1, [true])], some ())
    | _, none => ([(1, [false])], none)

/-- A step of `initTable` when the stack `i` of `stk2` has `b` on top: it pops it from `i` and
pushes `true` on the stack `o`, and goes on. -/
theorem initTable_next_cons (b : Bool) (i o : List Bool) :
    initTable.next () (stk2 (b :: i) o) = (some (), stk2 i (true :: o)) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `initTable` when the stack `i` of `stk2` is empty: it pushes `false` on the stack `o`,
and halts. -/
theorem initTable_next_nil (o : List Bool) :
    initTable.next () (stk2 [] o) = (none, stk2 [] (false :: o)) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- From the input `i` and the output `o`, the machine of `initTable` halts after `i.length + 1`
steps, with the input empty and the word `false :: (List.replicate i.length true ++ o)` on the
output. -/
theorem initTable_runs (i o : List Bool) :
    initTable.Runs (i.length + 1) (some ()) (stk2 i o) none
      (stk2 [] (false :: (List.replicate i.length true ++ o))) := by
  induction i generalizing o with
  | nil => exact Table.Runs.single (initTable_next_nil o)
  | cons b i ih =>
    have h := ih (true :: o)
    rw [replicate_true_append_cons] at h
    exact Table.Runs.head (initTable_next_cons b i o) h

/-- The stacks of the first machine at its start. -/
theorem stk2_input (w : List Bool) : (fun k : Fin 2 => if k = 0 then w else []) = stk2 w [] :=
  funext fun k => by fin_cases k <;> rfl

/-- The stacks of the first machine at its end. -/
theorem stk2_output (w : List Bool) : (fun k : Fin 2 => if k = 1 then w else []) = stk2 [] w :=
  funext fun k => by fin_cases k <;> rfl

/-- The first machine: it writes the word `0 1^|x|` on the input `x`. -/
noncomputable def initAux : TM2ComputableAux Bool Bool :=
  initTable.aux 0 1 ()

/-- On the input `x` the first machine writes `0 1^|x|` within `|x| + 1` steps. -/
theorem initAux_outputs (x : List Bool) :
    OutputsWithin initAux x (hornerWord 0 x.length) (x.length + 1) := by
  refine Table.aux_outputsInTime initTable 0 1 () le_rfl ?_
  rw [stk2_input, stk2_output]
  have h := initTable_runs x []
  rwa [List.append_nil] at h

/-! ### The last machine: `1^v 0 1^n ↦ 1^(n + v)` -/

/-- The table of the last machine: the letters `true` are copied, the letters `false` are
dropped. -/
def finishTable : Table (Fin 2) Bool Unit where
  stack := fun _ => 0
  act
    | _, some true => ([(1, [true])], some ())
    | _, some false => ([], some ())
    | _, none => ([], none)

/-- A step of `finishTable` when the stack `i` of `stk2` has `true` on top: it pops it from `i` and
pushes `true` on the stack `o`, and goes on. -/
theorem finishTable_next_true (i o : List Bool) :
    finishTable.next () (stk2 (true :: i) o) = (some (), stk2 i (true :: o)) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `finishTable` when the stack `i` of `stk2` has `false` on top: it pops it from `i`,
and goes on. -/
theorem finishTable_next_false (i o : List Bool) :
    finishTable.next () (stk2 (false :: i) o) = (some (), stk2 i o) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `finishTable` when the stack `i` of `stk2` is empty: it leaves the stacks as they are
and halts. -/
theorem finishTable_next_nil (o : List Bool) :
    finishTable.next () (stk2 [] o) = (none, stk2 [] o) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- In `n` steps the machine of `finishTable` moves `n` letters `true` from the top of the input to
the top of the output, and goes on. -/
theorem finishTable_runs_replicate (n : ℕ) (i o : List Bool) :
    finishTable.Runs n (some ()) (stk2 (List.replicate n true ++ i) o) (some ())
      (stk2 i (List.replicate n true ++ o)) := by
  induction n generalizing o with
  | zero => exact Table.Runs.refl _ _
  | succ n ih =>
    have h := ih (true :: o)
    rw [replicate_true_append_cons] at h
    exact Table.Runs.head (finishTable_next_true _ o) h

/-- On the input `hornerWord v n` with the output empty, the machine of `finishTable` halts after `v
+ n + 2` steps, with the input empty and `n + v` letters `true` on the output. -/
theorem finishTable_runs (v n : ℕ) :
    finishTable.Runs (v + n + 2) (some ()) (stk2 (hornerWord v n) []) none
      (stk2 [] (List.replicate (n + v) true)) := by
  have h₁ := finishTable_runs_replicate v (false :: List.replicate n true) []
  have h₂ : finishTable.Runs 1 (some ()) (stk2 (false :: List.replicate n true)
      (List.replicate v true ++ [])) (some ()) (stk2 (List.replicate n true)
      (List.replicate v true ++ [])) := Table.Runs.single (finishTable_next_false _ _)
  have h₃ := finishTable_runs_replicate n [] (List.replicate v true ++ [])
  rw [List.append_nil] at h₃
  have h₄ : finishTable.Runs 1 (some ()) (stk2 [] (List.replicate n true ++
      (List.replicate v true ++ []))) none (stk2 [] (List.replicate n true ++
      (List.replicate v true ++ []))) := Table.Runs.single (finishTable_next_nil _)
  have h := ((h₁.trans h₂).trans h₃).trans h₄
  rw [List.append_nil, ← List.replicate_add] at h
  have e : v + 1 + n + 1 = v + n + 2 := by omega
  rw [e] at h
  exact h

/-- The last machine: it writes `1^(n + v)` on the input `1^v 0 1^n`. -/
noncomputable def finishAux : TM2ComputableAux Bool Bool :=
  finishTable.aux 0 1 ()

/-- On the input `1^v 0 1^n` the last machine writes `1^(n + v)` within `v + n + 2` steps. -/
theorem finishAux_outputs (v n : ℕ) :
    OutputsWithin finishAux (hornerWord v n) (List.replicate (n + v) true) (v + n + 2) := by
  refine Table.aux_outputsInTime finishTable 0 1 () le_rfl ?_
  rw [stk2_input, stk2_output]
  exact finishTable_runs v n

/-! ### The machine of a step of Horner's rule: `1^v 0 1^n ↦ 1^(v * n + c) 0 1^n` -/

/-- Five stacks, as a record: input, output, the value `v`, and the two stacks between which
the block `1^n` is moved. -/
def stk5 (i o v a b : List Bool) : Fin 5 → List Bool
  | 0 => i
  | 1 => o
  | 2 => v
  | 3 => a
  | 4 => b

/-- The table of the machine of a step of Horner's rule with the coefficient `c`. At `stash` the
value `1^v` is moved from the input to its stack, up to the separator. At `load` the block `1^n`
is moved from the input to its stack and copied to the output, followed by a separator. At
`unit` a letter of the value is taken, if there is one, and the block is moved to its second
stack (`fwd`), a letter being written on the output for each of its letters, and moved back
(`back`); when the value is used up, `1^c` is written on the output and the block is removed
(`clean`). -/
def hornerTable (c : ℕ) : Table (Fin 5) Bool HornerLabel where
  stack
    | .stash => 0
    | .load => 0
    | .unit => 2
    | .fwd => 3
    | .back => 4
    | .clean => 3
  act
    | .stash, some true => ([(2, [true])], some .stash)
    | .stash, _ => ([], some .load)
    | .load, some _ => ([(3, [true]), (1, [true])], some .load)
    | .load, none => ([(1, [false])], some .unit)
    | .unit, some _ => ([], some .fwd)
    | .unit, none => ([(1, List.replicate c true)], some .clean)
    | .fwd, some _ => ([(4, [true]), (1, [true])], some .fwd)
    | .fwd, none => ([], some .back)
    | .back, some _ => ([(3, [true])], some .back)
    | .back, none => ([], some .unit)
    | .clean, some _ => ([], some .clean)
    | .clean, none => ([], none)

section Horner

variable (c : ℕ)

/-- A step of `hornerTable c` at the label `.stash` when the stack `i` of `stk5` has `true` on top:
it pops it from `i` and pushes `true` on the stack `v`, and stays at that label. -/
theorem hornerTable_next_stash_true (i o v a b : List Bool) :
    (hornerTable c).next .stash (stk5 (true :: i) o v a b) =
      (some .stash, stk5 i o (true :: v) a b) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `hornerTable c` at the label `.stash` when the stack `i` of `stk5` has `false` on top:
it pops it from `i`, and goes to the label `.load`. -/
theorem hornerTable_next_stash_false (i o v a b : List Bool) :
    (hornerTable c).next .stash (stk5 (false :: i) o v a b) = (some .load, stk5 i o v a b) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `hornerTable c` at the label `.load` when the stack `i` of `stk5` has `x` on top: it
pops it from `i`, pushes `true` on the stack `o` and pushes `true` on the stack `a`, and stays at
that label. -/
theorem hornerTable_next_load_cons (x : Bool) (i o v a b : List Bool) :
    (hornerTable c).next .load (stk5 (x :: i) o v a b) =
      (some .load, stk5 i (true :: o) v (true :: a) b) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `hornerTable c` at the label `.load` when the stack `i` of `stk5` is empty: it pushes
`false` on the stack `o`, and goes to the label `.unit`. -/
theorem hornerTable_next_load_nil (o v a b : List Bool) :
    (hornerTable c).next .load (stk5 [] o v a b) = (some .unit, stk5 [] (false :: o) v a b) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `hornerTable c` at the label `.unit` when the stack `v` of `stk5` has `x` on top: it
pops it from `v`, and goes to the label `.fwd`. -/
theorem hornerTable_next_unit_cons (x : Bool) (i o v a b : List Bool) :
    (hornerTable c).next .unit (stk5 i o (x :: v) a b) = (some .fwd, stk5 i o v a b) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `hornerTable c` at the label `.unit` when the stack `v` of `stk5` is empty: it puts
the list `List.replicate c true` on top of the stack `o`, and goes to the label `.clean`. -/
theorem hornerTable_next_unit_nil (i o a b : List Bool) :
    (hornerTable c).next .unit (stk5 i o [] a b) =
      (some .clean, stk5 i (List.replicate c true ++ o) [] a b) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `hornerTable c` at the label `.fwd` when the stack `a` of `stk5` has `x` on top: it
pops it from `a`, pushes `true` on the stack `o` and pushes `true` on the stack `b`, and stays at
that label. -/
theorem hornerTable_next_fwd_cons (x : Bool) (i o v a b : List Bool) :
    (hornerTable c).next .fwd (stk5 i o v (x :: a) b) =
      (some .fwd, stk5 i (true :: o) v a (true :: b)) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `hornerTable c` at the label `.fwd` when the stack `a` of `stk5` is empty: it leaves
the stacks as they are and goes to the label `.back`. -/
theorem hornerTable_next_fwd_nil (i o v b : List Bool) :
    (hornerTable c).next .fwd (stk5 i o v [] b) = (some .back, stk5 i o v [] b) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `hornerTable c` at the label `.back` when the stack `b` of `stk5` has `x` on top: it
pops it from `b` and pushes `true` on the stack `a`, and stays at that label. -/
theorem hornerTable_next_back_cons (x : Bool) (i o v a b : List Bool) :
    (hornerTable c).next .back (stk5 i o v a (x :: b)) = (some .back, stk5 i o v (true :: a) b) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `hornerTable c` at the label `.back` when the stack `b` of `stk5` is empty: it leaves
the stacks as they are and goes to the label `.unit`. -/
theorem hornerTable_next_back_nil (i o v a : List Bool) :
    (hornerTable c).next .back (stk5 i o v a []) = (some .unit, stk5 i o v a []) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `hornerTable c` at the label `.clean` when the stack `a` of `stk5` has `x` on top: it
pops it from `a`, and stays at that label. -/
theorem hornerTable_next_clean_cons (x : Bool) (i o v a b : List Bool) :
    (hornerTable c).next .clean (stk5 i o v (x :: a) b) = (some .clean, stk5 i o v a b) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- A step of `hornerTable c` at the label `.clean` when the stack `a` of `stk5` is empty: it leaves
the stacks as they are and halts. -/
theorem hornerTable_next_clean_nil (i o v b : List Bool) :
    (hornerTable c).next .clean (stk5 i o v [] b) = (none, stk5 i o v [] b) :=
  Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)

/-- The value is moved to its stack. -/
theorem hornerTable_runs_stash (v : ℕ) (i o V a b : List Bool) :
    (hornerTable c).Runs (v + 1) (some .stash)
      (stk5 (List.replicate v true ++ false :: i) o V a b) (some .load)
      (stk5 i o (List.replicate v true ++ V) a b) := by
  induction v generalizing V with
  | zero => exact Table.Runs.single (hornerTable_next_stash_false c i o V a b)
  | succ v ih =>
    have h := ih (true :: V)
    rw [replicate_true_append_cons] at h
    exact Table.Runs.head (hornerTable_next_stash_true c _ o V a b) h

/-- The block is moved to its stack and copied to the output. -/
theorem hornerTable_runs_load (n : ℕ) (o V a b : List Bool) :
    (hornerTable c).Runs (n + 1) (some .load) (stk5 (List.replicate n true) o V a b) (some .unit)
      (stk5 [] (false :: (List.replicate n true ++ o)) V (List.replicate n true ++ a) b) := by
  induction n generalizing o a with
  | zero => exact Table.Runs.single (hornerTable_next_load_nil c o V a b)
  | succ n ih =>
    have h := ih (true :: o) (true :: a)
    rw [replicate_true_append_cons, replicate_true_append_cons] at h
    exact Table.Runs.head (hornerTable_next_load_cons c true _ o V a b) h

/-- The block is moved to its second stack, a letter being written for each of its letters. -/
theorem hornerTable_runs_fwd (n : ℕ) (i o V b : List Bool) :
    (hornerTable c).Runs (n + 1) (some .fwd) (stk5 i o V (List.replicate n true) b) (some .back)
      (stk5 i (List.replicate n true ++ o) V [] (List.replicate n true ++ b)) := by
  induction n generalizing o b with
  | zero => exact Table.Runs.single (hornerTable_next_fwd_nil c i o V b)
  | succ n ih =>
    have h := ih (true :: o) (true :: b)
    rw [replicate_true_append_cons, replicate_true_append_cons] at h
    exact Table.Runs.head (hornerTable_next_fwd_cons c true i o V _ b) h

/-- The block is moved back. -/
theorem hornerTable_runs_back (n : ℕ) (i o V a : List Bool) :
    (hornerTable c).Runs (n + 1) (some .back) (stk5 i o V a (List.replicate n true)) (some .unit)
      (stk5 i o V (List.replicate n true ++ a) []) := by
  induction n generalizing a with
  | zero => exact Table.Runs.single (hornerTable_next_back_nil c i o V a)
  | succ n ih =>
    have h := ih (true :: a)
    rw [replicate_true_append_cons] at h
    exact Table.Runs.head (hornerTable_next_back_cons c true i o V a _) h

/-- One letter of the value: the block is written once on the output. -/
theorem hornerTable_runs_round (n : ℕ) (x : Bool) (i o V : List Bool) :
    (hornerTable c).Runs (2 * n + 3) (some .unit) (stk5 i o (x :: V) (List.replicate n true) [])
      (some .unit) (stk5 i (List.replicate n true ++ o) V (List.replicate n true) []) := by
  have h₁ : (hornerTable c).Runs 1 (some .unit) (stk5 i o (x :: V) (List.replicate n true) [])
      (some .fwd) (stk5 i o V (List.replicate n true) []) :=
    Table.Runs.single (hornerTable_next_unit_cons c x i o V _ [])
  have h₂ := hornerTable_runs_fwd c n i o V []
  rw [List.append_nil] at h₂
  have h₃ := hornerTable_runs_back c n i (List.replicate n true ++ o) V []
  rw [List.append_nil] at h₃
  have h := (h₁.trans h₂).trans h₃
  have e : 1 + (n + 1) + (n + 1) = 2 * n + 3 := by omega
  rw [e] at h
  exact h

/-- All the letters of the value: the block is written `v` times on the output. -/
theorem hornerTable_runs_mult (v n : ℕ) (i o : List Bool) :
    (hornerTable c).Runs (v * (2 * n + 3)) (some .unit)
      (stk5 i o (List.replicate v true) (List.replicate n true) []) (some .unit)
      (stk5 i (List.replicate (v * n) true ++ o) [] (List.replicate n true) []) := by
  induction v generalizing o with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Table.Runs.refl _ _
  | succ v ih =>
    have h₁ := hornerTable_runs_round c n true i o (List.replicate v true)
    have h₂ := ih (List.replicate n true ++ o)
    have h := h₁.trans h₂
    rw [← List.append_assoc, ← List.replicate_add] at h
    have e₁ : 2 * n + 3 + v * (2 * n + 3) = (v + 1) * (2 * n + 3) := by ring
    have e₂ : v * n + n = (v + 1) * n := by ring
    rw [e₁, e₂] at h
    exact h

/-- The block is removed. -/
theorem hornerTable_runs_clean (n : ℕ) (i o V b : List Bool) :
    (hornerTable c).Runs (n + 1) (some .clean) (stk5 i o V (List.replicate n true) b) none
      (stk5 i o V [] b) := by
  induction n with
  | zero => exact Table.Runs.single (hornerTable_next_clean_nil c i o V b)
  | succ n ih => exact Table.Runs.head (hornerTable_next_clean_cons c true i o V _ b) ih

/-- The run of the machine of a step of Horner's rule. -/
theorem hornerTable_runs (v n : ℕ) :
    (hornerTable c).Runs (2 * (v + 1) * (n + 2)) (some .stash)
      (stk5 (hornerWord v n) [] [] [] []) none
      (stk5 [] (hornerWord (v * n + c) n) [] [] []) := by
  have h₁ := hornerTable_runs_stash c v (List.replicate n true) [] [] [] []
  have h₂ := hornerTable_runs_load c n [] (List.replicate v true ++ []) [] []
  rw [List.append_nil, List.append_nil] at h₂
  rw [List.append_nil] at h₁
  have h₃ := hornerTable_runs_mult c v n [] (false :: List.replicate n true)
  have h₄ : (hornerTable c).Runs 1 (some .unit)
      (stk5 [] (List.replicate (v * n) true ++ false :: List.replicate n true) []
        (List.replicate n true) []) (some .clean)
      (stk5 [] (List.replicate c true ++
        (List.replicate (v * n) true ++ false :: List.replicate n true)) []
        (List.replicate n true) []) :=
    Table.Runs.single (hornerTable_next_unit_nil c [] _ _ [])
  have h₅ := hornerTable_runs_clean c n []
    (List.replicate c true ++ (List.replicate (v * n) true ++ false :: List.replicate n true))
    [] []
  have h := (((h₁.trans h₂).trans h₃).trans h₄).trans h₅
  rw [← List.append_assoc, ← List.replicate_add] at h
  have e₁ : v + 1 + (n + 1) + v * (2 * n + 3) + 1 + (n + 1) = 2 * (v + 1) * (n + 2) := by ring
  have e₂ : c + v * n = v * n + c := by ring
  rw [e₁, e₂] at h
  exact h

end Horner

/-- The stacks of the machine of a step of Horner's rule at its start. -/
theorem stk5_input (w : List Bool) :
    (fun k : Fin 5 => if k = 0 then w else []) = stk5 w [] [] [] [] :=
  funext fun k => by fin_cases k <;> rfl

/-- The stacks of the machine of a step of Horner's rule at its end. -/
theorem stk5_output (w : List Bool) :
    (fun k : Fin 5 => if k = 1 then w else []) = stk5 [] w [] [] [] :=
  funext fun k => by fin_cases k <;> rfl

/-- The machine of a step of Horner's rule with the coefficient `c`. -/
noncomputable def hornerAux (c : ℕ) : TM2ComputableAux Bool Bool :=
  (hornerTable c).aux 0 1 .stash

/-- On the input `1^v 0 1^n` the machine of a step of Horner's rule with the coefficient `c`
writes `1^(v * n + c) 0 1^n` within `2 (v + 1) (n + 2)` steps. -/
theorem hornerAux_outputs (c v n : ℕ) :
    OutputsWithin (hornerAux c) (hornerWord v n) (hornerWord (v * n + c) n)
      (2 * (v + 1) * (n + 2)) := by
  refine Table.aux_outputsInTime (hornerTable c) 0 1 .stash le_rfl ?_
  rw [stk5_input, stk5_output]
  exact hornerTable_runs c v n

/-! ### The chain of the steps of Horner's rule -/

/-- For every list of coefficients, not empty, there is a machine that applies Horner's rule
with these coefficients in turn to the words `1^v 0 1^n`, in time polynomial in `v + n`. -/
theorem exists_hornerChain (cs : List ℕ) (c : ℕ) :
    ∃ (M : TM2ComputableAux Bool Bool) (q : Polynomial ℕ), ∀ v n : ℕ,
      OutputsWithin M (hornerWord v n) (hornerWord (hornerVal n (c :: cs) v) n)
        (q.eval (v + n)) := by
  induction cs generalizing c with
  | nil =>
    refine ⟨hornerAux c, 2 * (X + 1) * (X + 2), fun v n => ?_⟩
    refine FinTM2.nonempty_outputsInTime_mono (hornerAux_outputs c v n) ?_
    simp only [eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
    have h₁ : v + 1 ≤ v + n + 1 := by omega
    have h₂ : n + 2 ≤ v + n + 2 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h₁) h₂
  | cons c' cs ih =>
    obtain ⟨M', q', h'⟩ := ih c'
    refine ⟨(hornerAux c).seq M', 2 * (X + 1) * (X + 2) + 2 * (X ^ 2 + X + C (c + 1)) + 2 +
      q'.comp (X ^ 2 + X + C c), fun v n => ?_⟩
    have h₁ := hornerAux_outputs c v n
    have h₂ := h' (v * n + c) n
    have h := TM2ComputableAux.seq_outputsInTime _ _ h₁ h₂
    refine FinTM2.nonempty_outputsInTime_mono h ?_
    rw [length_hornerWord]
    simp only [eval_mul, eval_add, eval_X, eval_one, eval_ofNat, eval_pow, eval_C, eval_comp]
    have h₃ : v + 1 ≤ v + n + 1 := by omega
    have h₄ : n + 2 ≤ v + n + 2 := by omega
    have h₅ : 2 * (v + 1) * (n + 2) ≤ 2 * (v + n + 1) * (v + n + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 h₃) h₄
    have h₆ : v * n ≤ (v + n) ^ 2 := by nlinarith
    have h₇ : q'.eval (v * n + c + n) ≤ q'.eval ((v + n) ^ 2 + (v + n) + c) :=
      q'.eval_mono_nat (by omega)
    omega

/-! ### The machine -/

/-- For every polynomial `a` with natural coefficients there is a machine that writes
`|x| + a(|x|)` letters `true` on every word `x` of bits, in time polynomial in `|x|`. -/
theorem exists_lengthPolyMachine (a : Polynomial ℕ) :
    ∃ (M : TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ x : List Bool,
      OutputsWithin M x (List.replicate (x.length + a.eval x.length) true)
        (p.eval x.length) := by
  obtain ⟨M, q, hM⟩ := exists_hornerChain
    ((List.range a.natDegree).reverse.map a.coeff) (a.coeff a.natDegree)
  refine ⟨(initAux.seq M).seq finishAux,
    X + 1 + 2 * (X + 1) + 2 + q + 2 * (a + X + 1) + 2 + (a + X + 2), fun x => ?_⟩
  have e : a.coeff a.natDegree :: (List.range a.natDegree).reverse.map a.coeff =
      (List.range (a.natDegree + 1)).reverse.map a.coeff := by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
  have h₁ := initAux_outputs x
  have h₂ := hM 0 x.length
  rw [e, hornerVal_eq_eval, Nat.zero_add] at h₂
  have h₃ := finishAux_outputs (a.eval x.length) x.length
  have h := TM2ComputableAux.seq_outputsInTime _ _
    (TM2ComputableAux.seq_outputsInTime _ _ h₁ h₂) h₃
  refine FinTM2.nonempty_outputsInTime_mono h ?_
  rw [length_hornerWord, length_hornerWord]
  simp only [eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  omega

end Complexity.CircuitAcceptance
