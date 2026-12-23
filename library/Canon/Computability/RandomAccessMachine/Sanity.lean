import Canon.Computability.RAM
import Canon.Computability.RandomAccessMachine
import Mathlib.Data.Rat.Floor

/-!
Tests for the random access machine: destinations, operands, the four arithmetic operations, the
six comparisons, the three kinds of instructions, the states, and single steps on small
memories, among them a program that follows pointers. Division by a nonzero divisor is the floor
of the rational quotient, and a zero divisor leaves the step without a result. Runs are tested
from their initial states, and the machine is shown to be the one of `Canon.Computability.RAM`,
instruction by instruction and run by run.
-/

namespace Computability.RAMSanity

open _root_.Computability.RAM

/-- The memory `m[0] = 2`, `m[1] = -1`, `m[2] = 7`, every other cell `0`. -/
def mem₀ : ℕ → ℤ := fun i => [2, -1, 7].getD i 0

/-! ### Destinations -/

/-- The two forms are different, also on the same constant. -/
theorem direct_ne_indirect (a b : ℕ) : Dest.direct a ≠ Dest.indirect b := fun h => by cases h

/-- `m[a]` names the cell `a`, whatever the memory holds. -/
theorem addr_direct (m : ℕ → ℤ) (a : ℕ) : Dest.addr m (.direct a) = some a := rfl

/-- `m[m[a]]` names the cell whose index is the value of `m[a]`, as long as that value is not
negative. -/
theorem addr_indirect_of_nonneg (m : ℕ → ℤ) (a : ℕ) (h : 0 ≤ m a) :
    Dest.addr m (.indirect a) = some (m a).toNat := if_pos h

/-- `m[m[a]]` names no cell while `m[a]` holds a negative integer. -/
theorem addr_indirect_of_neg (m : ℕ → ℤ) (a : ℕ) (h : m a < 0) :
    Dest.addr m (.indirect a) = none := if_neg (not_le.2 h)

/-- In the memory `2, -1, 7`: `m[1]` is the cell `1`, `m[m[0]]` the cell `2`, and `m[m[1]]` names
no cell. -/
theorem addr_mem₀ :
    Dest.addr mem₀ (.direct 1) = some 1 ∧ Dest.addr mem₀ (.indirect 0) = some 2 ∧
      Dest.addr mem₀ (.indirect 1) = none :=
  ⟨by decide, by decide, by decide⟩

/-- Every destination names a cell as long as no cell holds a negative integer. -/
theorem addr_isSome_of_nonneg (m : ℕ → ℤ) (hm : ∀ a, 0 ≤ m a) (d : Dest) :
    (Dest.addr m d).isSome = true := by
  cases d with
  | direct a => rfl
  | indirect a => rw [addr_indirect_of_nonneg m a (hm a)]; rfl

/-! ### Operands -/

/-- The operand `c` has the value `c`, for every integer `c`. -/
theorem eval_const (m : ℕ → ℤ) (c : ℤ) : Operand.eval m (.const c) = some c := rfl

/-- A negative constant is an operand. -/
theorem eval_const_neg : Operand.eval mem₀ (.const (-5)) = some (-5) := rfl

/-- The operand `m[a]` has the value held by the cell `a`. -/
theorem eval_cell_direct (m : ℕ → ℤ) (a : ℕ) : Operand.eval m (.cell (.direct a)) = some (m a) :=
  rfl

/-- The operand `m[m[a]]` has the value held by the cell whose index is held by the cell `a`. -/
theorem eval_cell_indirect_of_nonneg (m : ℕ → ℤ) (a : ℕ) (h : 0 ≤ m a) :
    Operand.eval m (.cell (.indirect a)) = some (m (m a).toNat) := by
  simp only [Operand.eval, addr_indirect_of_nonneg m a h, Option.map_some]

/-- The operand `m[m[a]]` has no value while `m[a]` holds a negative integer. -/
theorem eval_cell_indirect_of_neg (m : ℕ → ℤ) (a : ℕ) (h : m a < 0) :
    Operand.eval m (.cell (.indirect a)) = none := by
  simp only [Operand.eval, addr_indirect_of_neg m a h, Option.map_none]

/-- In the memory `2, -1, 7`: `m[1]` has the value `-1`, `m[m[0]]` the value `7`, and `m[m[1]]`
has none. -/
theorem eval_mem₀ :
    Operand.eval mem₀ (.cell (.direct 1)) = some (-1) ∧
      Operand.eval mem₀ (.cell (.indirect 0)) = some 7 ∧
      Operand.eval mem₀ (.cell (.indirect 1)) = none :=
  ⟨by decide, by decide, by decide⟩

/-! ### States -/

/-- A state is the index of the next instruction together with the content of every cell. -/
theorem state_ext (s t : State) (hpc : s.pc = t.pc) (hmem : ∀ i, s.mem i = t.mem i) : s = t := by
  cases s
  cases t
  cases hpc
  cases funext hmem
  rfl

/-! ### Instructions and steps -/

/-- What one reads off a state: the index of the next instruction and the first three cells. -/
def view (s : State) : ℕ × ℤ × ℤ × ℤ := (s.pc, s.mem 0, s.mem 1, s.mem 2)

/-- The instruction executed in a state is the one at the index `pc` of the program; at `HALT`
the machine stops. -/
theorem step_of_getD_eq_halt (P : List Instr) (s : State) (h : P.getD s.pc .halt = .halt) :
    step P s = none := by
  rw [List.getD_eq_getElem?_getD] at h
  unfold step State.instr?
  cases hP : P[s.pc]? with
  | none => rfl
  | some I => rw [hP] at h; cases h; rfl

/-- Control beyond the last instruction: the step has no result. -/
theorem step_of_length_le (P : List Instr) (s : State) (h : P.length ≤ s.pc) : step P s = none :=
  step_of_getD_eq_halt P s (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl)

/-- After a step control is at the next instruction, unless the instruction executed is a branch
and control is at its target. -/
theorem step_pc (P : List Instr) (s s' : State) (h : step P s = some s') :
    s'.pc = s.pc + 1 ∨ ∃ r α β i, P.getD s.pc .halt = .branch r α β i ∧ s'.pc = i := by
  rw [List.getD_eq_getElem?_getD]
  unfold step State.instr? at h
  cases hP : P[s.pc]? with
  | none => simp [hP] at h
  | some I => ?_
  rw [hP, Option.bind_some] at h
  cases I with
  | arith op γ α β =>
    cases hx : α.eval s.mem with
    | none => simp [hx] at h
    | some x =>
      cases hy : β.eval s.mem with
      | none => simp [hx, hy] at h
      | some y =>
        cases hk : γ.addr s.mem with
        | none => simp [hx, hy, hk] at h
        | some k =>
          cases hv : op.apply x y with
          | none => simp [hx, hy, hk, hv] at h
          | some v =>
            simp only [hx, hy, hk, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
              Option.some.injEq] at h
            exact Or.inl (by rw [← h])
  | branch r α β i =>
    cases hx : α.eval s.mem with
    | none => simp [hx] at h
    | some x =>
      cases hy : β.eval s.mem with
      | none => simp [hx, hy] at h
      | some y =>
        simp only [hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        rw [← h]
        dsimp only
        split_ifs with hb
        · exact Or.inr ⟨r, α, β, i, rfl, rfl⟩
        · exact Or.inl rfl
  | halt => simp at h

/-- `m[0] ← m[0] + m[2]` in the memory `2, -1, 7` writes `9` into the cell `0` and passes to the
next instruction. -/
theorem step_add :
    (step [.arith .add (.direct 0) (.cell (.direct 0)) (.cell (.direct 2))] ⟨0, mem₀⟩).map view =
      some (1, 9, -1, 7) := by
  decide

/-- `m[1] ← m[0] - m[2]` writes `2 - 7 = -5` into the cell `1`. -/
theorem step_sub :
    (step [.arith .sub (.direct 1) (.cell (.direct 0)) (.cell (.direct 2))] ⟨0, mem₀⟩).map view =
      some (1, 2, -5, 7) := by
  decide

/-- `m[1] ← m[1] * m[2]` writes `-7` into the cell `1`. -/
theorem step_mul :
    (step [.arith .mul (.direct 1) (.cell (.direct 1)) (.cell (.direct 2))] ⟨0, mem₀⟩).map view =
      some (1, 2, -7, 7) := by
  decide

/-- Division is the floor of the quotient: `m[0] ← m[2] / m[0]` writes `⌊7 / 2⌋ = 3`, and
`m[0] ← m[1] / m[0]` writes `⌊-1 / 2⌋ = -1`. -/
theorem step_div :
    (step [.arith .div (.direct 0) (.cell (.direct 2)) (.cell (.direct 0))] ⟨0, mem₀⟩).map view =
      some (1, 3, -1, 7) ∧
    (step [.arith .div (.direct 0) (.cell (.direct 1)) (.cell (.direct 0))] ⟨0, mem₀⟩).map view =
      some (1, -1, -1, 7) := by
  decide

/-- Division by a negative integer rounds down as well: `⌊7 / -2⌋ = -4`, `⌊-7 / 2⌋ = -4` and
`⌊-7 / -2⌋ = 3`. -/
theorem step_div_neg :
    (step [.arith .div (.direct 0) (.const 7) (.const (-2))] ⟨0, mem₀⟩).map view =
      some (1, -4, -1, 7) ∧
    (step [.arith .div (.direct 0) (.const (-7)) (.const 2)] ⟨0, mem₀⟩).map view =
      some (1, -4, -1, 7) ∧
    (step [.arith .div (.direct 0) (.const (-7)) (.const (-2))] ⟨0, mem₀⟩).map view =
      some (1, 3, -1, 7) := by
  decide

/-- For every nonzero divisor `y`, the instruction `m[0] ← x / y` writes the floor of the rational
number `x / y`. -/
theorem step_div_eq_floor (x y : ℤ) (hy : y ≠ 0) :
    (step [.arith .div (.direct 0) (.const x) (.const y)] ⟨0, mem₀⟩).map (fun s => s.mem 0) =
      some ⌊(x : ℚ) / y⌋ := by
  have pos : ∀ (a : ℤ) {b : ℤ}, 0 < b → a.fdiv b = ⌊(a : ℚ) / b⌋ := fun a b hb => by
    rw [Int.fdiv_eq_ediv_of_nonneg _ hb.le]
    lift b to ℕ using hb.le
    exact_mod_cast (Rat.floor_intCast_div_natCast a b).symm
  have key : x.fdiv y = ⌊(x : ℚ) / y⌋ := by
    rcases lt_or_gt_of_ne hy with h | h
    · rw [← Int.neg_fdiv_neg, pos _ (neg_pos.2 h)]
      push_cast
      rw [neg_div_neg_eq]
    · exact pos x h
  rw [← key]
  simp [step, ArithOp.apply, Operand.eval, Dest.addr, hy]

/-- A zero divisor, whatever the dividend and whether the zero is a constant or is read from a
cell, leaves the step without a result. -/
theorem step_div_zero (x : ℤ) (a : ℕ) (m : ℕ → ℤ) (h : m a = 0) :
    step [.arith .div (.direct 0) (.const x) (.const 0)] ⟨0, m⟩ = none ∧
      step [.arith .div (.direct 0) (.const x) (.cell (.direct a))] ⟨0, m⟩ = none := by
  simp [step, ArithOp.apply, Operand.eval, Dest.addr, h]

/-- An indirect destination: `m[m[0]] ← 4 + 1` writes `5` into the cell `2 = m[0]`. -/
theorem step_indirect_dest :
    (step [.arith .add (.indirect 0) (.const 4) (.const 1)] ⟨0, mem₀⟩).map view =
      some (1, 2, -1, 5) := by
  decide

/-- A negative index: `m[m[1]] ← 4 + 1` has no result in the memory `2, -1, 7`. -/
theorem step_indirect_neg :
    step [.arith .add (.indirect 1) (.const 4) (.const 1)] ⟨0, mem₀⟩ = none := by
  decide

/-- The six comparisons on `m[1] = -1` and `m[0] = 2`: control passes to the instruction `5` when
the comparison holds and to the next instruction otherwise. -/
theorem step_branch :
    ([Cmp.eq, .ne, .lt, .gt, .le, .ge].map fun r =>
      (step [.branch r (.cell (.direct 1)) (.cell (.direct 0)) 5] ⟨0, mem₀⟩).map view) =
      [some (1, 2, -1, 7), some (5, 2, -1, 7), some (5, 2, -1, 7), some (1, 2, -1, 7),
        some (5, 2, -1, 7), some (1, 2, -1, 7)] := by
  decide

/-- The six comparisons on `m[0] = 2` and `m[1] = -1`, the larger operand first: `≠`, `>`, `≥`
hold and `=`, `<`, `≤` do not. -/
theorem step_branch_gt :
    ([Cmp.eq, .ne, .lt, .gt, .le, .ge].map fun r =>
      (step [.branch r (.cell (.direct 0)) (.cell (.direct 1)) 5] ⟨0, mem₀⟩).map fun s => s.pc) =
      [some 1, some 5, some 1, some 5, some 1, some 5] := by
  decide

/-- On equal operands `=`, `≤`, `≥` hold and `≠`, `<`, `>` do not. -/
theorem step_branch_self :
    ([Cmp.eq, .ne, .lt, .gt, .le, .ge].map fun r =>
      (step [.branch r (.const 3) (.const 3) 5] ⟨0, mem₀⟩).map fun s => s.pc) =
      [some 5, some 1, some 1, some 1, some 5, some 5] := by
  decide

/-- The second instruction of a program is executed when `pc = 1`. -/
theorem step_second :
    (step [.halt, .arith .add (.direct 0) (.const 1) (.const 2)] ⟨1, mem₀⟩).map view =
      some (2, 3, -1, 7) := by
  decide

/-- There is a cell for every natural number, and a cell holds any integer: `m[1000] ← m[0] - m[2]`
writes `-5` into the cell `1000` and leaves the cell `999` empty. -/
theorem step_far_cell :
    (step [.arith .sub (.direct 1000) (.cell (.direct 0)) (.cell (.direct 2))] ⟨0, mem₀⟩).map
        (fun s => (s.pc, s.mem 999, s.mem 1000)) =
      some (1, 0, -5) := by
  decide

/-! ### A pointer machine -/

/-- A memory holding a chain of pointers: `m[0] = 2`, `m[2] = 4`, and the value `m[4] = 42` at
its end. -/
def ptrMem : ℕ → ℤ := fun i => [2, 0, 4, 0, 42].getD i 0

/-- A program following two pointers: `m[1] ← m[m[0]] + 0`, `m[1] ← m[m[1]] + 0`, `HALT`. -/
def ptrProgram : List Instr :=
  [.arith .add (.direct 1) (.cell (.indirect 0)) (.const 0),
    .arith .add (.direct 1) (.cell (.indirect 1)) (.const 0), .halt]

/-- A pointer machine: on the chain `m[0] = 2`, `m[2] = 4`, `m[4] = 42` the first instruction
writes the pointer `4` into the cell `1`, the second follows it and writes `42`, and the third
is `HALT`, where the machine stops. -/
theorem step_ptrProgram :
    (step ptrProgram ⟨0, ptrMem⟩).map (fun s => (s.pc, s.mem 1)) = some (1, 4) ∧
      ((step ptrProgram ⟨0, ptrMem⟩).bind (step ptrProgram)).map (fun s => (s.pc, s.mem 1)) =
        some (2, 42) ∧
      ((((step ptrProgram ⟨0, ptrMem⟩).bind (step ptrProgram)).bind (step ptrProgram)).map
        fun s => s.pc) = none := by
  decide

/-! ### Runs -/

/-- A run starts at the instruction `0` with the input in the first cells, in its order. -/
theorem initState_input (xs : List ℤ) (i : ℕ) (h : i < xs.length) :
    (initState xs).pc = 0 ∧ (initState xs).mem i = xs[i] := by
  simp [initState, h]

/-- The cells beyond the input hold zero. -/
theorem initState_beyond (xs : List ℤ) (i : ℕ) (h : xs.length ≤ i) :
    (initState xs).mem i = 0 := by
  simp [initState, h]

/-- On the input `7, 3` the program `m[2] ← m[0] / m[1]`, `HALT` has the state `(1; 7, 3, 2)`
after one instruction, stands there at `HALT`, and has no state after two. -/
theorem exec_halts :
    let P : List Instr :=
      [.arith .div (.direct 2) (.cell (.direct 0)) (.cell (.direct 1)), .halt]
    (exec P 0 (initState [7, 3])).map view = some (0, 7, 3, 0) ∧
      (exec P 1 (initState [7, 3])).map view = some (1, 7, 3, 2) ∧
      P[1]? = some .halt ∧ (exec P 2 (initState [7, 3])).map view = none := by
  refine ⟨?_, ?_, rfl, ?_⟩ <;> decide

/-- On the input `7, 0` the same program stops abnormally: it never leaves the division, which
is not a `HALT`. -/
theorem exec_faults :
    let P : List Instr :=
      [.arith .div (.direct 2) (.cell (.direct 0)) (.cell (.direct 1)), .halt]
    (exec P 0 (initState [7, 0])).map view = some (0, 7, 0, 0) ∧ P[0]? ≠ some .halt ∧
      (exec P 1 (initState [7, 0])).map view = none := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · simp
  · decide

/-- The pointer machine reaches the value at the end of the chain after two instructions. -/
theorem exec_ptrProgram :
    (exec ptrProgram 2 (initState [2, 0, 4, 0, 42])).map (fun s => (s.pc, s.mem 1)) =
      some (2, 42) := by
  decide

/-- A program that branches to its own first instruction has a state after every number of
instructions. -/
theorem exec_loop (m : ℕ → ℤ) : ∀ t,
    exec [.branch .eq (.const 0) (.const 0) 0] t ⟨0, m⟩ = some ⟨0, m⟩ := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-! ### Algorithms and their formats -/

/-- The length of a list is kept, so that `5` and `5, 0` differ, although they start a run on the
same memory when written bare. -/
theorem encode_values :
    encodeNats [5, 0] = [2, 5, 0] ∧ encodeNats [5] ≠ encodeNats [5, 0] :=
  ⟨rfl, by decide⟩

/-- Division with remainder as a program: `m[2] ← m[0] / m[1]`, `m[3] ← m[2] * m[1]`,
`m[3] ← m[0] - m[3]`, then the output `m[2], m[3]` is moved behind its length `2`. -/
def divProgram : List Instr :=
  [.arith .div (.direct 2) (.cell (.direct 0)) (.cell (.direct 1)),
    .arith .mul (.direct 3) (.cell (.direct 2)) (.cell (.direct 1)),
    .arith .sub (.direct 3) (.cell (.direct 0)) (.cell (.direct 3)),
    .arith .add (.direct 1) (.cell (.direct 2)) (.const 0),
    .arith .add (.direct 2) (.cell (.direct 3)) (.const 0),
    .arith .add (.direct 0) (.const 2) (.const 0), .halt]

/-- On `2261, 1275` the program stops after six instructions, at `HALT`. -/
theorem exec_divProgram :
    (exec divProgram 6 (initState [2261, 1275])).map view = some (6, 2, 1, 986) ∧
      (exec divProgram 7 (initState [2261, 1275])).map view = none := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- The memory before `HALT` is the one at which the run stops. -/
theorem mem_eval_of_exec {P : List Instr} : ∀ {t : ℕ} {s s' : State}, exec P t s = some s' →
    step P s' = none → s' ∈ StateTransition.eval (step P) s
  | 0, s, _, h, h' => by cases h; exact StateTransition.mem_eval.2 ⟨.refl, h'⟩
  | t + 1, s, s', h, h' => by
    obtain ⟨u, hu, hs⟩ := Option.bind_eq_some_iff.1 (show (step P s).bind (exec P t) = _ from h)
    obtain ⟨hr, hn⟩ := StateTransition.mem_eval.1 (mem_eval_of_exec hs h')
    exact StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.head hu hr, hn⟩

/-- On integers `a` and `b ≠ 0` the program reaches `HALT` with `2, ⌊a/b⌋, a - ⌊a/b⌋ b` in the
first cells. -/
theorem exists_last_divProgram (a b : ℤ) (hb : b ≠ 0) : ∃ s : State,
    s ∈ StateTransition.eval (step divProgram) (initState [a, b]) ∧
      view s = (6, 2, a.fdiv b, a - a.fdiv b * b) := by
  have h : (exec divProgram 6 (initState [a, b])).map view =
      some (6, 2, a.fdiv b, a - a.fdiv b * b) := by
    simp [exec, step, divProgram, initState, Operand.eval, Dest.addr, ArithOp.apply, view, hb,
      Function.update_apply]
  obtain ⟨s, hs, hv⟩ := Option.map_eq_some_iff.1 h
  refine ⟨s, mem_eval_of_exec hs ?_, hv⟩
  have hpc : s.pc = 6 := congrArg Prod.fst hv
  simp [step, hpc, divProgram]

/-- The example of Stein: division with remainder, for all integers `a` and `b` with `b ≠ 0`. -/
def divAlgorithm : RAM.Algorithm where
  program := divProgram
  valid := {xs | ∃ a b : ℤ, b ≠ 0 ∧ xs = [a, b]}
  task xs s := ∀ a b : ℤ, xs = [a, b] → readOutput s.mem = [a.fdiv b, a - a.fdiv b * b]
  halts := by
    rintro xs ⟨a, b, hb, rfl⟩
    obtain ⟨s, hs, -⟩ := exists_last_divProgram a b hb
    exact Part.dom_iff_mem.2 ⟨s, hs⟩
  ends_at_halt := by
    rintro xs ⟨a, b, hb, rfl⟩
    obtain ⟨s, hs, hv⟩ := exists_last_divProgram a b hb
    rw [Part.get_eq_of_mem hs]
    have hpc : s.pc = 6 := congrArg Prod.fst hv
    simp [hpc, divProgram]
  accomplishes := by
    rintro xs ⟨a, b, hb, rfl⟩ a' b' he
    obtain ⟨s, hs, hv⟩ := exists_last_divProgram a b hb
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [view, Prod.mk.injEq] at hv
    rw [Part.get_eq_of_mem hs]
    simp [readOutput, hv.2.1, hv.2.2.1, hv.2.2.2, List.range_succ]

/-- What is accomplished is accomplished at the halt: the program that halts at once leaves the
cell `0` as it was, and so it is no algorithm for a task that wants a `1` there from the empty
input. -/
theorem nil_notMem_valid_of_halt (A : RAM.Algorithm) (h : A.program = [.halt])
    (ht : ∀ xs s, A.task xs s → s.mem 0 = 1) : [] ∉ A.valid := by
  intro hv
  have h1 := ht _ _ (A.accomplishes [] hv)
  have key : initState [] ∈ StateTransition.eval (step A.program) (initState []) := by
    rw [h]; exact StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, rfl⟩
  rw [Part.get_eq_of_mem key] at h1
  simp [initState] at h1

/-- It gives the quotient and the remainder, in this order and nothing else. -/
theorem divAlgorithm_output (a b : ℤ) (hb : b ≠ 0) :
    readOutput (Part.get _ (divAlgorithm.halts [a, b] ⟨a, b, hb, rfl⟩)).mem =
      [a.fdiv b, a - a.fdiv b * b] := by
  obtain ⟨s, hs, hv⟩ := exists_last_divProgram a b hb
  simp only [view, Prod.mk.injEq] at hv
  have hget : Part.get _ (divAlgorithm.halts [a, b] ⟨a, b, hb, rfl⟩) = s :=
    Part.get_eq_of_mem hs _
  rw [hget]
  simp [readOutput, hv.2.1, hv.2.2.1, hv.2.2.2, List.range_succ]

/-- A run that breaks off is no algorithm's: the empty list is an algorithm on no input. -/
theorem valid_eq_empty_of_nil (A : RAM.Algorithm) (h : A.program = []) : A.valid = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun xs hxs => ?_
  have h' := A.ends_at_halt xs hxs
  simp [h] at h'

/-- A program that divides by zero at once is an algorithm on no input. -/
theorem valid_eq_empty_of_div_zero (A : RAM.Algorithm)
    (h : A.program = [.arith .div (.direct 0) (.const 1) (.const 0), .halt]) :
    A.valid = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun xs hxs => ?_
  obtain ⟨s, hs⟩ := Part.dom_iff_mem.1 (A.halts xs hxs)
  have h' := A.ends_at_halt xs hxs
  rw [Part.get_eq_of_mem hs] at h'
  obtain ⟨hr, -⟩ := StateTransition.mem_eval.1 hs
  rw [h] at hr h'
  have key : s = initState xs := (Relation.reflTransGen_iff_eq (fun c hc => by
    simp [step, initState, ArithOp.apply, Operand.eval, Dest.addr] at hc)).1 hr
  simp [key, initState] at h'

/-- The cell `0` is the length and not a part of what is given. -/
theorem output_cells : readOutput (fun i => [2, 1, 986].getD i 0) = [1, 986] := by
  decide

/-- A program that runs for ever is an algorithm on no input. -/
theorem valid_eq_empty_of_loop (A : RAM.Algorithm)
    (h : A.program = [.branch .eq (.const 0) (.const 0) 0]) : A.valid = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun xs hxs => ?_
  obtain ⟨s, hs⟩ := Part.dom_iff_mem.1 (A.halts xs hxs)
  obtain ⟨hr, hn⟩ := StateTransition.mem_eval.1 hs
  rw [h] at hr hn
  have key : s.pc = 0 := by
    induction hr with
    | refl => rfl
    | @tail b c _ hbc ih =>
      have hb := ih
      simp [step, Operand.eval] at hbc ⊢
      grind
  simp [step, key, Operand.eval] at hn

/-- A program that halts at once keeps the restriction on the numbers in memory exactly when the
numbers of its inputs are bounded by a polynomial in the number of cells: bits and digits are,
arbitrary integers are not. -/
theorem magnitudeBounded_iff_of_halt (A : RAM.Algorithm) (h : A.program = [.halt]) :
    A.MagnitudeBounded ↔ ∃ a b c : ℕ, ∀ xs ∈ A.valid, ∀ x ∈ xs,
      |x| ≤ ((a * xs.length ^ b + c : ℕ) : ℤ) := by
  refine exists_congr fun a => exists_congr fun b => exists_congr fun c =>
    forall₂_congr fun xs _ => ⟨fun H x hx => ?_, fun H t s hs i => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simpa [initState, hi] using H 0 _ rfl i
  · cases t with
    | succ t => simp [h, exec, step, initState] at hs
    | zero =>
      cases hs
      rcases lt_or_ge i xs.length with hi | hi
      · simpa [initState, hi] using H _ (List.getElem_mem hi)
      · show |xs.getD i 0| ≤ _
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none, abs_zero]
        positivity

/-- Division with remainder in single cells breaks the restriction, since its inputs are pairs of
arbitrary integers: in the source large integers are lists of digits for this reason. -/
theorem not_magnitudeBounded_divAlgorithm : ¬ divAlgorithm.MagnitudeBounded := by
  rintro ⟨a, b, c, h⟩
  have h0 := h [((a * (2 + 0) ^ b + c : ℕ) : ℤ) + 1, 1] ⟨_, 1, one_ne_zero, rfl⟩ 0 _ rfl 0
  exact absurd ((le_abs_self _).trans h0) (not_le.2 (Int.lt_succ _))

/-! ### The lists of forms are complete -/

/-- A destination has one of the two forms `m[a]`, `m[m[a]]`. -/
theorem dest_cases (d : Dest) : (∃ a, d = .direct a) ∨ ∃ a, d = .indirect a := by
  cases d with
  | direct a => exact Or.inl ⟨a, rfl⟩
  | indirect a => exact Or.inr ⟨a, rfl⟩

/-- An operand has one of the three forms `c`, `m[a]`, `m[m[a]]`. -/
theorem operand_cases (α : Operand) :
    (∃ c, α = .const c) ∨ (∃ a, α = .cell (.direct a)) ∨ ∃ a, α = .cell (.indirect a) := by
  cases α with
  | const c => exact Or.inl ⟨c, rfl⟩
  | cell d =>
    cases d with
    | direct a => exact Or.inr (Or.inl ⟨a, rfl⟩)
    | indirect a => exact Or.inr (Or.inr ⟨a, rfl⟩)

/-- There are four arithmetic operations: addition, subtraction, multiplication, division. -/
theorem arithOp_cases (op : ArithOp) : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div := by
  cases op <;> simp

/-- There are six comparisons: `=`, `≠`, `<`, `>`, `≤`, `≥`. -/
theorem cmp_cases (r : Cmp) : r = .eq ∨ r = .ne ∨ r = .lt ∨ r = .gt ∨ r = .le ∨ r = .ge := by
  cases r <;> simp

/-- An instruction is arithmetic, a branch, or `HALT`. -/
theorem instr_cases (I : Instr) :
    (∃ op γ α β, I = .arith op γ α β) ∨ (∃ r α β i, I = .branch r α β i) ∨ I = .halt := by
  cases I with
  | arith op γ α β => exact Or.inl ⟨op, γ, α, β, rfl⟩
  | branch r α β i => exact Or.inr (Or.inl ⟨r, α, β, i, rfl⟩)
  | halt => exact Or.inr (Or.inr rfl)

/-! ### Agreement with `Canon.Computability.RAM` -/

/-- The reference that a destination names. -/
def toRef : Dest → ℕ × Bool
  | .direct a => (a, false)
  | .indirect a => (a, true)

/-- An operand as one of `Canon.Computability.RAM`. -/
def toArg : Operand → ℤ ⊕ ℕ × Bool
  | .const c => .inl c
  | .cell d => .inr (toRef d)

/-- An instruction as one of `Canon.Computability.RAM`, with its effect. -/
def toInstruction : Instr → Σ f, _root_.RAM.Instruction f
  | .arith .add γ α β => ⟨_, .add (toRef γ) (toArg α) (toArg β)⟩
  | .arith .sub γ α β => ⟨_, .sub (toRef γ) (toArg α) (toArg β)⟩
  | .arith .mul γ α β => ⟨_, .mul (toRef γ) (toArg α) (toArg β)⟩
  | .arith .div γ α β => ⟨_, .div (toRef γ) (toArg α) (toArg β)⟩
  | .branch .eq α β i => ⟨_, .ifEq (toArg α) (toArg β) i⟩
  | .branch .ne α β i => ⟨_, .ifNe (toArg α) (toArg β) i⟩
  | .branch .lt α β i => ⟨_, .ifLt (toArg α) (toArg β) i⟩
  | .branch .gt α β i => ⟨_, .ifGt (toArg α) (toArg β) i⟩
  | .branch .le α β i => ⟨_, .ifLe (toArg α) (toArg β) i⟩
  | .branch .ge α β i => ⟨_, .ifGe (toArg α) (toArg β) i⟩
  | .halt => ⟨_, .halt⟩

/-- A state as a pair of counter and memory. -/
def toPair (s : State) : ℕ × (ℕ → ℤ) := (s.pc, s.mem)

theorem address_toRef (m : ℕ → ℤ) (d : Dest) : _root_.RAM.address m (toRef d) = d.addr m := by
  cases d <;> simp [toRef, _root_.RAM.address, Dest.addr] <;> rfl

theorem value_toArg (m : ℕ → ℤ) (α : Operand) : _root_.RAM.value m (toArg α) = α.eval m := by
  cases α <;> simp [toArg, _root_.RAM.value, Operand.eval, address_toRef]

/-- The two machines take the same step. -/
theorem step_eq_ram (P : List Instr) (s : State) :
    _root_.RAM.step (P.map toInstruction) (toPair s) = (step P s).map toPair := by
  unfold step State.instr? _root_.RAM.step toPair
  rw [List.getElem?_map]
  cases P[s.pc]? with
  | none => rfl
  | some I =>
    have write_eq : ∀ (k : ℕ) (v : ℤ),
        _root_.RAM.write s.mem k v = Function.update s.mem k v := fun k v => by
      funext b; simp [_root_.RAM.write, Function.update_apply]
    rcases I with ⟨op, γ, α, β⟩ | ⟨r, α, β, i⟩ | _
    · cases op <;> simp only [Option.map_some, Option.bind_some, toInstruction, _root_.RAM.arith,
        value_toArg, address_toRef] <;>
        cases α.eval s.mem <;> cases β.eval s.mem <;> cases γ.addr s.mem <;>
        simp [ArithOp.apply, write_eq] <;> split_ifs <;> simp_all
    · cases r <;> simp only [Option.map_some, Option.bind_some, toInstruction, _root_.RAM.branch,
        value_toArg] <;>
        cases α.eval s.mem <;> cases β.eval s.mem <;> simp
    · rfl

/-- The two machines have the same states along every run. -/
theorem exec_eq_ram (P : List Instr) (m : ℕ → ℤ) (t : ℕ) :
    _root_.RAM.exec (P.map toInstruction) m t = (exec P t ⟨0, m⟩).map toPair := by
  have succ_right : ∀ (t : ℕ) (s : State), exec P (t + 1) s = (exec P t s).bind (step P) := by
    intro t
    induction t with
    | zero => intro s; cases h : step P s <;> simp [exec, h]
    | succ t ih =>
      intro s
      show (step P s).bind (exec P (t + 1)) = ((step P s).bind (exec P t)).bind (step P)
      rw [Option.bind_assoc]
      exact congrArg _ (funext ih)
  induction t with
  | zero => rfl
  | succ t ih =>
    show (_root_.RAM.exec (P.map toInstruction) m t).bind _ = _
    rw [ih, succ_right]
    cases exec P t ⟨0, m⟩ with
    | none => rfl
    | some s => exact step_eq_ram P s

end Computability.RAMSanity
