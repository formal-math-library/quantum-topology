import Canon.Computability.RAM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests for random access machines

Programs are run on small memories and the position in the program and the contents of a few
cells are compared with the expected ones; a summation loop is run on every input `n`, with its
exact running time `4 n + 4` and the largest number that it ever stores; programs that loop,
divide by zero, leave the program or follow a negative indirect reference are shown not to
halt; a loop of squarings reaches `2 ^ 2 ^ k` in `3 k + 1` steps, so that no bound on the
running time bounds the stored numbers; two programs are put one after the other as the
source does it, with running time the sum of their running times; and an instruction changes
at most one cell and has at most one jump target, so that an exchange of two cells, a jump to
a computed position and a random bit are not instructions.
-/

namespace RAM

/-- The memory that holds `x` in the cell 0 and `y` in the cell 1, and zero elsewhere. -/
def mem2 (x y : ℤ) : ℕ → ℤ := fun a => if a = 0 then x else if a = 1 then y else 0

/-- What a test observes of a state: the position in the program and the cells 0 to 4. -/
def view (s : Option (ℕ × (ℕ → ℤ))) : Option (ℕ × List ℤ) :=
  s.map fun s => (s.1, (List.range 5).map s.2)

/-! ### Arithmetic instructions, with constants, cells and indirect references -/

theorem step_add_const : view (step [⟨_, Instruction.add (2, false) (Sum.inl 5) (Sum.inl 3)⟩]
    (0, mem2 0 0)) = some (1, [0, 0, 8, 0, 0]) := by decide

theorem step_sub_named : view (step [⟨_, Instruction.sub (γ := (2, false)) (α := Sum.inl 5)
    (β := Sum.inl 3)⟩] (0, mem2 0 0)) = some (1, [0, 0, 2, 0, 0]) := by decide

theorem step_sub_cells : view (step [⟨_, Instruction.sub (2, false) (Sum.inr (0, false))
    (Sum.inr (1, false))⟩] (0, mem2 10 4)) = some (1, [10, 4, 6, 0, 0]) := by decide

theorem step_mul_cells : view (step [⟨_, Instruction.mul (0, false) (Sum.inr (0, false))
    (Sum.inr (1, false))⟩] (0, mem2 (-3) 4)) = some (1, [-12, 4, 0, 0, 0]) := by decide

/-- Division rounds towards minus infinity: the quotient of `-7` by `2` is `-4`. -/
theorem step_div_floor_neg : view (step [⟨_, Instruction.div (γ := (2, false))
    (α := Sum.inl (-7)) (β := Sum.inl 2)⟩] (0, mem2 0 0)) = some (1, [0, 0, -4, 0, 0]) := by
  decide

theorem step_div_floor_negDivisor : view (step [⟨_, Instruction.div (2, false) (Sum.inl 7)
    (Sum.inl (-2))⟩] (0, mem2 0 0)) = some (1, [0, 0, -4, 0, 0]) := by decide

theorem step_div_exact : view (step [⟨_, Instruction.div (2, false) (Sum.inr (0, false))
    (Sum.inr (1, false))⟩] (0, mem2 12 4)) = some (1, [12, 4, 3, 0, 0]) := by decide

/-- A division by zero has no next state. -/
theorem step_div_zero : view (step [⟨_, Instruction.div (2, false) (Sum.inl 7)
    (Sum.inr (1, false))⟩] (0, mem2 5 0)) = none := by decide

/-- An indirect operand: the cell 0 holds 3, so `m[m[0]]` is the cell 3. -/
theorem step_indirect_read : view (step [⟨_, Instruction.add (1, false) (Sum.inr (0, true))
    (Sum.inl 1)⟩] (0, write (mem2 3 0) 3 40)) = some (1, [3, 41, 0, 40, 0]) := by decide

/-- An indirect target: the cell 0 holds 3, so the result goes to the cell 3. -/
theorem step_indirect_write : view (step [⟨_, Instruction.add (0, true) (Sum.inr (1, false))
    (Sum.inl 1)⟩] (0, mem2 3 6)) = some (1, [3, 6, 0, 7, 0]) := by decide

/-- A direct reference to the cell 0 reads its content, not the cell that it points to. -/
theorem step_direct_read : view (step [⟨_, Instruction.add (1, false) (Sum.inr (0, false))
    (Sum.inl 1)⟩] (0, write (mem2 3 0) 3 40)) = some (1, [3, 4, 0, 40, 0]) := by decide

/-- The cell 0 may be named indirectly: the cell 1 holds 0, so the operand is the content of the
cell 0. -/
theorem step_indirect_zero :
    (step [⟨_, Instruction.add (2, false) (Sum.inr (1, true)) (Sum.inl 1)⟩]
    (0, fun a => if a = 0 then 5 else 0)).map (fun s => s.2 2) = some 6 := by decide

/-- An indirect reference through a negative number has no next state. -/
theorem step_indirect_negative : view (step [⟨_, Instruction.add (1, false) (Sum.inr (0, true))
    (Sum.inl 1)⟩] (0, mem2 (-1) 0)) = none := by decide

theorem step_indirect_target_negative : view (step [⟨_, Instruction.add (0, true) (Sum.inl 1)
    (Sum.inl 1)⟩] (0, mem2 (-2) 0)) = none := by decide

/-- Writing to one cell leaves the others as they were. -/
theorem write_same (m : ℕ → ℤ) (a : ℕ) (v : ℤ) : write m a v a = v := by simp [write]

theorem write_other (m : ℕ → ℤ) (a b : ℕ) (v : ℤ) (h : b ≠ a) : write m a v b = m b := by
  simp [write, h]

theorem write_zero_cell : (write (mem2 7 9) 1 5 0, write (mem2 7 9) 1 5 1) = (7, 5) := by decide

/-! ### Branching instructions: the six comparisons -/

theorem step_ifEq :
    (view (step [⟨_, Instruction.ifEq (Sum.inl 2) (Sum.inl 2) 7⟩] (0, mem2 0 0)),
      view (step [⟨_, Instruction.ifEq (Sum.inl 2) (Sum.inl 3) 7⟩] (0, mem2 0 0))) =
    (some (7, [0, 0, 0, 0, 0]), some (1, [0, 0, 0, 0, 0])) := by decide

theorem step_ifNe :
    (view (step [⟨_, Instruction.ifNe (Sum.inl 2) (Sum.inl 2) 7⟩] (0, mem2 0 0)),
      view (step [⟨_, Instruction.ifNe (Sum.inl 2) (Sum.inl 3) 7⟩] (0, mem2 0 0))) =
    (some (1, [0, 0, 0, 0, 0]), some (7, [0, 0, 0, 0, 0])) := by decide

theorem step_ifLt :
    (view (step [⟨_, Instruction.ifLt (α := Sum.inl 2) (β := Sum.inl 3) (i := 7)⟩]
        (0, mem2 0 0)),
      view (step [⟨_, Instruction.ifLt (Sum.inl 3) (Sum.inl 3) 7⟩] (0, mem2 0 0)),
      view (step [⟨_, Instruction.ifLt (Sum.inl 4) (Sum.inl 3) 7⟩] (0, mem2 0 0))) =
    (some (7, [0, 0, 0, 0, 0]), some (1, [0, 0, 0, 0, 0]), some (1, [0, 0, 0, 0, 0])) := by
  decide

theorem step_ifGt :
    (view (step [⟨_, Instruction.ifGt (α := Sum.inl 2) (β := Sum.inl 3) (i := 7)⟩]
        (0, mem2 0 0)),
      view (step [⟨_, Instruction.ifGt (Sum.inl 3) (Sum.inl 3) 7⟩] (0, mem2 0 0)),
      view (step [⟨_, Instruction.ifGt (Sum.inl 4) (Sum.inl 3) 7⟩] (0, mem2 0 0))) =
    (some (1, [0, 0, 0, 0, 0]), some (1, [0, 0, 0, 0, 0]), some (7, [0, 0, 0, 0, 0])) := by
  decide

theorem step_ifLe :
    (view (step [⟨_, Instruction.ifLe (α := Sum.inl 2) (β := Sum.inl 3) (i := 7)⟩]
        (0, mem2 0 0)),
      view (step [⟨_, Instruction.ifLe (Sum.inl 3) (Sum.inl 3) 7⟩] (0, mem2 0 0)),
      view (step [⟨_, Instruction.ifLe (Sum.inl 4) (Sum.inl 3) 7⟩] (0, mem2 0 0))) =
    (some (7, [0, 0, 0, 0, 0]), some (7, [0, 0, 0, 0, 0]), some (1, [0, 0, 0, 0, 0])) := by
  decide

theorem step_ifGe :
    (view (step [⟨_, Instruction.ifGe (α := Sum.inl 2) (β := Sum.inl 3) (i := 7)⟩]
        (0, mem2 0 0)),
      view (step [⟨_, Instruction.ifGe (Sum.inl 3) (Sum.inl 3) 7⟩] (0, mem2 0 0)),
      view (step [⟨_, Instruction.ifGe (Sum.inl 4) (Sum.inl 3) 7⟩] (0, mem2 0 0))) =
    (some (1, [0, 0, 0, 0, 0]), some (7, [0, 0, 0, 0, 0]), some (7, [0, 0, 0, 0, 0])) := by
  decide

/-- A comparison reads cells and leaves the memory unchanged. -/
theorem step_ifLt_cells : view (step [⟨_, Instruction.ifLt (Sum.inr (0, false))
    (Sum.inr (1, false)) 4⟩] (0, mem2 (-5) 2)) = some (4, [-5, 2, 0, 0, 0]) := by decide

/-- The halt instruction and a position outside the program have no next state. -/
theorem step_halt : view (step [⟨_, Instruction.halt⟩] (0, mem2 1 2)) = none := by decide

theorem step_outside : view (step [⟨_, Instruction.add (0, false) (Sum.inl 1) (Sum.inl 1)⟩]
    (1, mem2 1 2)) = none := by decide

/-- The second instruction of a program is the one with number 1. -/
theorem step_second : view (step [⟨_, Instruction.halt⟩,
    ⟨_, Instruction.add (0, false) (Sum.inl 1) (Sum.inl 1)⟩] (1, mem2 0 0)) =
    some (2, [2, 0, 0, 0, 0]) := by decide

/-! ### Running time and uniqueness -/

/-- Whether an instruction of a program is the halt instruction. -/
def isHalt (I : Σ f, Instruction f) : Bool :=
  match I with
  | ⟨_, Instruction.halt⟩ => true
  | _ => false

/-- Before any instruction is executed, the machine stands at the instruction number 0 with
the memory that it was given. -/
theorem exec_zero (P : List (Σ f, Instruction f)) (m : ℕ → ℤ) : exec P m 0 = some (0, m) := rfl

theorem exec_succ (P : List (Σ f, Instruction f)) (m : ℕ → ℤ) (k : ℕ) :
    exec P m (k + 1) = (exec P m k).bind (step P) := rfl

/-- Once there is no next state, there is none later. -/
theorem exec_none_of_le {P : List (Σ f, Instruction f)} {m : ℕ → ℤ} {j k : ℕ} (hjk : j ≤ k)
    (h : exec P m j = none) : exec P m k = none := by
  induction k with
  | zero => rw [Nat.le_zero.mp hjk] at h; exact h
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hjk with hlt | heq
    · rw [exec_succ, ih (Nat.lt_succ_iff.mp hlt)]; rfl
    · rw [← heq]; exact h

/-- At a halt instruction there is no next state. -/
theorem step_of_halt {P : List (Σ f, Instruction f)} {pc : ℕ}
    (h : P[pc]? = some ⟨_, Instruction.halt⟩) (m : ℕ → ℤ) : step P (pc, m) = none := by
  simp [step, h]

/-- The running time is the number of states that the machine passes through: a program that
halts after `t` instructions has a state after `k` instructions exactly for `k < t`. -/
theorem HaltsIn.exec_isSome_iff {P : List (Σ f, Instruction f)} {m m' : ℕ → ℤ} {t : ℕ}
    (h : HaltsIn P m t m') (k : ℕ) : (exec P m k).isSome = true ↔ k < t := by
  obtain ⟨k₀, pc, rfl, hk, hpc⟩ := h
  constructor
  · intro hs
    by_contra hlt
    have h1 : exec P m (k₀ + 1) = none := by rw [exec_succ, hk]; exact step_of_halt hpc m'
    rw [exec_none_of_le (Nat.not_lt.mp hlt) h1] at hs
    exact absurd hs (by simp)
  · intro hlt
    by_contra hs
    have hn : exec P m k = none := by simpa using hs
    rw [exec_none_of_le (Nat.lt_succ_iff.mp hlt) hn] at hk
    exact Option.some_ne_none _ hk.symm

/-- The running time and the final memory are determined by the program and the input. -/
theorem HaltsIn.unique {P : List (Σ f, Instruction f)} {m m₁ m₂ : ℕ → ℤ} {t t' : ℕ}
    (h : HaltsIn P m t m₁) (h' : HaltsIn P m t' m₂) : t = t' ∧ m₁ = m₂ := by
  have e : t = t' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd ((h.exec_isSome_iff t).mp ((h'.exec_isSome_iff t).mpr hlt)) (Nat.lt_irrefl t)
    · exact absurd ((h'.exec_isSome_iff t').mp ((h.exec_isSome_iff t').mpr hgt))
        (Nat.lt_irrefl t')
  subst e
  obtain ⟨k, pc, rfl, hk, -⟩ := h
  obtain ⟨k', pc', e', hk', -⟩ := h'
  have e : k' = k := by omega
  subst e
  rw [hk] at hk'
  exact ⟨rfl, (Prod.mk.inj (Option.some.inj hk')).2⟩

/-- The output is the memory of the last state: the one after `t - 1` instructions. -/
theorem HaltsIn.exec_pred {P : List (Σ f, Instruction f)} {m m' : ℕ → ℤ} {t : ℕ}
    (h : HaltsIn P m t m') : (exec P m (t - 1)).map Prod.snd = some m' := by
  obtain ⟨k, pc, rfl, hk, -⟩ := h
  rw [Nat.add_sub_cancel, hk]
  rfl

/-- A halting run costs at least one unit of time: the halt instruction itself. -/
theorem HaltsIn.pos {P : List (Σ f, Instruction f)} {m m' : ℕ → ℤ} {t : ℕ}
    (h : HaltsIn P m t m') : 0 < t := by
  obtain ⟨k, pc, ht, -⟩ := h
  omega

/-- The program that consists of a halt instruction alone stops at once: its running time is 1
and it leaves the memory as it found it. -/
theorem haltsIn_halt_iff (m m' : ℕ → ℤ) (t : ℕ) :
    HaltsIn [⟨_, Instruction.halt⟩] m t m' ↔ t = 1 ∧ m' = m := by
  have h1 : HaltsIn [⟨_, Instruction.halt⟩] m 1 m := ⟨0, 0, rfl, rfl, rfl⟩
  constructor
  · intro h
    exact h.unique h1
  · rintro ⟨rfl, rfl⟩
    exact h1

/-! ### Programs that do not halt -/

/-- A jump to itself runs for ever. -/
theorem not_haltsIn_loop (m m' : ℕ → ℤ) (t : ℕ) :
    ¬ HaltsIn [⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 0⟩] m t m' := by
  rintro ⟨k, pc, -, hk, hpc⟩
  have h : ∀ j, exec [⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 0⟩] m j = some (0, m) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [exec_succ, ih]; rfl
  rw [h k] at hk
  have : pc = 0 := (Prod.mk.inj (Option.some.inj hk)).1.symm
  subst this
  have := congrArg (Option.map isHalt) hpc
  simp [isHalt] at this

/-- A division by zero is no halt. -/
theorem not_haltsIn_div_zero (m m' : ℕ → ℤ) (t : ℕ) :
    ¬ HaltsIn [⟨_, Instruction.div (0, false) (Sum.inl 1) (Sum.inl 0)⟩, ⟨_, Instruction.halt⟩]
      m t m' := by
  rintro ⟨k, pc, -, hk, hpc⟩
  cases k with
  | zero =>
    have : pc = 0 := (Prod.mk.inj (Option.some.inj hk)).1.symm
    subst this
    have := congrArg (Option.map isHalt) hpc
    simp [isHalt] at this
  | succ k =>
    have h1 : exec [⟨_, Instruction.div (0, false) (Sum.inl 1) (Sum.inl 0)⟩,
        ⟨_, Instruction.halt⟩] m 1 = none := rfl
    rw [exec_none_of_le (Nat.succ_le_succ (Nat.zero_le k)) h1] at hk
    exact Option.some_ne_none _ hk.symm

/-- A program that runs past its last instruction does not halt. -/
theorem not_haltsIn_no_halt (m m' : ℕ → ℤ) (t : ℕ) :
    ¬ HaltsIn [⟨_, Instruction.add (0, false) (Sum.inl 1) (Sum.inl 1)⟩] m t m' := by
  rintro ⟨k, pc, -, hk, hpc⟩
  have h2 : exec [⟨_, Instruction.add (0, false) (Sum.inl 1) (Sum.inl 1)⟩] m 2 = none := rfl
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · have h0 : exec [⟨_, Instruction.add (0, false) (Sum.inl 1) (Sum.inl 1)⟩] m 0 =
        some (0, m) := rfl
    have h1 : exec [⟨_, Instruction.add (0, false) (Sum.inl 1) (Sum.inl 1)⟩] m 1 =
        some (1, write m 0 (1 + 1)) := rfl
    have hk' : pc = 0 ∨ pc = 1 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · rw [Nat.lt_one_iff.mp h, h0] at hk
        exact Or.inl (Prod.mk.inj (Option.some.inj hk)).1.symm
      · rw [h, h1] at hk
        exact Or.inr (Prod.mk.inj (Option.some.inj hk)).1.symm
    have := congrArg (Option.map isHalt) hpc
    rcases hk' with rfl | rfl <;> simp [isHalt] at this
  · rw [exec_none_of_le hge h2] at hk
    exact Option.some_ne_none _ hk.symm

/-- A jump to a position outside the program does not halt. -/
theorem not_haltsIn_jump_outside (m m' : ℕ → ℤ) (t : ℕ) :
    ¬ HaltsIn [⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 5⟩, ⟨_, Instruction.halt⟩]
      m t m' := by
  rintro ⟨k, pc, -, hk, hpc⟩
  have h2 : exec [⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 5⟩, ⟨_, Instruction.halt⟩] m 2 =
      none := rfl
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · have h0 : exec [⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 5⟩, ⟨_, Instruction.halt⟩] m 0 =
        some (0, m) := rfl
    have h1 : exec [⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 5⟩, ⟨_, Instruction.halt⟩] m 1 =
        some (5, m) := rfl
    have hk' : pc = 0 ∨ pc = 5 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · rw [Nat.lt_one_iff.mp h, h0] at hk
        exact Or.inl (Prod.mk.inj (Option.some.inj hk)).1.symm
      · rw [h, h1] at hk
        exact Or.inr (Prod.mk.inj (Option.some.inj hk)).1.symm
    have := congrArg (Option.map isHalt) hpc
    rcases hk' with rfl | rfl <;> simp [isHalt] at this
  · rw [exec_none_of_le hge h2] at hk
    exact Option.some_ne_none _ hk.symm

/-! ### The states on the way -/

/-- The program that stores 100 in the cell 0 and halts takes two units of time. -/
theorem haltsIn_store_hundred : HaltsIn
    [⟨_, Instruction.add (0, false) (Sum.inl 100) (Sum.inl 0)⟩, ⟨_, Instruction.halt⟩]
    (fun _ => 0) 2 (write (fun _ => 0) 0 100) :=
  ⟨1, 1, rfl, rfl, rfl⟩

/-- The states of a run show what the output does not: the program that stores 100 in the
cell 0, clears the cell again and halts leaves the memory as it found it, after three units of
time, but after one instruction the cell 0 holds 100. -/
theorem haltsIn_transient : HaltsIn
    [⟨_, Instruction.add (0, false) (Sum.inl 100) (Sum.inl 0)⟩,
      ⟨_, Instruction.add (0, false) (Sum.inl 0) (Sum.inl 0)⟩, ⟨_, Instruction.halt⟩]
    (fun _ => 0) 3 (fun _ => 0) := by
  have h : exec [⟨_, Instruction.add (0, false) (Sum.inl 100) (Sum.inl 0)⟩,
      ⟨_, Instruction.add (0, false) (Sum.inl 0) (Sum.inl 0)⟩, ⟨_, Instruction.halt⟩]
      (fun _ => 0) 2 = some (2, write (write (fun _ => (0 : ℤ)) 0 (100 + 0)) 0 (0 + 0)) := rfl
  have e : write (write (fun _ => (0 : ℤ)) 0 (100 + 0)) 0 (0 + 0) = fun _ => 0 := by
    funext a
    simp [write]
  rw [e] at h
  exact ⟨2, 2, rfl, h, rfl⟩

theorem exec_transient :
    view (exec [⟨_, Instruction.add (0, false) (Sum.inl 100) (Sum.inl 0)⟩,
      ⟨_, Instruction.add (0, false) (Sum.inl 0) (Sum.inl 0)⟩, ⟨_, Instruction.halt⟩]
      (fun _ => 0) 1) = some (1, [100, 0, 0, 0, 0]) := by
  decide

/-- So a bound on the numbers of all states of that run is at least 100. -/
theorem hundred_le_of_exec_transient (B : ℕ)
    (h : ∀ (k : ℕ) (s : ℕ × (ℕ → ℤ)),
      exec [⟨_, Instruction.add (0, false) (Sum.inl 100) (Sum.inl 0)⟩,
        ⟨_, Instruction.add (0, false) (Sum.inl 0) (Sum.inl 0)⟩, ⟨_, Instruction.halt⟩]
        (fun _ => 0) k = some s → ∀ a : ℕ, (s.2 a).natAbs ≤ B) : 100 ≤ B := by
  have := h 1 (1, write (fun _ => 0) 0 (100 + 0)) rfl 0
  simpa [write] using this

/-! ### Indirect addressing in a loop: the sum of an array -/

/-- A program that adds up the cells from number `m[0]` up to, and not including, number
`m[1]`, into the cell 2, moving the pointer in the cell 0. -/
def arraySumProgram : List (Σ f, Instruction f) :=
  [⟨_, Instruction.ifGe (Sum.inr (0, false)) (Sum.inr (1, false)) 4⟩,
   ⟨_, Instruction.add (2, false) (Sum.inr (2, false)) (Sum.inr (0, true))⟩,
   ⟨_, Instruction.add (0, false) (Sum.inr (0, false)) (Sum.inl 1)⟩,
   ⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 0⟩,
   ⟨_, Instruction.halt⟩]

/-- On the array `10, 20, 30` in the cells 5, 6, 7 the program reaches its halt instruction
after thirteen steps, with the sum 60 in the cell 2. -/
theorem exec_arraySumProgram :
    (view (exec arraySumProgram (write (write (write (mem2 5 8) 5 10) 6 20) 7 30) 4),
      view (exec arraySumProgram (write (write (write (mem2 5 8) 5 10) 6 20) 7 30) 13),
      view (exec arraySumProgram (write (write (write (mem2 5 8) 5 10) 6 20) 7 30) 14)) =
    (some (0, [6, 8, 10, 0, 0]), some (4, [8, 8, 60, 0, 0]), none) := by
  decide

/-! ### A loop: the sum of the first `n` positive integers -/

/-- A program that reads `n` from the cell 0 and leaves `1 + 2 + ⋯ + n` in the cell 1, with a
counter in the cell 2. -/
def sumProgram : List (Σ f, Instruction f) :=
  [⟨_, Instruction.add (1, false) (Sum.inl 0) (Sum.inl 0)⟩,
   ⟨_, Instruction.add (2, false) (Sum.inl 0) (Sum.inl 0)⟩,
   ⟨_, Instruction.ifGe (Sum.inr (2, false)) (Sum.inr (0, false)) 6⟩,
   ⟨_, Instruction.add (2, false) (Sum.inr (2, false)) (Sum.inl 1)⟩,
   ⟨_, Instruction.add (1, false) (Sum.inr (1, false)) (Sum.inr (2, false))⟩,
   ⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 2⟩,
   ⟨_, Instruction.halt⟩]

/-- The first sixteen steps on the input 3: the sum 6 is reached, and the machine stands at the
halt instruction. -/
theorem exec_sumProgram_three :
    (view (exec sumProgram (mem2 3 0) 2), view (exec sumProgram (mem2 3 0) 6),
      view (exec sumProgram (mem2 3 0) 15), view (exec sumProgram (mem2 3 0) 16)) =
    (some (2, [3, 0, 0, 0, 0]), some (2, [3, 1, 1, 0, 0]), some (6, [3, 6, 3, 0, 0]), none) := by
  decide

/-- The memory of the summation loop after `i` rounds. -/
def sumState (n i : ℕ) : ℕ → ℤ := fun a =>
  if a = 0 then (n : ℤ) else if a = 1 then ((i * (i + 1) / 2 : ℕ) : ℤ)
  else if a = 2 then (i : ℤ) else 0

theorem sumState_succ (n i : ℕ) :
    write (write (sumState n i) 2 ((i : ℤ) + 1)) 1 (((i * (i + 1) / 2 : ℕ) : ℤ) + ((i : ℤ) + 1)) =
      sumState n (i + 1) := by
  have key : (((i + 1) * (i + 1 + 1) / 2 : ℕ) : ℤ) =
      ((i * (i + 1) / 2 : ℕ) : ℤ) + ((i : ℤ) + 1) := by
    have h2 : (i + 1) * (i + 1 + 1) / 2 = i * (i + 1) / 2 + (i + 1) := by
      have : (i + 1) * (i + 1 + 1) = i * (i + 1) + (i + 1) * 2 := by ring
      rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
    rw [h2]; push_cast; ring
  funext a
  unfold write sumState
  by_cases h0 : a = 0
  · subst h0; simp
  · by_cases h1 : a = 1
    · subst h1; simp [key]
    · by_cases h2 : a = 2
      · subst h2; simp
      · simp [h0, h1, h2]

theorem sumState_zero (n : ℕ) : write (write (mem2 n 0) 1 (0 + 0)) 2 (0 + 0) = sumState n 0 := by
  funext a
  unfold write sumState mem2
  by_cases h0 : a = 0
  · subst h0; simp
  · by_cases h1 : a = 1
    · subst h1; simp
    · by_cases h2 : a = 2
      · subst h2; simp
      · simp [h0, h1, h2]

theorem step_sumProgram_test (n i : ℕ) (hi : i < n) :
    step sumProgram (2, sumState n i) = some (3, sumState n i) := by
  have hlt' : ¬ ((n : ℤ) ≤ (i : ℤ)) := by
    intro h; exact absurd (Int.ofNat_le.mp h) (Nat.not_le.mpr hi)
  simp [step, sumProgram, branch, value, address, sumState, hlt']

theorem step_sumProgram_exit (n : ℕ) :
    step sumProgram (2, sumState n n) = some (6, sumState n n) := by
  simp [step, sumProgram, branch, value, address, sumState]

theorem step_sumProgram_count (n i : ℕ) :
    step sumProgram (3, sumState n i) = some (4, write (sumState n i) 2 ((i : ℤ) + 1)) := by
  simp [step, sumProgram, arith, value, address, sumState]

theorem step_sumProgram_add (n i : ℕ) :
    step sumProgram (4, write (sumState n i) 2 ((i : ℤ) + 1)) = some (5, sumState n (i + 1)) := by
  rw [← sumState_succ]
  simp [step, sumProgram, arith, value, address, sumState, write]

theorem step_sumProgram_back (m : ℕ → ℤ) : step sumProgram (5, m) = some (2, m) := by
  simp [step, sumProgram, branch, value]

/-- The loop invariant of the summation program: after `2 + 4 i` steps, for `i ≤ n`, the
machine is at the test of the loop, the cell 1 holds `i (i + 1) / 2` and the cell 2 holds `i`. -/
theorem exec_sumProgram_loop (n i : ℕ) (hi : i ≤ n) :
    exec sumProgram (mem2 n 0) (2 + 4 * i) = some (2, sumState n i) := by
  induction i with
  | zero => rw [← sumState_zero]; rfl
  | succ i ih =>
    have e : 2 + 4 * (i + 1) = (2 + 4 * i) + 1 + 1 + 1 + 1 := by ring
    rw [e, exec_succ, exec_succ, exec_succ, exec_succ, ih (Nat.le_of_succ_le hi)]
    simp only [Option.bind_some, step_sumProgram_test n i hi, step_sumProgram_count,
      step_sumProgram_add, step_sumProgram_back]

theorem natAbs_sumState_le (n i : ℕ) (hi : i ≤ n) (a : ℕ) :
    (sumState n i a).natAbs ≤ n * (n + 1) / 2 := by
  have hmono : i * (i + 1) / 2 ≤ n * (n + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hi (Nat.succ_le_succ hi))
  have hn : n ≤ n * (n + 1) / 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      exact Nat.mul_le_mul_left n (by omega)
  unfold sumState
  by_cases h0 : a = 0
  · subst h0; simpa using hn
  · by_cases h1 : a = 1
    · subst h1
      rw [if_neg (by decide), if_pos rfl, Int.natAbs_natCast]
      exact hmono
    · by_cases h2 : a = 2
      · subst h2; simpa using le_trans hi hn
      · simp [h0, h1, h2]

theorem natAbs_write_le {m : ℕ → ℤ} {B : ℕ} (hm : ∀ a, (m a).natAbs ≤ B) (c : ℕ) {v : ℤ}
    (hv : v.natAbs ≤ B) (a : ℕ) : (write m c v a).natAbs ≤ B := by
  unfold write
  split
  · exact hv
  · exact hm a

theorem natAbs_mem2_le (n : ℕ) (a : ℕ) : (mem2 n 0 a).natAbs ≤ n * (n + 1) / 2 := by
  have := natAbs_sumState_le n 0 (Nat.zero_le n) 0
  unfold mem2
  by_cases h0 : a = 0
  · subst h0; simpa [sumState] using this
  · by_cases h1 : a = 1
    · subst h1; simp
    · simp [h0, h1]

/-- The summation program halts on every input `n` after exactly `4 n + 4` instructions, with
`n (n + 1) / 2` in the cell 1. -/
theorem sumProgram_haltsIn (n : ℕ) : ∃ m' : ℕ → ℤ,
    HaltsIn sumProgram (mem2 n 0) (4 * n + 4) m' ∧ m' 1 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  refine ⟨sumState n n, ⟨4 * n + 3, 6, by ring, ?_, rfl⟩, by simp [sumState]⟩
  rw [show 4 * n + 3 = 2 + 4 * n + 1 by ring, exec_succ, exec_sumProgram_loop n n (Nat.le_refl n)]
  exact step_sumProgram_exit n

/-- At no moment of its run on the input `n` does the summation program hold a number larger
than its result `n (n + 1) / 2` in a cell. -/
theorem natAbs_le_of_exec_sumProgram (n k : ℕ) (s : ℕ × (ℕ → ℤ))
    (hs : exec sumProgram (mem2 n 0) k = some s) (a : ℕ) :
    (s.2 a).natAbs ≤ n * (n + 1) / 2 := by
  have hend : exec sumProgram (mem2 n 0) (2 + 4 * n + 1) = some (6, sumState n n) := by
    rw [exec_succ, exec_sumProgram_loop n n (Nat.le_refl n)]
    exact step_sumProgram_exit n
  have hlast : exec sumProgram (mem2 n 0) (2 + 4 * n + 1 + 1) = none := by
    rw [exec_succ, hend]
    rfl
  have hk : k ≤ 2 + 4 * n + 1 := by
    by_contra hlt
    rw [exec_none_of_le (Nat.succ_le_of_lt (Nat.not_le.mp hlt)) hlast] at hs
    exact Option.some_ne_none _ hs.symm
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · rw [Nat.lt_one_iff.mp h] at hs
      rw [← Option.some.inj hs]; exact natAbs_mem2_le n a
    · rw [h] at hs
      have : s = (1, write (mem2 n 0) 1 (0 + 0)) := (Option.some.inj hs).symm
      subst this
      exact natAbs_write_le (natAbs_mem2_le n) 1 (by simp) a
  · obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 4 ∧ k = 2 + 4 * i + r :=
      ⟨(k - 2) / 4, (k - 2) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    have hin : i ≤ n := by omega
    have h0 := exec_sumProgram_loop n i hin
    rcases Nat.lt_or_eq_of_le hin with hlt | rfl
    · have h1 : exec sumProgram (mem2 n 0) (2 + 4 * i + 1) = some (3, sumState n i) := by
        rw [exec_succ, h0]; exact step_sumProgram_test n i hlt
      have h2 : exec sumProgram (mem2 n 0) (2 + 4 * i + 2) =
          some (4, write (sumState n i) 2 ((i : ℤ) + 1)) := by
        rw [show 2 + 4 * i + 2 = 2 + 4 * i + 1 + 1 by ring, exec_succ, h1]
        exact step_sumProgram_count n i
      have h3 : exec sumProgram (mem2 n 0) (2 + 4 * i + 3) = some (5, sumState n (i + 1)) := by
        rw [show 2 + 4 * i + 3 = 2 + 4 * i + 2 + 1 by ring, exec_succ, h2]
        exact step_sumProgram_add n i
      have hb := natAbs_sumState_le n i hin
      have hb' := natAbs_sumState_le n (i + 1) hlt
      have hc : ((i : ℤ) + 1).natAbs ≤ n * (n + 1) / 2 := by
        have := hb' 2
        simpa [sumState] using this
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr' with rfl | rfl | rfl | rfl
      · rw [Nat.add_zero, h0] at hs; rw [← Option.some.inj hs]; exact hb a
      · rw [h1] at hs; rw [← Option.some.inj hs]; exact hb a
      · rw [h2] at hs; rw [← Option.some.inj hs]; exact natAbs_write_le hb 2 hc a
      · rw [h3] at hs; rw [← Option.some.inj hs]; exact hb' a
    · have hb := natAbs_sumState_le i i (Nat.le_refl i)
      have hr' : r = 0 ∨ r = 1 := by omega
      rcases hr' with rfl | rfl
      · rw [Nat.add_zero, h0] at hs; rw [← Option.some.inj hs]; exact hb a
      · rw [hend] at hs; rw [← Option.some.inj hs]; exact hb a

/-- The bound `n (n + 1) / 2` is attained: the last state holds it in the cell 1. -/
theorem exec_sumProgram_last (n : ℕ) :
    (exec sumProgram (mem2 n 0) (4 * n + 3)).map (fun s => s.2 1) =
      some ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  rw [show 4 * n + 3 = 2 + 4 * n + 1 by ring, exec_succ, exec_sumProgram_loop n n (Nat.le_refl n),
    Option.bind_some, step_sumProgram_exit n]
  simp [sumState]

/-! ### One unit of time for an operation on numbers of any size: repeated squaring -/

/-- A program that squares the content of the cell 1 as many times as the cell 0 says (once if
it says less). -/
def squareProgram : List (Σ f, Instruction f) :=
  [⟨_, Instruction.mul (1, false) (Sum.inr (1, false)) (Sum.inr (1, false))⟩,
   ⟨_, Instruction.sub (0, false) (Sum.inr (0, false)) (Sum.inl 1)⟩,
   ⟨_, Instruction.ifGt (Sum.inr (0, false)) (Sum.inl 0) 0⟩,
   ⟨_, Instruction.halt⟩]

/-- Four squarings of 2 take twelve steps and leave `2 ^ 16`. -/
theorem exec_squareProgram_four :
    view (exec squareProgram (mem2 4 2) 12) = some (3, [0, 65536, 0, 0, 0]) := by
  decide

theorem write_mem2_one (c x v : ℤ) : write (mem2 c x) 1 v = mem2 c v := by
  funext a
  unfold write mem2
  by_cases h0 : a = 0
  · subst h0; simp
  · by_cases h1 : a = 1
    · subst h1; simp
    · simp [h0, h1]

theorem write_mem2_zero (c x v : ℤ) : write (mem2 c x) 0 v = mem2 v x := by
  funext a
  unfold write mem2
  by_cases h0 : a = 0
  · subst h0; simp
  · simp [h0]

theorem step_squareProgram_mul (c x : ℤ) :
    step squareProgram (0, mem2 c x) = some (1, mem2 c (x * x)) := by
  rw [← write_mem2_one c x (x * x)]
  simp [step, squareProgram, arith, value, address, mem2]

theorem step_squareProgram_sub (c x : ℤ) :
    step squareProgram (1, mem2 c x) = some (2, mem2 (c - 1) x) := by
  rw [← write_mem2_zero c x (c - 1)]
  simp [step, squareProgram, arith, value, address, mem2]

theorem step_squareProgram_test (c x : ℤ) :
    step squareProgram (2, mem2 c x) = some (if 0 < c then 0 else 3, mem2 c x) := by
  simp [step, squareProgram, branch, value, address, mem2]

/-- The loop invariant of the squaring program: after `3 i` steps, for `i ≤ k`, the machine is
back at the first instruction, the cell 0 holds `k + 1 - i` and the cell 1 holds `2 ^ 2 ^ i`. -/
theorem exec_squareProgram_loop (k i : ℕ) (hi : i ≤ k) :
    exec squareProgram (mem2 (k + 1) 2) (3 * i) = some (0, mem2 ((k : ℤ) + 1 - i) (2 ^ 2 ^ i)) := by
  induction i with
  | zero => simp [exec_zero]
  | succ i ih =>
    have e : 3 * (i + 1) = 3 * i + 1 + 1 + 1 := by ring
    have hlt : (0 : ℤ) < (k : ℤ) + 1 - i - 1 := by
      have : (i : ℤ) < k := by exact_mod_cast hi
      linarith
    rw [e, exec_succ, exec_succ, exec_succ, ih (Nat.le_of_succ_le hi)]
    simp only [Option.bind_some, step_squareProgram_mul, step_squareProgram_sub,
      step_squareProgram_test, if_pos hlt]
    congr 3
    · push_cast; ring
    · rw [← pow_add, ← two_mul, ← pow_succ']

/-- On the input `k + 1` the squaring program halts after `3 k + 4` instructions and leaves
`2 ^ 2 ^ (k + 1)`: each multiplication costs one unit of time, whatever the size of the
numbers. -/
theorem squareProgram_haltsIn (k : ℕ) :
    HaltsIn squareProgram (mem2 (k + 1) 2) (3 * k + 4) (mem2 0 (2 ^ 2 ^ (k + 1))) := by
  refine ⟨3 * k + 3, 3, by ring, ?_, rfl⟩
  rw [show 3 * k + 3 = 3 * k + 1 + 1 + 1 by ring, exec_succ, exec_succ, exec_succ,
    exec_squareProgram_loop k k (Nat.le_refl k)]
  simp only [Option.bind_some, step_squareProgram_mul, step_squareProgram_sub,
    step_squareProgram_test]
  have h1 : (k : ℤ) + 1 - k - 1 = 0 := by ring
  rw [h1, if_neg (lt_irrefl 0), ← pow_add, ← two_mul, ← pow_succ']

/-- No power of the size of the input plus the running time bounds the numbers that the
squaring program stores: a bound on the stored numbers is a condition of its own, which a bound
on the running time does not give. -/
theorem not_exists_natAbs_le_of_haltsIn_squareProgram :
    ¬ ∃ C : ℕ, ∀ (k t : ℕ) (m' : ℕ → ℤ), HaltsIn squareProgram (mem2 (k + 1) 2) t m' →
      (m' 1).natAbs ≤ (k + 1 + t) ^ C := by
  rintro ⟨C, hC⟩
  have h := hC (2 * C + 2) _ _ (squareProgram_haltsIn (2 * C + 2))
  have hval : (mem2 0 (2 ^ 2 ^ (2 * C + 2 + 1)) 1).natAbs = 2 ^ 2 ^ (2 * C + 2 + 1) := by
    simp [mem2, Int.natAbs_pow]
  rw [hval] at h
  have hC2 : C < 2 ^ C := Nat.lt_two_pow_self
  have hk : 2 * C + 2 < 2 ^ (2 * C + 2) := Nat.lt_two_pow_self
  have hbase : 2 * C + 2 + 1 + (3 * (2 * C + 2) + 4) ≤ 2 ^ (2 * C + 2 + 3) := by
    rw [pow_add]; omega
  have hexp : (2 * C + 2 + 3) * C < 2 ^ (2 * C + 2 + 1) := by
    have e : 2 ^ (2 * C + 2 + 1) = 8 * (2 ^ C * 2 ^ C) := by
      rw [show 2 * C + 2 + 1 = C + C + 3 by ring, pow_add, pow_add]; ring
    rw [e]
    nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt hC2) (Nat.succ_le_of_lt hC2)]
  have hlt : (2 * C + 2 + 1 + (3 * (2 * C + 2) + 4)) ^ C < 2 ^ 2 ^ (2 * C + 2 + 1) :=
    calc (2 * C + 2 + 1 + (3 * (2 * C + 2) + 4)) ^ C
        ≤ (2 ^ (2 * C + 2 + 3)) ^ C := Nat.pow_le_pow_left hbase C
      _ = 2 ^ ((2 * C + 2 + 3) * C) := (pow_mul 2 _ C).symm
      _ < 2 ^ 2 ^ (2 * C + 2 + 1) := Nat.pow_lt_pow_right (by norm_num) hexp
  exact absurd h (Nat.not_le.mpr hlt)

/-! ### One program after another -/

/-- The instruction `I` made ready to be followed by a second program that begins at the
position `d`: a `halt` becomes a jump to the position `d`, here the test `0 = 0` that always
holds; every other instruction is unchanged. -/
def haltToJump (d : ℕ) : (Σ f, Instruction f) → Σ f, Instruction f
  | ⟨_, Instruction.halt⟩ => ⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) d⟩
  | I => I

/-- The instruction `I` moved `d` positions down the program: the target of a branching
instruction is increased by `d`; every other instruction is unchanged. -/
def shiftTarget (d : ℕ) : (Σ f, Instruction f) → Σ f, Instruction f
  | ⟨_, Instruction.ifEq α β i⟩ => ⟨_, Instruction.ifEq α β (i + d)⟩
  | ⟨_, Instruction.ifNe α β i⟩ => ⟨_, Instruction.ifNe α β (i + d)⟩
  | ⟨_, Instruction.ifLt α β i⟩ => ⟨_, Instruction.ifLt α β (i + d)⟩
  | ⟨_, Instruction.ifGt α β i⟩ => ⟨_, Instruction.ifGt α β (i + d)⟩
  | ⟨_, Instruction.ifLe α β i⟩ => ⟨_, Instruction.ifLe α β (i + d)⟩
  | ⟨_, Instruction.ifGe α β i⟩ => ⟨_, Instruction.ifGe α β (i + d)⟩
  | I => I

/-- The program that runs `A` and then `B`, as the source builds it: the two programs are
written one after the other, every `halt` of `A` becomes a jump to the first instruction of
`B`, and every target of a branching instruction of `B` is increased by the length of `A`. -/
def serial (A B : List (Σ f, Instruction f)) : List (Σ f, Instruction f) :=
  A.map (haltToJump A.length) ++ B.map (shiftTarget A.length)

/-- An instruction that has a next state is not changed by `haltToJump`. -/
theorem haltToJump_apply {d : ℕ} {I : Σ f, Instruction f} {s s' : ℕ × (ℕ → ℤ)}
    (h : I.1 s = some s') : (haltToJump d I).1 s = some s' := by
  obtain ⟨f, ins⟩ := I
  cases ins <;> first | exact h | exact absurd h (by simp)

/-- The jump that replaces a `halt` leads to the position `d` and leaves the memory as it
is. -/
theorem haltToJump_halt (d : ℕ) (s : ℕ × (ℕ → ℤ)) :
    (haltToJump d ⟨_, Instruction.halt⟩).1 s = some (d, s.2) := by
  simp [haltToJump, branch, value]

/-- An arithmetic instruction does the same `d` positions further down the program. -/
theorem arith_add_right {f : ℤ → ℤ → ℤ} {defined : ℤ → ℤ → Bool} {γ : ℕ × Bool}
    {α β : ℤ ⊕ ℕ × Bool} {s s' : ℕ × (ℕ → ℤ)} (h : arith f defined γ α β s = some s') (d : ℕ) :
    arith f defined γ α β (s.1 + d, s.2) = some (s'.1 + d, s'.2) := by
  unfold arith at h ⊢
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, a, ha, h⟩ := h
  simp only [hx, hy, ha, Option.bind_some]
  split_ifs at h ⊢ with hd
  cases h
  exact congrArg some (Prod.ext (Nat.add_right_comm _ _ _) rfl)

/-- A branching instruction whose target is increased by `d` does the same `d` positions
further down the program. -/
theorem branch_add_right {p : ℤ → ℤ → Bool} {α β : ℤ ⊕ ℕ × Bool} {i : ℕ}
    {s s' : ℕ × (ℕ → ℤ)} (h : branch p α β i s = some s') (d : ℕ) :
    branch p α β (i + d) (s.1 + d, s.2) = some (s'.1 + d, s'.2) := by
  unfold branch at h ⊢
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  simp only [hx, hy, Option.bind_some]
  cases h
  split_ifs
  · rfl
  · exact congrArg some (Prod.ext (Nat.add_right_comm _ _ _) rfl)

/-- A shifted instruction does at the position `pc + d` what the instruction does at the
position `pc`, `d` positions further down. -/
theorem shiftTarget_apply {d : ℕ} {I : Σ f, Instruction f} {s s' : ℕ × (ℕ → ℤ)}
    (h : I.1 s = some s') : (shiftTarget d I).1 (s.1 + d, s.2) = some (s'.1 + d, s'.2) := by
  obtain ⟨f, ins⟩ := I
  cases ins <;>
    first
    | exact arith_add_right h d
    | exact branch_add_right h d
    | exact absurd h (by simp)

/-- While the first program runs, the two programs in a row do what it does. -/
theorem exec_serial_left (A B : List (Σ f, Instruction f)) (m : ℕ → ℤ) {k : ℕ}
    {s : ℕ × (ℕ → ℤ)} (h : exec A m k = some s) : exec (serial A B) m k = some s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    obtain ⟨s₀, hs₀, hstep⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨I, hI, hIs⟩ := Option.bind_eq_some_iff.1 hstep
    have hlt : s₀.1 < A.length := (List.getElem?_eq_some_iff.1 hI).1
    have hI' : (serial A B)[s₀.1]? = some (haltToJump A.length I) := by
      rw [serial, List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hI]
      rfl
    change (exec (serial A B) m k).bind (step (serial A B)) = some s
    rw [ih hs₀]
    change ((serial A B)[s₀.1]?.bind fun I => I.1 s₀) = some s
    rw [hI']
    exact haltToJump_apply hIs

/-- Once the first program has halted, the two programs in a row do what the second program
does, `A.length` positions further down and one instruction later. -/
theorem exec_serial_right {A B : List (Σ f, Instruction f)} {m m₁ : ℕ → ℤ} {t : ℕ}
    (hA : HaltsIn A m t m₁) {j : ℕ} {s : ℕ × (ℕ → ℤ)} (h : exec B m₁ j = some s) :
    exec (serial A B) m (t + j) = some (s.1 + A.length, s.2) := by
  induction j generalizing s with
  | zero =>
    obtain ⟨k, pc, rfl, hk, hpc⟩ := hA
    cases h
    have hlt : pc < A.length := (List.getElem?_eq_some_iff.1 hpc).1
    have hI' : (serial A B)[pc]? = some (haltToJump A.length ⟨_, Instruction.halt⟩) := by
      rw [serial, List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hpc]
      rfl
    change (exec (serial A B) m k).bind (step (serial A B)) = some (0 + A.length, m₁)
    rw [exec_serial_left A B m hk]
    change ((serial A B)[pc]?.bind fun I => I.1 (pc, m₁)) = some (0 + A.length, m₁)
    rw [hI', Nat.zero_add]
    exact haltToJump_halt _ _
  | succ j ih =>
    obtain ⟨s₀, hs₀, hstep⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨I, hI, hIs⟩ := Option.bind_eq_some_iff.1 hstep
    have hI' : (serial A B)[s₀.1 + A.length]? = some (shiftTarget A.length I) := by
      rw [serial, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel,
        List.getElem?_map, hI]
      rfl
    change (exec (serial A B) m (t + j)).bind (step (serial A B)) = some (s.1 + A.length, s.2)
    rw [ih hs₀]
    change ((serial A B)[s₀.1 + A.length]?.bind fun I => I.1 (s₀.1 + A.length, s₀.2)) = _
    rw [hI']
    exact shiftTarget_apply hIs

/-- **The source's construction of one program after another.** If `A` halts on `m` after
`t₁` instructions with the memory `m₁`, and `B` halts on `m₁` after `t₂` instructions with the
memory `m₂`, then the two programs in a row halt on `m` after exactly `t₁ + t₂` instructions
with the memory `m₂`: the jump that replaces the `halt` of `A` is charged in its place. -/
theorem HaltsIn.serial {A B : List (Σ f, Instruction f)} {m m₁ m₂ : ℕ → ℤ} {t₁ t₂ : ℕ}
    (hA : HaltsIn A m t₁ m₁) (hB : HaltsIn B m₁ t₂ m₂) :
    HaltsIn (serial A B) m (t₁ + t₂) m₂ := by
  obtain ⟨k, pc, rfl, hk, hpc⟩ := hB
  refine ⟨t₁ + k, pc + A.length, rfl, exec_serial_right hA hk, ?_⟩
  rw [RAM.serial, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel,
    List.getElem?_map, hpc]
  rfl

/-- Two programs that only halt, in a row: a jump and a halt, with running time `2`. -/
theorem haltsIn_serial_halt_halt (m : ℕ → ℤ) :
    serial [⟨_, Instruction.halt⟩] [⟨_, Instruction.halt⟩] =
        [⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 1⟩, ⟨_, Instruction.halt⟩] ∧
      HaltsIn (serial [⟨_, Instruction.halt⟩] [⟨_, Instruction.halt⟩]) m 2 m :=
  ⟨rfl, HaltsIn.serial ⟨0, 0, rfl, rfl, rfl⟩ ⟨0, 0, rfl, rfl, rfl⟩⟩

/-! ### What no instruction does -/

/-- An instruction that has a next state either stores one value in one cell and goes on to the
following instruction, or leaves the memory as it is. -/
theorem Instruction.exists_write_or_eq {f : ℕ × (ℕ → ℤ) → Option (ℕ × (ℕ → ℤ))}
    (I : Instruction f) {s s' : ℕ × (ℕ → ℤ)} (h : f s = some s') :
    (s'.1 = s.1 + 1 ∧ ∃ a v, s'.2 = write s.2 a v) ∨ s'.2 = s.2 := by
  have harith : ∀ (g : ℤ → ℤ → ℤ) (d : ℤ → ℤ → Bool) (γ : ℕ × Bool) (α β : ℤ ⊕ ℕ × Bool),
      arith g d γ α β s = some s' → s'.1 = s.1 + 1 ∧ ∃ a v, s'.2 = write s.2 a v := by
    intro g d γ α β h
    simp only [arith, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, a, -, h⟩ := h
    split at h
    · rw [← Option.some.inj h]; exact ⟨rfl, a, g x y, rfl⟩
    · exact absurd h (by simp)
  have hbranch : ∀ (p : ℤ → ℤ → Bool) (α β : ℤ ⊕ ℕ × Bool) (i : ℕ),
      branch p α β i s = some s' → s'.2 = s.2 := by
    intro p α β i h
    simp only [branch, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, h⟩ := h
    rw [← Option.some.inj h]
  cases I with
  | add γ α β => exact Or.inl (harith _ _ _ _ _ h)
  | sub γ α β => exact Or.inl (harith _ _ _ _ _ h)
  | mul γ α β => exact Or.inl (harith _ _ _ _ _ h)
  | div γ α β => exact Or.inl (harith _ _ _ _ _ h)
  | ifEq α β i => exact Or.inr (hbranch _ _ _ _ h)
  | ifNe α β i => exact Or.inr (hbranch _ _ _ _ h)
  | ifLt α β i => exact Or.inr (hbranch _ _ _ _ h)
  | ifGt α β i => exact Or.inr (hbranch _ _ _ _ h)
  | ifLe α β i => exact Or.inr (hbranch _ _ _ _ h)
  | ifGe α β i => exact Or.inr (hbranch _ _ _ _ h)
  | halt => exact absurd h (by simp)

/-- The instruction executed after a given one is the following one or one fixed target, whatever
the memory holds. -/
theorem Instruction.exists_target {f : ℕ × (ℕ → ℤ) → Option (ℕ × (ℕ → ℤ))} (I : Instruction f) :
    ∃ i, ∀ s s', f s = some s' → s'.1 = s.1 + 1 ∨ s'.1 = i := by
  have harith : ∀ (g : ℤ → ℤ → ℤ) (d : ℤ → ℤ → Bool) (γ : ℕ × Bool) (α β : ℤ ⊕ ℕ × Bool),
      ∃ i, ∀ s s', arith g d γ α β s = some s' → s'.1 = s.1 + 1 ∨ s'.1 = i := by
    intro g d γ α β
    refine ⟨0, fun s s' h => Or.inl ?_⟩
    simp only [arith, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, a, -, h⟩ := h
    split at h
    · rw [← Option.some.inj h]
    · exact absurd h (by simp)
  have hbranch : ∀ (p : ℤ → ℤ → Bool) (α β : ℤ ⊕ ℕ × Bool) (i : ℕ),
      ∃ j, ∀ s s', branch p α β i s = some s' → s'.1 = s.1 + 1 ∨ s'.1 = j := by
    intro p α β i
    refine ⟨i, fun s s' h => ?_⟩
    simp only [branch, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, h⟩ := h
    rw [← Option.some.inj h]
    by_cases hp : p x y = true
    · exact Or.inr (by simp [hp])
    · exact Or.inl (by simp [hp])
  cases I with
  | add γ α β => exact harith _ _ _ _ _
  | sub γ α β => exact harith _ _ _ _ _
  | mul γ α β => exact harith _ _ _ _ _
  | div γ α β => exact harith _ _ _ _ _
  | ifEq α β i => exact hbranch _ _ _ _
  | ifNe α β i => exact hbranch _ _ _ _
  | ifLt α β i => exact hbranch _ _ _ _
  | ifGt α β i => exact hbranch _ _ _ _
  | ifLe α β i => exact hbranch _ _ _ _
  | ifGe α β i => exact hbranch _ _ _ _
  | halt => exact ⟨0, fun s s' h => absurd h (by simp)⟩

/-- Exchanging the contents of the cells 0 and 1 in one step is not an instruction. -/
theorem not_instruction_swap : ¬ Nonempty (Instruction fun s : ℕ × (ℕ → ℤ) =>
    some (s.1 + 1, fun a => if a = 0 then s.2 1 else if a = 1 then s.2 0 else s.2 a)) := by
  rintro ⟨I⟩
  rcases I.exists_write_or_eq (s := (0, mem2 1 2)) rfl with ⟨-, a, v, h⟩ | h
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [write, mem2] at h0 h1
    by_cases ha : a = 0
    · subst ha; simp at h1
    · simp [Ne.symm ha] at h0
  · have h0 := congrFun h 0
    simp [mem2] at h0

/-- A jump to the instruction whose number is the content of the cell 0 is not an
instruction. -/
theorem not_instruction_computed_jump : ¬ Nonempty (Instruction fun s : ℕ × (ℕ → ℤ) =>
    some ((s.2 0).toNat, s.2)) := by
  rintro ⟨I⟩
  obtain ⟨i, hi⟩ := I.exists_target
  have h5 := hi (0, mem2 5 0) _ rfl
  have h6 := hi (0, mem2 6 0) _ rfl
  simp [mem2] at h5 h6
  omega

/-- A random-bit instruction `m[a] ← RAND`, after which the cell `a` may hold `0` and may hold
`1`, is not an instruction: an instruction leads to at most one next state. -/
theorem not_instruction_random_bit (a : ℕ) :
    ¬∃ f : ℕ × (ℕ → ℤ) → Option (ℕ × (ℕ → ℤ)), Nonempty (Instruction f) ∧
      ∀ s s', f s = some s' ↔ ∃ b : ℤ, (b = 0 ∨ b = 1) ∧ s' = (s.1 + 1, write s.2 a b) := by
  rintro ⟨f, -, hf⟩
  have h0 := (hf (0, fun _ => 0) _).2 ⟨0, Or.inl rfl, rfl⟩
  have h1 := (hf (0, fun _ => 0) _).2 ⟨1, Or.inr rfl, rfl⟩
  have h := congrFun (congrArg Prod.snd (Option.some.inj (h0.symm.trans h1))) a
  simp [write] at h

end RAM
