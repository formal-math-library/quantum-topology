import Canon.Computability.RunningTime
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Tests for the running time of a program for a random access machine

The running time is compared with `RAM.HaltsIn` and with the number of moments at which the
machine has a state; it is computed for the program that only halts, for straight rows of
additions, of squarings and of divisions of any length, and for a loop that counts its input
down; programs that loop for ever, divide by zero, run past their last instruction, jump out
of the program or follow a negative indirect reference have no running time.
-/

namespace RAM.RunningTime

/-! ### The run of a program -/

theorem exec_add_one (P : List (Σ f, Instruction f)) (m : ℕ → ℤ) (k : ℕ) :
    exec P m (k + 1) = (exec P m k).bind (step P) := rfl

/-- Once the machine has no state, it has none later. -/
theorem exec_eq_none_of_le {P : List (Σ f, Instruction f)} {m : ℕ → ℤ} {j k : ℕ} (hjk : j ≤ k)
    (h : exec P m j = none) : exec P m k = none := by
  induction k with
  | zero => rwa [Nat.le_zero.mp hjk] at h
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hjk with hlt | heq
    · rw [exec_add_one, ih (Nat.lt_succ_iff.mp hlt)]; rfl
    · rwa [← heq]

/-- After the machine has stood at a halt instruction, it has no state. -/
theorem exec_eq_none_of_halt {P : List (Σ f, Instruction f)} {m m' : ℕ → ℤ} {k pc : ℕ}
    (hk : exec P m k = some (pc, m')) (hpc : P[pc]? = some ⟨_, Instruction.halt⟩) {j : ℕ}
    (hj : k < j) : exec P m j = none := by
  refine exec_eq_none_of_le (Nat.succ_le_of_lt hj) ?_
  rw [exec_add_one, hk]
  simp [step, hpc]

/-- A run that comes back to the first instruction goes on as the run on the memory that it
has then. -/
theorem exec_add_of_exec_eq {P : List (Σ f, Instruction f)} {m m₁ : ℕ → ℤ} {j : ℕ}
    (h : exec P m j = some (0, m₁)) (k : ℕ) : exec P m (j + k) = exec P m₁ k := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc, exec_add_one, ih, exec_add_one]

/-! ### The running time and `RAM.HaltsIn` -/

/-- The running time is `t` exactly when the program halts after exactly `t` instructions, in
the sense of `RAM.HaltsIn`. -/
theorem runningTime_eq_some_iff (P : List (Σ f, Instruction f)) (m : ℕ → ℤ) (t : ℕ) :
    runningTime P m = some t ↔ ∃ m', HaltsIn P m t m' := by
  classical
  unfold runningTime
  constructor
  · intro h
    split at h
    · rename_i hex
      obtain ⟨pc, m', hk, hpc⟩ := Nat.find_spec hex
      exact ⟨m', Nat.find hex, pc, (Option.some.inj h).symm, hk, hpc⟩
    · exact absurd h (by simp)
  · rintro ⟨m', k, pc, rfl, hk, hpc⟩
    have hex : ∃ k pc m', exec P m k = some (pc, m') ∧ P[pc]? = some ⟨_, Instruction.halt⟩ :=
      ⟨k, pc, m', hk, hpc⟩
    rw [dif_pos hex]
    have hle : Nat.find hex ≤ k := Nat.find_min' hex ⟨pc, m', hk, hpc⟩
    obtain ⟨pc₀, m₀, hk₀, hpc₀⟩ := Nat.find_spec hex
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [exec_eq_none_of_halt hk₀ hpc₀ hlt] at hk
      exact absurd hk (by simp)
    · rw [heq]

/-- There is no running time exactly when the program does not halt. -/
theorem runningTime_eq_none_iff (P : List (Σ f, Instruction f)) (m : ℕ → ℤ) :
    runningTime P m = none ↔ ∀ t m', ¬ HaltsIn P m t m' := by
  constructor
  · intro h t m' ht
    rw [(runningTime_eq_some_iff P m t).2 ⟨m', ht⟩] at h
    exact absurd h (by simp)
  · intro h
    by_contra hne
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨m', hm'⟩ := (runningTime_eq_some_iff P m t).1 ht
    exact h t m' hm'

/-! ### The running time counts the executed instructions -/

/-- The machine executes an instruction at the moment `k` exactly when `k` is less than the
running time: the moments at which an instruction is executed are `0, 1, …, t - 1`. -/
theorem exec_isSome_iff_lt {P : List (Σ f, Instruction f)} {m : ℕ → ℤ} {t : ℕ}
    (h : runningTime P m = some t) (k : ℕ) : (exec P m k).isSome = true ↔ k < t := by
  obtain ⟨m', k₀, pc, rfl, hk, hpc⟩ := (runningTime_eq_some_iff P m t).1 h
  constructor
  · intro hs
    by_contra hlt
    rw [exec_eq_none_of_halt hk hpc (Nat.lt_of_succ_le (Nat.not_lt.mp hlt))] at hs
    exact absurd hs (by simp)
  · intro hlt
    by_contra hs
    have hn : exec P m k = none := by simpa using hs
    rw [exec_eq_none_of_le (Nat.lt_succ_iff.mp hlt) hn] at hk
    exact absurd hk (by simp)

/-- The running time is the number of instruction executions of the run: the number of moments
at which the machine has a state, and so executes an instruction, the final halt included. -/
theorem ncard_exec_isSome {P : List (Σ f, Instruction f)} {m : ℕ → ℤ} {t : ℕ}
    (h : runningTime P m = some t) : {k : ℕ | (exec P m k).isSome = true}.ncard = t := by
  have e : {k : ℕ | (exec P m k).isSome = true} = ((Finset.range t : Finset ℕ) : Set ℕ) := by
    ext k
    simp [exec_isSome_iff_lt h k]
  rw [e, Set.ncard_coe_finset, Finset.card_range]

/-- The last instruction that is executed is a halt instruction. -/
theorem exists_exec_halt {P : List (Σ f, Instruction f)} {m : ℕ → ℤ} {t : ℕ}
    (h : runningTime P m = some t) :
    ∃ pc m', exec P m (t - 1) = some (pc, m') ∧ P[pc]? = some ⟨_, Instruction.halt⟩ := by
  obtain ⟨m', k₀, pc, rfl, hk, hpc⟩ := (runningTime_eq_some_iff P m t).1 h
  exact ⟨pc, m', hk, hpc⟩

/-- A running time is at least one: the halt instruction is charged. -/
theorem runningTime_pos {P : List (Σ f, Instruction f)} {m : ℕ → ℤ} {t : ℕ}
    (h : runningTime P m = some t) : 0 < t := by
  obtain ⟨m', k₀, pc, rfl, -, -⟩ := (runningTime_eq_some_iff P m t).1 h
  exact Nat.succ_pos k₀

/-- If the run comes back to the first instruction after `j` instructions, with the memory
`m₁`, these `j` instructions are added to the running time on `m₁`. -/
theorem runningTime_of_exec_eq {P : List (Σ f, Instruction f)} {m m₁ : ℕ → ℤ} {j : ℕ}
    (h : exec P m j = some (0, m₁)) :
    runningTime P m = (runningTime P m₁).map (j + ·) := by
  have key : ∀ t, (∃ m', HaltsIn P m₁ t m') → ∃ m', HaltsIn P m (j + t) m' := by
    rintro t ⟨m', k, pc, rfl, hk, hpc⟩
    exact ⟨m', j + k, pc, rfl, by rw [exec_add_of_exec_eq h, hk], hpc⟩
  have key' : ∀ t, (∃ m', HaltsIn P m t m') → ∃ t₁, t = j + t₁ ∧ ∃ m', HaltsIn P m₁ t₁ m' := by
    rintro t ⟨m', k, pc, rfl, hk, hpc⟩
    have hjk : j ≤ k := by
      by_contra hlt
      rw [exec_eq_none_of_halt hk hpc (Nat.not_le.mp hlt)] at h
      exact absurd h (by simp)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
    rw [exec_add_of_exec_eq h] at hk
    exact ⟨i + 1, rfl, m', i, pc, rfl, hk, hpc⟩
  cases h₁ : runningTime P m₁ with
  | none =>
    rw [Option.map_none, runningTime_eq_none_iff]
    intro t m' ht
    obtain ⟨t₁, -, m'', hm''⟩ := key' t ⟨m', ht⟩
    exact (runningTime_eq_none_iff P m₁).1 h₁ t₁ m'' hm''
  | some t₁ =>
    rw [Option.map_some, runningTime_eq_some_iff]
    exact key t₁ ((runningTime_eq_some_iff P m₁ t₁).1 h₁)

/-- A run that comes back to the first instruction with the memory with which it began has no
running time. -/
theorem runningTime_eq_none_of_exec_eq {P : List (Σ f, Instruction f)} {m : ℕ → ℤ} {j : ℕ}
    (hj : 0 < j) (h : exec P m j = some (0, m)) : runningTime P m = none := by
  have e := runningTime_of_exec_eq h
  cases h₁ : runningTime P m with
  | none => rfl
  | some t =>
    rw [h₁, Option.map_some] at e
    have : t = j + t := Option.some.inj e
    omega

/-! ### Values: the program that only halts, and rows of instructions -/

/-- The program that only halts has running time 1 on every input. -/
theorem runningTime_halt (m : ℕ → ℤ) : runningTime [⟨_, Instruction.halt⟩] m = some 1 :=
  (runningTime_eq_some_iff _ _ _).2 ⟨m, 0, 0, rfl, rfl, rfl⟩

/-- A row of `n` copies of an instruction that always leads to the next instruction, with the
memory changed by `g`, stands after `k ≤ n` instructions at the position `k`, with the memory
changed `k` times. -/
theorem exec_replicate {I : Σ f, Instruction f} {g : (ℕ → ℤ) → ℕ → ℤ}
    (hI : ∀ pc m, I.1 (pc, m) = some (pc + 1, g m)) (n : ℕ) (m : ℕ → ℤ) {k : ℕ} (hk : k ≤ n) :
    exec (List.replicate n I ++ [⟨_, Instruction.halt⟩]) m k = some (k, g^[k] m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < n := hk
    have hget : (List.replicate n I ++ [⟨_, Instruction.halt⟩])[k]? = some I := by
      rw [List.getElem?_append_left (by simpa using hlt)]
      simp [hlt]
    rw [exec_add_one, ih (Nat.le_of_lt hlt)]
    simp only [Option.bind_some, step, hget, hI, Function.iterate_succ_apply']

/-- **Uniform cost.** A row of `n` instructions, each of which leads to the next one, followed
by a halt instruction, has running time `n + 1`: one unit for each instruction, whatever it
does to the memory. -/
theorem runningTime_replicate {I : Σ f, Instruction f} {g : (ℕ → ℤ) → ℕ → ℤ}
    (hI : ∀ pc m, I.1 (pc, m) = some (pc + 1, g m)) (n : ℕ) (m : ℕ → ℤ) :
    runningTime (List.replicate n I ++ [⟨_, Instruction.halt⟩]) m = some (n + 1) := by
  refine (runningTime_eq_some_iff _ _ _).2 ⟨g^[n] m, n, n, rfl, exec_replicate hI n m le_rfl, ?_⟩
  rw [List.getElem?_append_right (by simp)]
  simp

/-- `n` additions of 1 to the cell 0, and the halt: running time `n + 1`. -/
theorem runningTime_replicate_add (n : ℕ) (m : ℕ → ℤ) :
    runningTime (List.replicate n
        ⟨_, Instruction.add (0, false) (Sum.inr (0, false)) (Sum.inl 1)⟩ ++
      [⟨_, Instruction.halt⟩]) m = some (n + 1) :=
  runningTime_replicate (g := fun m => write m 0 (m 0 + 1))
    (fun pc m => by simp [arith, value, address]) n m

/-- `n` halvings of the cell 0, and the halt: running time `n + 1`. A division costs what an
addition costs. -/
theorem runningTime_replicate_div (n : ℕ) (m : ℕ → ℤ) :
    runningTime (List.replicate n
        ⟨_, Instruction.div (0, false) (Sum.inr (0, false)) (Sum.inl 2)⟩ ++
      [⟨_, Instruction.halt⟩]) m = some (n + 1) :=
  runningTime_replicate (g := fun m => write m 0 (Int.fdiv (m 0) 2))
    (fun pc m => by simp [arith, value, address]) n m

/-- `n` squarings of the cell 0, which holds 2 at the beginning, and the halt: running time
`n + 1`, although the last squaring multiplies two numbers equal to `2 ^ 2 ^ (n - 1)`. A
multiplication costs one unit of time whatever the size of the numbers. -/
theorem runningTime_replicate_mul (n : ℕ) :
    runningTime (List.replicate n
        ⟨_, Instruction.mul (0, false) (Sum.inr (0, false)) (Sum.inr (0, false))⟩ ++
      [⟨_, Instruction.halt⟩]) (fun _ => 2) = some (n + 1) ∧
    (exec (List.replicate n
        ⟨_, Instruction.mul (0, false) (Sum.inr (0, false)) (Sum.inr (0, false))⟩ ++
      [⟨_, Instruction.halt⟩]) (fun _ => 2) n).map (fun s => s.2 0) = some (2 ^ 2 ^ n) := by
  have hI : ∀ (pc : ℕ) (m : ℕ → ℤ),
      (⟨_, Instruction.mul (0, false) (Sum.inr (0, false)) (Sum.inr (0, false))⟩ :
        Σ f, Instruction f).1 (pc, m) = some (pc + 1, write m 0 (m 0 * m 0)) :=
    fun pc m => by simp [arith, value, address]
  refine ⟨runningTime_replicate hI n _, ?_⟩
  rw [exec_replicate hI n _ le_rfl]
  have key : ∀ k : ℕ, ((fun m : ℕ → ℤ => write m 0 (m 0 * m 0))^[k] fun _ => 2) 0 = 2 ^ 2 ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [write, if_true]
      rw [ih, ← pow_add, ← two_mul, ← pow_succ']
  simpa using key n

/-! ### A loop -/

/-- A program that counts the content of the cell 0 down to zero: it halts if the cell 0 is at
most zero, and else subtracts one and starts again. -/
def countdown : List (Σ f, Instruction f) :=
  [⟨_, Instruction.ifLe (Sum.inr (0, false)) (Sum.inl 0) 3⟩,
   ⟨_, Instruction.sub (0, false) (Sum.inr (0, false)) (Sum.inl 1)⟩,
   ⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 0⟩,
   ⟨_, Instruction.halt⟩]

/-- On an input that is at most zero the loop is left at once: the test and the halt. -/
theorem runningTime_countdown_of_nonpos (m : ℕ → ℤ) (h : m 0 ≤ 0) :
    runningTime countdown m = some 2 := by
  refine (runningTime_eq_some_iff _ _ _).2 ⟨m, 1, 3, rfl, ?_, rfl⟩
  simp [exec, step, countdown, branch, value, address, h]

/-- One round of the loop: three instructions, after which the machine is back at the first
instruction with the cell 0 decreased by one. -/
theorem exec_countdown_three (m : ℕ → ℤ) (h : 0 < m 0) :
    exec countdown m 3 = some (0, write m 0 (m 0 - 1)) := by
  have h' : ¬ m 0 ≤ 0 := not_le.mpr h
  simp [exec, step, countdown, branch, arith, value, address, h']

/-- On the input `n` the loop runs `n` times: the running time is `3 n + 2`. The running time
depends on the input, through the branching instructions that are followed. -/
theorem runningTime_countdown (n : ℕ) (m : ℕ → ℤ) (h : m 0 = n) :
    runningTime countdown m = some (3 * n + 2) := by
  induction n generalizing m with
  | zero => exact runningTime_countdown_of_nonpos m (by simp [h])
  | succ n ih =>
    have hpos : 0 < m 0 := by rw [h]; exact_mod_cast Nat.succ_pos n
    rw [runningTime_of_exec_eq (exec_countdown_three m hpos),
      ih (write m 0 (m 0 - 1)) (by simp [write, h])]
    simp only [Option.map_some]
    congr 1
    ring

/-! ### Programs without a running time -/

/-- Whether an instruction of a program is the halt instruction. -/
def isHalt (I : Σ f, Instruction f) : Bool :=
  match I with
  | ⟨_, Instruction.halt⟩ => true
  | _ => false

/-- A run that has no state after `j` instructions, and does not stand at a halt instruction
before, has no running time: the machine is stuck, which is not to halt. -/
theorem runningTime_eq_none_of_stuck {P : List (Σ f, Instruction f)} {m : ℕ → ℤ} {j : ℕ}
    (hj : exec P m j = none)
    (hno : ∀ k < j, ∀ s, exec P m k = some s → P[s.1]?.map isHalt ≠ some true) :
    runningTime P m = none := by
  rw [runningTime_eq_none_iff]
  rintro t m' ⟨k, pc, -, hk, hpc⟩
  rcases Nat.lt_or_ge k j with hlt | hge
  · exact hno k hlt _ hk (by rw [hpc]; rfl)
  · rw [exec_eq_none_of_le hge hj] at hk
    exact absurd hk (by simp)

/-- A jump to itself runs for ever: no running time. -/
theorem runningTime_loop (m : ℕ → ℤ) :
    runningTime [⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 0⟩] m = none :=
  runningTime_eq_none_of_exec_eq (j := 1) Nat.one_pos rfl

/-- A division by zero is no halt: no running time, although a halt instruction follows. -/
theorem runningTime_div_zero (m : ℕ → ℤ) :
    runningTime [⟨_, Instruction.div (0, false) (Sum.inl 1) (Sum.inl 0)⟩,
      ⟨_, Instruction.halt⟩] m = none := by
  refine runningTime_eq_none_of_stuck (j := 1) rfl fun k hk s hs => ?_
  obtain rfl : k = 0 := by omega
  obtain rfl : (0, m) = s := Option.some.inj hs
  simp [isHalt]

/-- A program that runs past its last instruction has no running time. -/
theorem runningTime_no_halt (m : ℕ → ℤ) :
    runningTime [⟨_, Instruction.add (0, false) (Sum.inl 1) (Sum.inl 1)⟩] m = none := by
  refine runningTime_eq_none_of_stuck (j := 2) rfl fun k hk s hs => ?_
  have h1 : exec [⟨_, Instruction.add (0, false) (Sum.inl 1) (Sum.inl 1)⟩] m 1 =
      some (1, write m 0 (1 + 1)) := rfl
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · obtain rfl : (0, m) = s := Option.some.inj hs
    simp [isHalt]
  · rw [h1] at hs
    obtain rfl := Option.some.inj hs
    simp

/-- The empty program has no running time: there is no first instruction. -/
theorem runningTime_nil (m : ℕ → ℤ) : runningTime [] m = none := by
  refine runningTime_eq_none_of_stuck (j := 1) rfl fun k hk s hs => ?_
  obtain rfl : k = 0 := by omega
  obtain rfl : (0, m) = s := Option.some.inj hs
  simp

/-- A jump to a position outside the program has no running time, although the program has a
halt instruction. -/
theorem runningTime_jump_outside (m : ℕ → ℤ) :
    runningTime [⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 5⟩, ⟨_, Instruction.halt⟩] m =
      none := by
  refine runningTime_eq_none_of_stuck (j := 2) rfl fun k hk s hs => ?_
  have h1 : exec [⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) 5⟩, ⟨_, Instruction.halt⟩] m 1 =
      some (5, m) := rfl
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · obtain rfl : (0, m) = s := Option.some.inj hs
    simp [isHalt]
  · rw [h1] at hs
    obtain rfl := Option.some.inj hs
    simp

/-- An indirect reference through a negative number has no running time; through a number
that is not negative the same program has running time 2. -/
theorem runningTime_indirect (m : ℕ → ℤ) :
    (m 0 < 0 → runningTime [⟨_, Instruction.add (0, true) (Sum.inl 1) (Sum.inl 1)⟩,
      ⟨_, Instruction.halt⟩] m = none) ∧
    (0 ≤ m 0 → runningTime [⟨_, Instruction.add (0, true) (Sum.inl 1) (Sum.inl 1)⟩,
      ⟨_, Instruction.halt⟩] m = some 2) := by
  constructor
  · intro h
    refine runningTime_eq_none_of_stuck (j := 1) ?_ fun k hk s hs => ?_
    · simp [exec, step, arith, value, address, not_le.mpr h]
    · obtain rfl : k = 0 := by omega
      obtain rfl : (0, m) = s := Option.some.inj hs
      simp [isHalt]
  · intro h
    refine (runningTime_eq_some_iff _ _ _).2
      ⟨write m (m 0).toNat (1 + 1), 1, 1, rfl, ?_, rfl⟩
    simp [exec, step, arith, value, address, h]

end RAM.RunningTime
