/-
The halting probability of a loop of programs with random bits.
-/
import Canon.Lemmas.ComplementaryLemmas.Computability.ComposedProgram

/-!
# The halting probability of a loop

Let `A` and `B` be programs with random bits which halt with probability `1` on every input, and
let `β_n` be the probability that the loop `while A(x) do x ← B(x)` has at least `n` rounds.  The
loop with at most `n` rounds halts with probability `1`, the numbers `β_n` do not increase, and the
loop halts with probability `1 - β`, where `β` is their limit.

## Main statements

* `ComplementaryLemmas.RandRAM.pathSum_iSup`, `ComplementaryLemmas.RandRAM.law_iSup`,
  `ComplementaryLemmas.RandRAM.law_add`: the expected value of a supremum and of a sum.
* `ComplementaryLemmas.RandRAM.haltingProb_eq_law`: the halting probability is the expected value of `1`.
* `ComplementaryLemmas.RandRAM.whileIterProb_zero`, `ComplementaryLemmas.RandRAM.whileIterProb_succ`,
  `ComplementaryLemmas.RandRAM.antitone_whileIterProb`: the numbers `β_n`.
* `ComplementaryLemmas.RandRAM.haltingProb_whileTrunc`: the loop with at most `n` rounds halts.
* `ComplementaryLemmas.RandRAM.haltingProb_whileLoop`: the halting probability of the loop.
-/

open scoped ENNReal
open Computability Computability.RandRAM

namespace ComplementaryLemmas.RandRAM

/-! ### Suprema and sums -/

/-- The part of a sum over paths for the supremum of an increasing sequence of functions. -/
theorem pathSumUpTo_iSup (P : List Instr) {f : ℕ → (ℕ → ℤ) → ℝ≥0∞} (hf : Monotone f) (k : ℕ)
    (s : RAM.State) :
    pathSumUpTo P (fun m => ⨆ n, f n m) k s = ⨆ n, pathSumUpTo P (f n) k s := by
  have hmono : ∀ k s, Monotone fun n => pathSumUpTo P (f n) k s := by
    intro k
    induction k with
    | zero => exact fun _ _ _ _ => le_rfl
    | succ k ih =>
      intro s n n' h
      refine Finset.sum_le_sum fun b _ => ?_
      gcongr
      cases step P b s with
      | none => exact hf h _
      | some t => exact ih t h
  induction k generalizing s with
  | zero => simp [pathSumUpTo]
  | succ k ih =>
    simp only [pathSumUpTo]
    rw [← ENNReal.finsetSum_iSup_of_monotone]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [← ENNReal.mul_iSup]
      congr 1
      cases step P b s with
      | none => rfl
      | some t => exact ih t
    · intro b n n' h
      dsimp only
      gcongr
      cases step P b s with
      | none => exact hf h _
      | some t => exact hmono k t h

/-- **Monotone convergence** for the sum over all paths. -/
theorem pathSum_iSup (P : List Instr) {f : ℕ → (ℕ → ℤ) → ℝ≥0∞} (hf : Monotone f)
    (s : RAM.State) : pathSum P (fun m => ⨆ n, f n m) s = ⨆ n, pathSum P (f n) s := by
  simp only [pathSum_eq_iSup, pathSumUpTo_iSup P hf]
  exact iSup_comm

variable {P A B : List Instr} {F G : List ℤ → ℝ≥0∞} {x : List ℤ}

/-- **Monotone convergence** for the expected value of a function of the output. -/
theorem law_iSup (P : List Instr) {F : ℕ → List ℤ → ℝ≥0∞} (hF : Monotone F) (x : List ℤ) :
    law P (fun y => ⨆ n, F n y) x = ⨆ n, law P (F n) x :=
  pathSum_iSup P (f := fun n μ => F n (RAM.readOutput μ)) (fun _ _ h _ => hF h _) _

/-- The expected value is additive. -/
theorem law_add (P : List Instr) (F G : List ℤ → ℝ≥0∞) (x : List ℤ) :
    law P (fun y => F y + G y) x = law P F x + law P G x := by
  have h := pathSum_tsum P
    (fun (b : Bool) μ => cond b (F (RAM.readOutput μ)) (G (RAM.readOutput μ))) ⟨0, start x⟩
  simp only [tsum_bool, cond_true, cond_false] at h
  unfold law
  rw [add_comm (pathSum P _ _), ← h]
  simp only [add_comm]

/-! ### Halting probabilities -/

/-- The halting probability is the expected value of the constant `1`. -/
theorem haltingProb_eq_law (P : List Instr) (x : List ℤ) :
    haltingProb P (x.length :: x) = law P 1 x :=
  haltingProb_eq_pathSum P _

/-- The expected value for a program that halts at once, with its input as its output. -/
theorem law_halt (G : List ℤ → ℝ≥0∞) (x : List ℤ) : law [.base .halt] G x = G x := by
  rw [law, pathSum_of_halt fun b => rfl, readOutput_start]

/-- The expected value for a program that never halts. -/
theorem law_goto (G : List ℤ → ℝ≥0∞) (x : List ℤ) : law [goto 0] G x = 0 := by
  refine le_antisymm ?_ zero_le
  have hstep : ∀ s ∈ {s : RAM.State | s.pc = 0}, ∀ b, step [goto 0] b s = some s := by
    rintro ⟨_, m⟩ rfl b
    exact step_goto b m rfl
  refine pathSum_le (F := fun _ => 0) (I := {s | s.pc = 0}) (fun s hs b t ht => ?_)
    (fun s hs => ?_) rfl
  · rw [hstep s hs b] at ht
    exact Option.some_injective _ ht ▸ hs
  · simp [hstep s hs]

/-- The total probability is at most `1`. -/
theorem law_one_le (P : List Instr) (x : List ℤ) : law P 1 x ≤ 1 := by
  refine pathSum_le (F := fun _ => 1) (I := Set.univ) (fun _ _ _ _ _ => trivial) (fun s _ => ?_)
    trivial
  refine (Finset.sum_le_sum fun b _ => ?_).trans_eq (sum_half 1)
  gcongr
  cases step P b s <;> exact le_rfl

/-! ### The number of rounds of a loop -/

/-- The loop has at least no rounds. -/
theorem whileIterProb_zero (A B : List Instr) (x : List ℤ) :
    whileIterProb A B (x.length :: x) 0 = 1 := by
  rw [whileIterProb, haltingProb_eq_law]
  exact law_halt 1 x

/-- **The recursion for the number of rounds**: the loop has at least `n + 1` rounds if the test
succeeds and the loop that begins with the next value has at least `n` rounds. -/
theorem whileIterProb_succ (A B : List Instr) (x : List ℤ) (n : ℕ) :
    whileIterProb A B (x.length :: x) (n + 1) = law A (fun b => if b.headD 0 ≠ 0 then
      law B (fun y => whileIterProb A B (y.length :: y) n) x else 0) x := by
  simp only [whileIterProb, haltingProb_eq_law]
  rw [unroll, law_cond, law_serial, law_goto]

/-- The probability that the loop has at least `n` rounds does not increase with `n`. -/
theorem antitone_whileIterProb (A B : List Instr) (x : List ℤ) :
    Antitone (whileIterProb A B (x.length :: x)) := by
  refine antitone_nat_of_succ_le fun n => ?_
  induction n generalizing x with
  | zero =>
    rw [whileIterProb_zero, whileIterProb, haltingProb_eq_law]
    exact law_one_le _ _
  | succ n ih =>
    rw [whileIterProb_succ, whileIterProb_succ A B x n]
    refine law_mono A (fun b => ?_) x
    dsimp only
    split_ifs
    · exact law_mono B ih x
    · exact le_rfl

/-! ### Loops of programs that halt -/

/-- If the two programs halt with probability `1` on every input, then so does the loop with at most
`n` rounds. -/
theorem haltingProb_whileTrunc (hA : ∀ x : List ℤ, haltingProb A (x.length :: x) = 1)
    (hB : ∀ x : List ℤ, haltingProb B (x.length :: x) = 1) (n : ℕ) (x : List ℤ) :
    haltingProb (whileTrunc A B n) (x.length :: x) = 1 := by
  simp only [haltingProb_eq_law] at hA hB ⊢
  induction n generalizing x with
  | zero => exact law_halt 1 x
  | succ n ih =>
    have h : law (unroll [.base .halt] A B n) 1 = 1 := funext ih
    rw [whileTrunc, unroll, law_cond, law_serial, law_halt, h, hB]
    exact (congrFun (congrArg (law A) (funext fun b => ite_self 1)) x).trans (hA x)

/-- One round of the loop. -/
theorem turn_apply (A B : List Instr) (F G : List ℤ → ℝ≥0∞) (x : List ℤ) :
    turn A B G F x = law A (fun b => if b.headD 0 ≠ 0 then law B F x else G x) x := rfl

/-- The loop as the limit of the loops that count only the runs with fewer than `n` rounds. -/
theorem law_whileLoop_eq_iSup (A B : List Instr) (G : List ℤ → ℝ≥0∞) (x : List ℤ) :
    law (whileLoop A B) G x = ⨆ n, (turn A B G)^[n] 0 x := by
  have hmono : Monotone fun n => (turn A B G)^[n] 0 :=
    (turn A B G).monotone.monotone_iterate_of_le_map fun _ => zero_le
  rw [law_whileLoop]
  refine le_antisymm (OrderHom.lfp_le (turn A B G) (a := fun x => ⨆ n, (turn A B G)^[n] 0 x)
    (fun x => ?_) x) (iSup_le fun n => ?_)
  · refine le_trans ?_ (iSup_le fun n => le_iSup_of_le (n + 1)
      (congrFun (Function.iterate_succ_apply' (turn A B G) n 0) x).ge)
    refine le_of_eq_of_le ?_ (law_iSup A (F := fun n b => if b.headD 0 ≠ 0 then
      law B ((turn A B G)^[n] 0) x else G x) (fun n n' h b => ?_) x).le
    · rw [turn_apply]
      refine congrFun (congrArg (law A) (funext fun b => ?_)) x
      split_ifs
      · exact law_iSup B hmono x
      · exact iSup_const.symm
    · dsimp only
      split_ifs
      · exact law_mono B (hmono h) x
      · exact le_rfl
  · induction n generalizing x with
    | zero => exact zero_le
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← OrderHom.map_lfp (turn A B G)]
      exact (turn A B G).monotone (fun y => ih y) x

/-- **The halting probability of a loop.**  If the two programs halt with probability `1` on every
input, then the loop halts with probability `1 - β`, where `β` is the limit of the probabilities
that it has at least `n` rounds. -/
theorem haltingProb_whileLoop (hA : ∀ x : List ℤ, haltingProb A (x.length :: x) = 1)
    (hB : ∀ x : List ℤ, haltingProb B (x.length :: x) = 1) (x : List ℤ) :
    haltingProb (whileLoop A B) (x.length :: x) = 1 - whileIterProbLim A B (x.length :: x) := by
  have hsum : ∀ n x, (turn A B 1)^[n] 0 x + whileIterProb A B (x.length :: x) n = 1 := by
    simp only [haltingProb_eq_law] at hA hB
    intro n
    induction n with
    | zero => exact fun x => by rw [whileIterProb_zero]; exact zero_add 1
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', whileIterProb_succ, turn_apply]
      refine (law_add A _ _ x).symm.trans (Eq.trans ?_ (hA x))
      refine congrFun (congrArg (law A) (funext fun b => ?_)) x
      split_ifs
      · refine (law_add B _ _ x).symm.trans (Eq.trans ?_ (hB x))
        exact congrFun (congrArg (law B) (funext ih)) x
      · exact add_zero _
  rw [haltingProb_eq_law, law_whileLoop_eq_iSup, whileIterProbLim, ENNReal.sub_iInf]
  refine iSup_congr fun n => ?_
  refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) (hsum n x)
  exact le_add_self.trans (hsum n x).le

end ComplementaryLemmas.RandRAM
