/-
The closed chains of gaps along the walls.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Shape
import Canon.Lemmas.Combinatorics.InvolutionPotential
import Mathlib.GroupTheory.GroupAction.Period

/-!
# Chains of gaps

A wall leads from the chord of a gap to that of its mate, and the slab over that chord to the same
chord on the other side, where the next wall starts.  So the gaps run in closed chains, and with
them the ends of the chords, each wall exchanging them or not.  A chain never comes back to a wall
it has used in the other direction, because no gap is its own mate or its own opposite.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.flipGap`: the gap of the same chord on the other side.
* `SkeinStructure.Guts.DiscSystem.Mating.Chain`: closed chains of gaps with their ends.

## Main results

* `SkeinStructure.Guts.DiscSystem.Mating.exists_chain`: a chain through every gap.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- Turning twice. -/
theorem turn_xor (a b : Bool) (u : I) : turn a (turn b u) = turn (xor a b) u := by
  cases a <;> cases b <;> simp [turn]

/-- A turn is injective. -/
theorem turn_injective (r : Bool) : Injective (turn r) := fun u v h => by
  cases r
  exacts [h, unitInterval.symm_inj.1 h]

/-- A turn keeps the pair of the ends. -/
theorem turn_eq_end_iff (r : Bool) (u : I) :
    (turn r u = 0 ∨ turn r u = 1) ↔ u = 0 ∨ u = 1 := by
  cases r <;> simp [turn, or_comm]

/-- A turn is continuous. -/
theorem continuous_turn (r : Bool) : Continuous (turn r) := by
  cases r
  exacts [continuous_id, unitInterval.continuous_symm]

variable (D) in
/-- The gap of the same chord seen from the other side. -/
def flipGap (q : D.gaps) : D.gaps :=
  ⟨((q.1.1.1, !q.1.1.2), q.1.2), q.2⟩

/-- The other side of the other side is the first. -/
theorem flipGap_flipGap (q : D.gaps) : D.flipGap (D.flipGap q) = q :=
  Subtype.ext (Prod.ext (Prod.ext rfl (Bool.not_not _)) rfl)

/-- Gaps of one chord on one disc are equal or opposite. -/
theorem eq_or_eq_flipGap {q q' : D.gaps} (hi : q'.1.1.1 = q.1.1.1) (h : q'.1.2 = q.1.2) :
    q' = q ∨ q' = D.flipGap q := by
  rcases Bool.eq_or_eq_not q'.1.1.2 q.1.1.2 with hb | hb
  exacts [Or.inl (Subtype.ext (Prod.ext (Prod.ext hi hb) h)),
    Or.inr (Subtype.ext (Prod.ext (Prod.ext hi hb) h))]

namespace Mating

variable (M : Mating D)

/-- A closed chain of gaps: after each comes the opposite of its mate, and the ends of the chords
are turned as the walls between them say. -/
structure Chain where
  /-- The gaps of the chain. -/
  gap : ℤ → D.gaps
  /-- Whether the chord has its ends turned. -/
  turnAt : ℤ → Bool
  /-- The number of walls of the chain. -/
  period : ℕ
  period_pos : 0 < period
  gap_succ (j : ℤ) : gap (j + 1) = D.flipGap (M.mate (gap j))
  turnAt_succ (j : ℤ) : turnAt (j + 1) = xor (M.rev (gap j)) (turnAt j)
  gap_eq_iff (i j : ℤ) : gap i = gap j ↔ (period : ℤ) ∣ j - i
  mate_gap_ne (i j : ℤ) : M.mate (gap i) ≠ gap j

variable {M}

/-- The gap after the mate of a gap is the gap before it. -/
theorem Chain.mate_gap_succ (C : M.Chain) (j : ℤ) :
    D.flipGap (C.gap (j + 1)) = M.mate (C.gap j) := by
  rw [C.gap_succ, flipGap_flipGap]

/-- The gaps of a chain repeat after its period. -/
theorem Chain.gap_add_mul_period (C : M.Chain) (j l : ℤ) :
    C.gap (j + l * C.period) = C.gap j :=
  ((C.gap_eq_iff _ _).2 ⟨l, by ring⟩).symm

/-- The turns after one period differ by one turn from those before. -/
theorem Chain.turnAt_add_period (C : M.Chain) (j : ℤ) :
    C.turnAt (j + C.period) = xor (C.turnAt j) (xor (C.turnAt C.period) (C.turnAt 0)) := by
  have hg : ∀ j, C.gap (j + C.period) = C.gap j := fun j => by
    simpa using C.gap_add_mul_period j 1
  have step : ∀ j, xor (C.turnAt (j + 1 + C.period)) (C.turnAt (j + 1)) =
      xor (C.turnAt (j + C.period)) (C.turnAt j) := fun j => by
    rw [add_right_comm, C.turnAt_succ, C.turnAt_succ, hg]
    cases M.rev (C.gap j) <;> simp
  have h : xor (C.turnAt (j + C.period)) (C.turnAt j) = xor (C.turnAt C.period) (C.turnAt 0) := by
    induction j using Int.induction_on with
    | zero => rw [zero_add]
    | succ n ih => rw [step, ih]
    | pred n ih => rw [← ih, ← step (-n - 1), sub_add_cancel]
  rw [← h]
  cases C.turnAt j <;> simp

variable (M)

/-- **Every gap is in a chain.** -/
theorem exists_chain (q : D.gaps) : ∃ C : M.Chain, C.gap 0 = q := by
  have hm : Involutive M.mate := M.mate_mate
  have hf : Involutive D.flipGap := flipGap_flipGap
  let S : Equiv.Perm D.gaps := hm.toPerm.trans hf.toPerm
  let T : Equiv.Perm (D.gaps × Bool) := ⟨fun p => (S p.1, xor (M.rev p.1) p.2),
    fun p => (S.symm p.1, xor (M.rev (S.symm p.1)) p.2),
    fun p => by simp, fun p => by simp⟩
  have hT : ∀ j : ℤ, (T ^ (j + 1)) (q, false) = T ((T ^ j) (q, false)) := fun j => by
    rw [add_comm, zpow_one_add]
    rfl
  have hfst : ∀ j : ℤ, ((T ^ j) (q, false)).1 = (S ^ j) q := fun j => by
    have hs : ∀ j : ℤ, (S ^ (j + 1)) q = S ((S ^ j) q) := fun j => by
      rw [add_comm, zpow_one_add]
      rfl
    induction j using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [hT, hs, ← ih]
      rfl
    | pred n ih =>
      refine S.injective ?_
      rw [← hs, sub_add_cancel, ← ih, ← sub_add_cancel (-(n : ℤ)) 1, hT, sub_add_cancel]
      rfl
  refine ⟨{
    gap := fun j => (S ^ j) q
    turnAt := fun j => ((T ^ j) (q, false)).2
    period := MulAction.period S q
    period_pos := MulAction.period_pos_of_orderOf_pos (orderOf_pos S) q
    gap_succ := fun j => by
      rw [add_comm, zpow_one_add]
      rfl
    turnAt_succ := fun j => by
      rw [hT, ← hfst j]
      rfl
    gap_eq_iff := fun i j => by
      rw [← MulAction.zpow_smul_eq_iff_period_dvd, Equiv.Perm.smul_def]
      constructor
      · intro h
        refine (S ^ i).injective ?_
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel, ← h]
      · intro h
        conv_lhs => rw [← h]
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]
    mate_gap_ne := fun i j h => by
      refine Function.Involutive.zpow_trans_apply_ne hm hf (fun x e => M.mate_side_ne x (by rw [e]))
        (fun x e => (Bool.not_eq_self _).1 ((congrArg (fun q : D.gaps => q.1.1.2) e :)))
        (1 + i - j) ((S ^ j) q) ?_
      show (S ^ (1 + i - j)) _ = _
      rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, zpow_one_add, Equiv.Perm.mul_apply,
        ← h]
      rfl }, rfl⟩

end Mating

end SkeinStructure.Guts.DiscSystem

end
