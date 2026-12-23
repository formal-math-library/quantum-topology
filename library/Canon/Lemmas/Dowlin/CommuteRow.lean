/-
The signs of the states of a grid and counts of rectangles.
-/
import Canon.Lemmas.Dowlin.Commute
import Canon.Lemmas.Grid.RectSymmetry

/-!
# The signs of the states

Every count of rectangles anticommutes with the operator multiplying a state by the sign of its
permutation (`Grid.signStates_comp_rectCount`), an involution.
-/

open Finset

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A]

/-- Every state multiplied by the sign of its permutation. -/
noncomputable def signStates : (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A) :=
  Finsupp.linearCombination A fun x =>
    (Equiv.Perm.sign x : ℤ) • Finsupp.single x (1 : A)

theorem signStates_single (x : Equiv.Perm (Fin n)) (a : A) :
    signStates (Finsupp.single x a) = (Equiv.Perm.sign x : ℤ) • Finsupp.single x a := by
  rw [signStates, Finsupp.linearCombination_single, smul_comm, Finsupp.smul_single_one]

/-- A count of rectangles anticommutes with the signs of the states. -/
theorem signStates_comp_rectCount (T : SignAssignment n) (c : EmptyRectB n → A) :
    signStates ∘ₗ rectCount T c = -(rectCount T c ∘ₗ signStates) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, Finsupp.lsingle_apply, signStates_single,
    map_zsmul, rectCount_single, map_sum, smul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [r.sign_tgt, (mem_filter.1 hr).2, smul_smul, smul_smul, ← neg_smul, Units.val_neg]
  congr 1
  ring

theorem signStates_signStates (v : Equiv.Perm (Fin n) →₀ A) : signStates (signStates v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | single x a =>
    rw [signStates_single, map_zsmul, signStates_single, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]

end Grid
