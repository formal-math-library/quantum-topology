/-
The lifted five-term relations and the extended Rogers dilogarithm.
-/
import Canon.Lemmas.Checks.Bloch.GeneralLift
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ExtendedRogers

/-!
# The most general five-term relation of the extended Rogers dilogarithm

The extended Rogers dilogarithm vanishes at the alternating sums of flattenings with given integers
over all five-term relations in the upper half-plane exactly when the integers satisfy the five
equations of the lifted five-term relation.

## Main result

* `Checks.GeneralLift.forall_extendedRogers_eq_zero_iff`
-/

open Complex FlattenedBloch FurtherTheory.FlattenedBlochGroup FiniteTypeFoundations

open scoped Real

namespace Checks.GeneralLift

/-- The dependence of the extended Rogers dilogarithm on the integers of a flattening. -/
theorem extendedRogers_eq (z : PreBloch.Shape) (p q : ℤ) : extendedRogers ⟨z, p, q⟩ =
    extendedRogers ⟨z, 0, 0⟩ + QuotientAddGroup.mk' (AddSubgroup.zmultiples ((π : ℂ) ^ 2))
      (π * I / 2 * (q • log z.1 + p • log (1 - z.1))) := by
  rw [extendedRogers, extendedRogers, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_add,
    zsmul_eq_mul, zsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- **The most general lift.** The extended Rogers dilogarithm vanishes at the alternating sums of
flattenings with given integers over all positive shapes exactly when the integers satisfy the five
equations. -/
theorem forall_extendedRogers_eq_zero_iff (p q : Fin 5 → ℤ) :
    (∀ s, IsPositive s →
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • extendedRogers ⟨s i, p i, q i⟩ = 0) ↔
      Equations p q := by
  refine ⟨fun h => (forall_nu_eq_zero_iff p q).1 fun s hs => ?_, fun h s hs =>
    extendedRogers_fiveTerm _ ((isLiftedFiveTerm_iff hs p q).2 h)⟩
  have h₀ : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • extendedRogers ⟨s i, 0, 0⟩ = 0 :=
    extendedRogers_fiveTerm _ ((isLiftedFiveTerm_iff hs 0 0).2 (by simp [Equations]))
  have h₁ := h s hs
  simp only [extendedRogers_eq _ (p _), zsmul_add, Finset.sum_add_distrib, ← map_zsmul,
    ← map_sum] at h₁
  rw [h₀, zero_add] at h₁
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h₁)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [sum_nu_eq hs, wedge_eq_zero_iff (mul_ne_zero hπ I_ne_zero)]
  refine ⟨-2 * k, mul_left_cancel₀ (div_ne_zero (mul_ne_zero hπ I_ne_zero) two_ne_zero) ?_⟩
  rw [Finset.mul_sum]
  simp only [mul_smul_comm]
  rw [← hk, zsmul_eq_mul]
  push_cast
  linear_combination (k * (π : ℂ) ^ 2) * I_sq

end Checks.GeneralLift
