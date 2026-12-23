/-
The translation vector of an `R`-matrix.
-/
import Canon.AlgebraicGeometry.Moduli.GiventalAction

/-!
# The translation vector of an `R`-matrix

The translation vector `T(z) = z(1 - R⁻¹(z)1)` of an `R`-matrix is the only series that `R` undoes:
`R(z)` carries `z 1 - T(z)` to `z 1`.

## Main results

* `RMatrix.eq_translationCoeff_iff`: this characterisation.
-/

open Finset

namespace RMatrix

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {η : LinearMap.BilinForm ℂ V}

/-- **The translation vector is the only series `T(z)` with `R(z)(z 1 - T(z)) = z 1`.** -/
theorem eq_translationCoeff_iff (R : RMatrix η) (one : V) (T : ℕ → V) :
    T = R.translationCoeff one ↔
      ∀ k, ∑ p ∈ antidiagonal k, PowerSeries.coeff p.1 R.series
        ((if p.2 = 1 then one else 0) - T p.2) = if k = 1 then one else 0 := by
  have h1 (k : ℕ) : ∑ p ∈ antidiagonal k, PowerSeries.coeff p.1 R.series
      ((if p.2 = 1 then one else 0) - R.translationCoeff one p.2) = if k = 1 then one else 0 := by
    cases k with
    | zero => simp [translationCoeff]
    | succ k =>
      have h := congrArg (fun f : PowerSeries (Module.End ℂ V) => PowerSeries.coeff k f one)
        (PowerSeries.mul_invOfUnit R.series 1 (by rw [R.constantCoeff_series, Units.val_one]))
      simp only [PowerSeries.coeff_mul, PowerSeries.coeff_one, LinearMap.sum_apply,
        Module.End.mul_apply] at h
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp only [translationCoeff, add_eq_right, sub_sub_cancel, zero_ne_one, if_false, sub_zero,
        map_zero, zero_add]
      refine h.trans ?_
      split_ifs <;> simp
  refine ⟨fun h => h ▸ h1, fun h => funext fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h2 := (h k).trans (h1 k).symm
    rw [← sub_eq_zero, ← sum_sub_distrib, sum_eq_single (0, k)] at h2
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff, R.constantCoeff_series,
        Module.End.one_apply, sub_sub_sub_cancel_left] at h2
      exact (sub_eq_zero.1 h2).symm
    · rintro ⟨i, j⟩ hp hne
      have hj : j < k := by
        rw [mem_antidiagonal] at hp
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact absurd (by simpa using hp) (fun h : j = k => hne (by rw [h]))
        · omega
      simp only [ih j hj, sub_self]
    · simp

end RMatrix
