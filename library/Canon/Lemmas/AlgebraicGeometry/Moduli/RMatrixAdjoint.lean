/-
The symplectic condition of `R`-matrices by adjoints.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.RMatrixLaws

/-!
# The symplectic condition by adjoints

Teleman writes the condition of a symplectic series `E(z)` as `E*(z) = E⁻¹(-z)`, where `E*` is the
adjoint for the pairing (*The structure of 2D semi-simple field theories*, p. 19).

## Main result

* `RMatrix.exists_series_eq_iff_adjoint`: these series are the `R`-matrices.
-/

open Finset

namespace RMatrix

/-- **The `R`-matrices are the series `E(z) = 1 + E₁z + …` with `E*(z) = E⁻¹(-z)`**, for the adjoint
`E*(z)` of `E(z)`. -/
theorem exists_series_eq_iff_adjoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {η : LinearMap.BilinForm ℂ V} (hη : η.Nondegenerate)
    (E : PowerSeries (Module.End ℂ V)) :
    (∃ R : RMatrix η, R.series = E) ↔ PowerSeries.constantCoeff E = 1 ∧
      ∃ F, E * F = 1 ∧ ∀ k, η.IsAdjointPair η ((-1 : ℂ) ^ k • F.coeff k) (E.coeff k) := by
  have hinv : PowerSeries.constantCoeff E = 1 → E * PowerSeries.invOfUnit E 1 = 1 ∧
      PowerSeries.invOfUnit E 1 * E = 1 := fun h =>
    ⟨PowerSeries.mul_invOfUnit _ 1 (by rw [h, Units.val_one]),
      PowerSeries.invOfUnit_mul _ 1 (by rw [h, Units.val_one])⟩
  constructor
  · rintro ⟨R, rfl⟩
    refine ⟨R.constantCoeff_series, _, (hinv R.constantCoeff_series).1, fun k x y => ?_⟩
    have h := pairing_invCoeff hη R k x y
    rw [invCoeff] at h
    rw [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, h, ← mul_assoc, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul]
  · rintro ⟨h0, F, hF, h⟩
    have hFE : F * E = 1 := left_inv_eq_right_inv (hinv h0).2 hF ▸ (hinv h0).2
    refine ⟨⟨E, h0, fun k u w => ?_⟩, rfl⟩
    have h1 := congrArg (fun T : Module.End ℂ V => η (T u) w) (congrArg (PowerSeries.coeff k) hFE)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ← Finset.Nat.sum_antidiagonal_swap,
      LinearMap.sum_apply, map_sum, LinearMap.sum_apply] at h1
    refine (Finset.sum_congr rfl fun p _ => ?_).trans (h1.trans (by split_ifs <;> simp))
    rw [← h p.2, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rfl

end RMatrix
