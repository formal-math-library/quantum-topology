/-
The complex linear part of an orientation preserving linear map of the plane.
-/
import Canon.Lemmas.Analysis.Complex.BeltramiStructure
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Complex.Module

/-!
# The linear part of a positive map of the plane

A real linear map `v ↦ α v + β conj v` of the plane has determinant `|α|² - |β|²`.  When this is
positive the linear part `α` is the longer one, so it turns as the map does: the quotient of
`T v / v` by `α` stays in the right half plane, and so does the quotient of the linear part of a
composite by the product of the linear parts.

## Main results

* `Complex.det_eq_normSq_sub`: the determinant.
* `Complex.norm_conjPart_lt`: the linear part is the longer one.
* `Complex.re_pos_linearPart_comp`: the linear part of a composite.
-/

open scoped ComplexConjugate

noncomputable section

namespace Complex

/-- The determinant from the two parts. -/
theorem det_eq_normSq_sub (T : ℂ →L[ℝ] ℂ) :
    T.det = normSq (linearPart T) - normSq (conjPart T) := by
  show LinearMap.det (T : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, linearPart, conjPart, normSq_apply]
  ring

/-- The linear part of a positive map is the longer one. -/
theorem norm_conjPart_lt {T : ℂ →L[ℝ] ℂ} (h : 0 < T.det) : ‖conjPart T‖ < ‖linearPart T‖ := by
  rw [det_eq_normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq] at h
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- The linear part of a positive map is not zero. -/
theorem linearPart_ne_zero_of_det_pos {T : ℂ →L[ℝ] ℂ} (h : 0 < T.det) : linearPart T ≠ 0 :=
  norm_pos_iff.1 ((norm_nonneg _).trans_lt (norm_conjPart_lt h))

/-- The identity is its own linear part. -/
@[simp] theorem linearPart_id : linearPart (ContinuousLinearMap.id ℝ ℂ) = 1 := by
  simp [linearPart]

/-- The quotient by the linear part of the values of a positive map stays to the right of `0`. -/
theorem re_pos_one_add_conjPart_div {T : ℂ →L[ℝ] ℂ} (h : 0 < T.det) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    0 < (1 + conjPart T / linearPart T * u).re := by
  have hlt : ‖conjPart T / linearPart T * u‖ < 1 := by
    rw [norm_mul, norm_div]
    calc ‖conjPart T‖ / ‖linearPart T‖ * ‖u‖
        ≤ ‖conjPart T‖ / ‖linearPart T‖ * 1 := by gcongr
      _ < 1 := by
          rw [mul_one, div_lt_one ((norm_nonneg _).trans_lt (norm_conjPart_lt h))]
          exact norm_conjPart_lt h
  have := (neg_le_abs _).trans (abs_re_le_norm (conjPart T / linearPart T * u))
  simp only [add_re, one_re]
  linarith

/-- The linear part of a composite. -/
theorem linearPart_comp (A B : ℂ →L[ℝ] ℂ) :
    linearPart (A.comp B) =
      linearPart A * linearPart B + conjPart A * conj (conjPart B) := by
  have hA : ∀ v, A v = linearPart A * v + conjPart A * conj v := apply_eq_parts A
  generalize linearPart A = a at hA ⊢
  generalize conjPart A = b at hA ⊢
  simp only [linearPart, conjPart, ContinuousLinearMap.comp_apply, hA, map_div₀, map_add, map_mul,
    conj_I, map_ofNat]
  ring

/-- The linear part of a composite turns as the product of the linear parts. -/
theorem re_pos_linearPart_comp {A B : ℂ →L[ℝ] ℂ} (hA : 0 < A.det) (hB : 0 < B.det) :
    0 < (linearPart (A.comp B) / (linearPart A * linearPart B)).re := by
  rw [linearPart_comp, add_div, div_self
    (mul_ne_zero (linearPart_ne_zero_of_det_pos hA) (linearPart_ne_zero_of_det_pos hB)),
    mul_div_mul_comm]
  refine re_pos_one_add_conjPart_div hA (le_of_lt ?_)
  rw [norm_div, norm_conj, div_lt_one ((norm_nonneg _).trans_lt (norm_conjPart_lt hB))]
  exact norm_conjPart_lt hB

/-- The linear part is continuous. -/
theorem continuous_linearPart : Continuous linearPart := by
  unfold linearPart
  fun_prop

/-- The conjugate linear part is continuous. -/
theorem continuous_conjPart : Continuous conjPart := by
  unfold conjPart
  fun_prop

end Complex
