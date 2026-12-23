import Canon.Geometry.Manifold.ChernSimons.FlatValues.Widening.CsFlat

open scoped Quaternion Manifold ContDiff
open ThreeSphere

namespace ChernSimons.FlatValuesS3

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The coordinates `1, i, j, k` of a quaternion, as a vector. -/
def quatVec (q : ℍ[ℝ]) : Fin 4 → ℝ := ![q.re, q.imI, q.imJ, q.imK]

/-- `−2 Re(⁅x̄p, x̄q⁆ x̄r) = 4 |x|² det(x, p, q, r)`, the columns being the coordinates. -/
theorem neg_two_re_lie_mul (x p q r : ℍ[ℝ]) :
    -(2 * (⁅star x * p, star x * q⁆ * (star x * r)).re) =
      4 * (x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2) *
        Matrix.det (Matrix.of fun i j ↦ quatVec (![x, p, q, r] j) i) := by
  rw [det4]
  simp [quatVec, Ring.lie_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  ring

/-- On `S³` the Chern–Simons 3-form of the Maurer–Cartan field, for the trace `quatGaugeTrace`,
is four times the determinant form `form x (J x)`: `det(x, dι u, dι v, dι z)` in `ℝ⁴`. -/
theorem csForm_mcField_eq_form (x : S3) (u v z : TangentSpace (𝓡 3) x) :
    csForm quatGaugeTrace ⟨mcField, 0⟩ x u v z =
      ((4 * form (x : E4) (J x) ![(u : E3), v, z] : ℝ) : ℂ) := by
  have hx : (toQuat (x : E4)).re ^ 2 + (toQuat (x : E4)).imI ^ 2 + (toQuat (x : E4)).imJ ^ 2 +
      (toQuat (x : E4)).imK ^ 2 = 1 := by
    have h := normSq_toQuat (x : E4)
    rw [Quaternion.normSq_def', norm_eq_of_mem_sphere x, one_pow] at h
    exact h
  rw [csForm_mcField, neg_two_re_lie_mul, hx, mul_one, form_apply, D4_apply]
  congr 3
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end ChernSimons.FlatValuesS3
