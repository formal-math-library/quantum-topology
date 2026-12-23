/-
The action of π on the roots in the algebra of type A.
-/
import Canon.DAHA.TypeA.Algebra

/-!
# The affine root

Conjugation by `π` carries the simple roots `X_(i+1) X_(i+2)⁻¹` one step on, and the last one to
`X_0 = q X_θ⁻¹` for the highest root `X_θ = X_1 X_N⁻¹`, whatever the scalar `e`.

## Main results

* `DAHA.TypeA.pi_conj_root`: the step on the simple roots.
* `DAHA.TypeA.pi_conj_last_root`: the affine root.
-/

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- Conjugation by `π` moves a simple root one step on. -/
theorem pi_conj_root {i : ℕ} (hi : i + 1 < n) :
    (piUnit : (ScaledAlgebra n q e v)ˣ) * (x i * (x (i + 1))⁻¹) * piUnit⁻¹ =
      x (i + 1) * (x (i + 2))⁻¹ := by
  have R := rels (n := n) (q := q) (e := e) (v := v)
  have h1 : (piUnit : (ScaledAlgebra n q e v)ˣ) * x i * piUnit⁻¹ = scalar _ e * x (i + 1) := by
    rw [mul_inv_eq_iff_eq_mul]; exact R.p_lift (by omega)
  have h2 : (piUnit : (ScaledAlgebra n q e v)ˣ) * x (i + 1) * piUnit⁻¹ = scalar _ e * x (i + 2) := by
    rw [mul_inv_eq_iff_eq_mul]; exact R.p_lift hi
  calc piUnit * (x i * (x (i + 1))⁻¹) * piUnit⁻¹
      = piUnit * x i * piUnit⁻¹ * (piUnit * x (i + 1) * piUnit⁻¹)⁻¹ := by group
    _ = scalar _ e * (x (i + 1) * (x (i + 2))⁻¹) * (scalar _ e)⁻¹ := by rw [h1, h2]; group
    _ = x (i + 1) * (x (i + 2))⁻¹ := by rw [(scalar_central e _).eq, mul_inv_cancel_right]

/-- Conjugation by `π` carries the last simple root to the affine root `q X_θ⁻¹`. -/
theorem pi_conj_last_root {m : ℕ} :
    (piUnit : (ScaledAlgebra (m + 1) q e v)ˣ) * (x m * (x (m + 1))⁻¹) * piUnit⁻¹ =
      scalar _ q * (x (m + 1) * (x 0)⁻¹) := by
  have R := rels (n := m + 1) (q := q) (e := e) (v := v)
  have h1 : (piUnit : (ScaledAlgebra (m + 1) q e v)ˣ) * x m * piUnit⁻¹ = scalar _ e * x (m + 1) := by
    rw [mul_inv_eq_iff_eq_mul]; exact R.p_lift (by omega)
  have h2 : (piUnit : (ScaledAlgebra (m + 1) q e v)ˣ) * x (m + 1) * piUnit⁻¹ = scalar _ (e * q⁻¹) *
      x 0 := by
    rw [mul_inv_eq_iff_eq_mul,
      show (x 0 : (ScaledAlgebra (m + 1) q e v)ˣ) = xUnit from Words.lift_zero _ _]
    exact R.p_last
  calc piUnit * (x m * (x (m + 1))⁻¹) * piUnit⁻¹
      = piUnit * x m * piUnit⁻¹ * (piUnit * x (m + 1) * piUnit⁻¹)⁻¹ := by group
    _ = scalar _ e * (x (m + 1) * (x 0)⁻¹) * (scalar _ (e * q⁻¹))⁻¹ := by rw [h1, h2]; group
    _ = scalar _ q * (x (m + 1) * (x 0)⁻¹) := by
      rw [mul_assoc, ← ((scalar_central (e * q⁻¹) _).inv_left).eq, ← mul_assoc]
      refine congrArg (· * _) ?_
      rw [scalar, scalar, scalar, ← map_inv, ← map_mul]
      congr 1
      simp [mul_left_comm]

end DAHA.TypeA
