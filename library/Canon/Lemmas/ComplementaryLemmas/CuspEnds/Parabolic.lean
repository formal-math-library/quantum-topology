/-
Isometries of the hyperbolic plane that fix a null vector.
-/
import Canon.Lemmas.ComplementaryLemmas.ArcLift.Sheet
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Isometries of the hyperbolic plane that fix a null vector

The hyperbolic plane is the upper sheet of the hyperboloid. An isometry that fixes a null vector `x`
moves the points of the plane along the horocycles at `x`, by the same amount on each horocycle.

## Main results

* `ComplementaryLemmas.CuspEnds.exists_area_mulVec`: such an isometry is a shear along the horocycles.
* `ComplementaryLemmas.CuspEnds.sq_mul_form_sub`: the distance by which it moves a vector.
* `ComplementaryLemmas.CuspEnds.trace_eq_three`: its matrix has trace three.
-/

noncomputable section

open Hyperboloid Matrix

namespace ComplementaryLemmas.CuspEnds

/-- The Minkowski form in three coordinates. -/
theorem form_apply (v w : Fin 3 → ℝ) :
    minkowskiForm (n := 2) v w = -(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2) := by
  simp [minkowskiForm, Fin.sum_univ_two]

/-- The area form of the last two coordinates. It is a coordinate along the horocycles at the null
vector `x`. -/
def area (x v : Fin 3 → ℝ) : ℝ := x 1 * v 2 - x 2 * v 1

/-- The first coordinate of a vector in terms of its product with a null vector `x`, its square and
its coordinate along the horocycles at `x`. -/
theorem two_mul_apply_zero {x : Fin 3 → ℝ} (hx : minkowskiForm (n := 2) x x = 0) (v : Fin 3 → ℝ) :
    2 * x 0 * -minkowskiForm (n := 2) v x * v 0 =
      minkowskiForm (n := 2) v x ^ 2 + area x v ^ 2 - x 0 ^ 2 * minkowskiForm (n := 2) v v := by
  simp only [form_apply, area] at hx ⊢
  linear_combination -(v 1 ^ 2 + v 2 ^ 2) * hx

/-- The isometries have determinant one. -/
theorem det_eq_one {g : GL (Fin 3) ℝ} (hg : g ∈ isometryGroup 2) : g.1.det = 1 := by
  have h : g.1ᵀ * diagonal ![-1, 1, 1] * g.1 = diagonal ![-1, 1, 1] := by
    ext i j
    have h := minkowskiForm_mulVec_eq hg (Pi.single i 1) (Pi.single j 1)
    simp only [form_apply, mulVec_single_one] at h
    fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal, Matrix.col] at h ⊢
      linarith
  have h1 := congrArg det h
  rw [det_mul, det_mul, det_transpose, det_diagonal] at h1
  simp [Fin.prod_univ_three] at h1
  have h2 : 0 < g.1.det := hg.2
  nlinarith

/-- An isometry that fixes a null vector `x` is a shear along the horocycles at `x`. -/
theorem exists_area_mulVec {g : GL (Fin 3) ℝ} (hg : g ∈ isometryGroup 2) {x : Fin 3 → ℝ}
    (hx : minkowskiForm (n := 2) x x = 0) (hx0 : x 0 ≠ 0) (hgx : g.1 *ᵥ x = x) :
    ∃ β : ℝ, ∀ v, area x (g.1 *ᵥ v) = area x v + β * minkowskiForm (n := 2) v x := by
  obtain ⟨y, hy⟩ : ∃ y, g.1 *ᵥ y = ![1, 0, 0] := ⟨g⁻¹.1 *ᵥ ![1, 0, 0], by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]⟩
  have hyx := minkowskiForm_mulVec_eq hg y x
  rw [hy, hgx] at hyx
  have h0 : ∀ u j, ∑ k, u k * g.1 j k = (g.1 *ᵥ u) j := fun u j => by
    simp only [mulVec, dotProduct, mul_comm]
  refine ⟨area x y / x 0, fun v => ?_⟩
  have h1 : Matrix.of ![y, x, v] * g.1ᵀ = Matrix.of ![![1, 0, 0], x, g.1 *ᵥ v] := by
    ext i j
    fin_cases i
    exacts [(h0 y j).trans (congrFun hy j), (h0 x j).trans (congrFun hgx j), h0 v j]
  have h2 := congrArg det h1
  rw [det_mul, det_transpose, det_eq_one hg, mul_one] at h2
  simp only [det_fin_three, of_apply, cons_val, area, form_apply] at h2 hyx hx ⊢
  field_simp
  linear_combination -x 0 * h2 + (x 1 * v 2 - x 2 * v 1) * hyx + (y 1 * v 2 - y 2 * v 1) * hx

/-- The distance by which an isometry with the fixed null vector `x` moves a vector. -/
theorem sq_mul_form_sub {g : GL (Fin 3) ℝ} (hg : g ∈ isometryGroup 2) {x : Fin 3 → ℝ}
    (hx : minkowskiForm (n := 2) x x = 0) (hgx : g.1 *ᵥ x = x) {β : ℝ}
    (hβ : ∀ v, area x (g.1 *ᵥ v) = area x v + β * minkowskiForm (n := 2) v x) (v : Fin 3 → ℝ) :
    2 * x 0 ^ 2 * (minkowskiForm (n := 2) v v - minkowskiForm (n := 2) v (g.1 *ᵥ v)) =
      (β * minkowskiForm (n := 2) v x) ^ 2 := by
  have h1 := minkowskiForm_mulVec_eq hg v x
  have h2 := minkowskiForm_mulVec_eq hg v v
  have h3 := two_mul_apply_zero hx (g.1 *ᵥ v - v)
  have h4 := hβ v
  rw [hgx] at h1
  have h5 : minkowskiForm (n := 2) (g.1 *ᵥ v - v) x = 0 := by
    simp only [form_apply, Pi.sub_apply] at h1 ⊢
    linarith
  have h6 : area x (g.1 *ᵥ v - v) = β * minkowskiForm (n := 2) v x := by
    simp only [area, Pi.sub_apply] at h4 ⊢
    linarith
  rw [h5, h6] at h3
  simp only [form_apply, Pi.sub_apply] at h2 h3 ⊢
  linear_combination h3 - x 0 ^ 2 * h2

/-- An isometry that fixes a null vector has trace three. -/
theorem trace_eq_three {g : GL (Fin 3) ℝ} (hg : g ∈ isometryGroup 2) {x : Fin 3 → ℝ}
    (hx : minkowskiForm (n := 2) x x = 0) (hx0 : x 0 ≠ 0) (hgx : g.1 *ᵥ x = x) :
    g.1.trace = 3 := by
  obtain ⟨β, hβ⟩ := exists_area_mulVec hg hx hx0 hgx
  have h0 := sq_mul_form_sub hg hx hgx hβ (Pi.single 0 1)
  have h1 := sq_mul_form_sub hg hx hgx hβ (Pi.single 1 1)
  have h2 := sq_mul_form_sub hg hx hgx hβ (Pi.single 2 1)
  simp only [form_apply, mulVec_single_one] at h0 h1 h2 hx
  simp [Matrix.col] at h0 h1 h2
  rw [trace_fin_three]
  have hx2 : x 0 ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  refine mul_left_cancel₀ hx2 ?_
  linear_combination (h0 - h1 - h2 - β ^ 2 * hx) / 2

end ComplementaryLemmas.CuspEnds
