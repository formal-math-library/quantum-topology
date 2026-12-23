/-
Affine coordinates of the plane adapted to a vector.
-/
import Canon.Diagram.Plane
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Affine coordinates of the plane adapted to a vector

For a nonzero vector `v` of the plane, the two linear functions `x ↦ ⟪v, x⟫` and
`x ↦ planeDet v x` are orthogonal coordinates of the plane, and they keep the orientation.  This
file gives Lagrange's identity for them and the affine coordinate systems obtained by scaling
the two coordinates and moving the origin.

## Main results

* `Diagram.inner_sq_add_planeDet_sq`: Lagrange's identity
  `⟪v, x⟫ ^ 2 + planeDet v x ^ 2 = ‖v‖ ^ 2 * ‖x‖ ^ 2`.
* `Diagram.exists_frame_chart`: a linear automorphism `L` of the plane and a point `q` such that
  `L (x - q)` has the coordinates `a * (⟪v, x⟫ - ξ₀)` and `b * (planeDet v x - η₀)`.
-/

noncomputable section

namespace Diagram

/-- The inner product of two vectors of the plane, in coordinates. -/
theorem inner_eq_coord (v x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v x = v 0 * x 0 + v 1 * x 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- The squared norm of a vector of the plane, in coordinates. -/
theorem norm_sq_eq_coord (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **Lagrange's identity in the plane.** -/
theorem inner_sq_add_planeDet_sq (v x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v x ^ 2 + planeDet v x ^ 2 = ‖v‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [inner_eq_coord, norm_sq_eq_coord, norm_sq_eq_coord, planeDet]
  ring

/-- The linear map of the plane with the coordinates `a * ⟪v, x⟫` and `b * planeDet v x`. -/
def frameMap (v : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[a * inner ℝ v x, b * planeDet v x]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [inner_eq_coord, planeDet] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [inner_eq_coord, planeDet] <;> ring

/-- The inverse of `Diagram.frameMap`, for a nonzero vector and nonzero scales. -/
def frameInv (v : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[(z 0 / a * v 0 - z 1 / b * v 1) / ‖v‖ ^ 2,
    (z 0 / a * v 1 + z 1 / b * v 0) / ‖v‖ ^ 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- **Affine coordinates of the plane adapted to a vector.**  For a nonzero vector `v`, positive
scales `a`, `b` and an origin `(ξ₀, η₀)` there are a linear automorphism `L` of the plane and a
point `q` such that `L x` has the coordinates `a * ⟪v, x⟫` and `b * planeDet v x`, and
`L (x - q)` the coordinates `a * (⟪v, x⟫ - ξ₀)` and `b * (planeDet v x - η₀)`; the point with
the coordinates `z` is `q + L.symm z`, and `L` preserves the orientation. -/
theorem exists_frame_chart {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (ξ₀ η₀ : ℝ) :
    ∃ (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (q : EuclideanSpace ℝ (Fin 2)),
      (∀ x, L x = !₂[a * inner ℝ v x, b * planeDet v x]) ∧
      (∀ x, L (x - q) = !₂[a * (inner ℝ v x - ξ₀), b * (planeDet v x - η₀)]) ∧
      (∀ z, inner ℝ v (q + L.symm z) = ξ₀ + z 0 / a ∧
        planeDet v (q + L.symm z) = η₀ + z 1 / b) ∧
      0 < planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) := by
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  have hn' : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by rw [← norm_sq_eq_coord]; exact hn.ne'
  have h1 : (frameMap v a b).comp (frameInv v a b) = LinearMap.id := by
    ext z i
    fin_cases i
    · simp [frameMap, frameInv, inner_eq_coord, planeDet, norm_sq_eq_coord]
      field_simp
      ring
    · simp [frameMap, frameInv, inner_eq_coord, planeDet, norm_sq_eq_coord]
      field_simp
      ring
  have h2 : (frameInv v a b).comp (frameMap v a b) = LinearMap.id := by
    ext x i
    fin_cases i
    · simp [frameMap, frameInv, inner_eq_coord, planeDet, norm_sq_eq_coord]
      field_simp
      ring
    · simp [frameMap, frameInv, inner_eq_coord, planeDet, norm_sq_eq_coord]
      field_simp
      ring
  set L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofLinearMap (frameMap v a b) (frameInv v a b) h1 h2).toContinuousLinearEquiv
    with hL
  have hLx : ∀ x, L x = !₂[a * inner ℝ v x, b * planeDet v x] := fun x => rfl
  have hLq : ∀ x, L (x - L.symm !₂[a * ξ₀, b * η₀]) =
      !₂[a * (inner ℝ v x - ξ₀), b * (planeDet v x - η₀)] := by
    intro x
    rw [map_sub, L.apply_symm_apply, hLx]
    ext i
    fin_cases i <;> simp <;> ring
  refine ⟨L, L.symm !₂[a * ξ₀, b * η₀], hLx, hLq, fun z => ?_, ?_⟩
  · have h3 := hLq (L.symm !₂[a * ξ₀, b * η₀] + L.symm z)
    rw [add_sub_cancel_left, L.apply_symm_apply] at h3
    have h4 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h3
    have h5 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4 h5
    constructor
    · rw [h4]
      field_simp
      ring
    · rw [h5]
      field_simp
      ring
  · rw [hLx, hLx]
    simp only [inner_eq_coord, planeDet]
    simp
    have h6 : 0 < a * b * (v 0 ^ 2 + v 1 ^ 2) := by
      have h7 := norm_sq_eq_coord v
      positivity
    nlinarith
