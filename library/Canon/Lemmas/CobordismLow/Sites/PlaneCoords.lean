import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Coordinates of the orthogonal projection onto a plane

For two independent vectors of `ℝ^N × ℝ^n` the coordinates in them of the orthogonal projection
onto their plane form a linear map which is continuous in the two vectors.  So a point with a
frame of its tangent plane has coordinates near it which involve no choice.

## Main definitions

* `CobordismLow.Sites.dotMap`: the inner product with a vector, as a linear map.
* `CobordismLow.Sites.planeCoords`: the coordinates of the projection.

## Main results

* `CobordismLow.Sites.planeCoords_combination`: they are coordinates on the plane.
* `CobordismLow.Sites.continuousAt_planeCoords`: they depend continuously on the frame.
-/

open Filter
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {N n : ℕ}

/-- The inner product with a vector of `ℝ^N × ℝ^n`. -/
def dotMap (a : (Fin N → ℝ) × (Fin n → ℝ)) : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ :=
  (∑ j, a.1 j • ContinuousLinearMap.proj j).coprod (∑ r, a.2 r • ContinuousLinearMap.proj r)

/-- The inner product is the sum of products of coordinates. -/
theorem dotMap_apply (a e : (Fin N → ℝ) × (Fin n → ℝ)) :
    dotMap a e = ∑ j, a.1 j * e.1 j + ∑ r, a.2 r * e.2 r := by
  simp [dotMap]

/-- The inner product is symmetric. -/
theorem dotMap_comm (a e : (Fin N → ℝ) × (Fin n → ℝ)) : dotMap a e = dotMap e a := by
  simp [dotMap_apply, mul_comm]

/-- The inner product of a nonzero vector with itself is positive. -/
theorem dotMap_self_pos {a : (Fin N → ℝ) × (Fin n → ℝ)} (h : a ≠ 0) : 0 < dotMap a a := by
  rw [dotMap_apply]
  have h₁ := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ mul_self_nonneg (a.1 j)
  have h₂ := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ mul_self_nonneg (a.2 r)
  by_contra hle
  refine h (Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_))
  · exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).1
      (by linarith) j (Finset.mem_univ _))
  · exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_self_nonneg _).1
      (by linarith) r (Finset.mem_univ _))

/-- The inner product depends continuously on the vector. -/
theorem continuous_dotMap : Continuous (dotMap (N := N) (n := n)) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := dotMap
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun e ↦ by
        simp [dotMap_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun (r : ℝ) a ↦ ContinuousLinearMap.ext fun e ↦ by
        simp [dotMap_apply, mul_assoc, ← Finset.mul_sum, mul_add] }

/-- The Gram determinant of two vectors. -/
def gramDet (v : Fin 2 → (Fin N → ℝ) × (Fin n → ℝ)) : ℝ :=
  dotMap (v 0) (v 0) * dotMap (v 1) (v 1) - dotMap (v 0) (v 1) ^ 2

/-- The Gram determinant of independent vectors is positive. -/
theorem gramDet_pos {v : Fin 2 → (Fin N → ℝ) × (Fin n → ℝ)} (h : LinearIndependent ℝ v) :
    0 < gramDet v := by
  have hv := h.ne_zero 0
  refine pos_of_mul_pos_right (a := dotMap (v 0) (v 0)) ?_ (dotMap_self_pos hv).le
  set w := dotMap (v 0) (v 0) • v 1 - dotMap (v 0) (v 1) • v 0 with hw
  have hw₀ : w ≠ 0 := fun e ↦ by
    have := Fintype.linearIndependent_iff.1 h
      ![-dotMap (v 0) (v 1), dotMap (v 0) (v 0)] (by
        rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          neg_smul, neg_add_eq_sub]
        exact e) 1
    exact (dotMap_self_pos hv).ne' (by simpa using this)
  have key : dotMap w w = dotMap (v 0) (v 0) * gramDet v := by
    have e : ∀ x, dotMap w x = dotMap (v 0) (v 0) * dotMap (v 1) x -
        dotMap (v 0) (v 1) * dotMap (v 0) x := fun x ↦ by
      rw [dotMap_comm, hw, map_sub, map_smul, map_smul, dotMap_comm x, dotMap_comm x]
      rfl
    rw [e, hw, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
      dotMap_comm (v 1) (v 0), gramDet]
    simp only [smul_eq_mul]
    ring
  exact key ▸ dotMap_self_pos hw₀

/-- The coordinates in two vectors of the orthogonal projection onto their plane. -/
def planeCoords (v : Fin 2 → (Fin N → ℝ) × (Fin n → ℝ)) :
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (gramDet v)⁻¹ • ContinuousLinearMap.pi
    ![dotMap (v 1) (v 1) • dotMap (v 0) - dotMap (v 0) (v 1) • dotMap (v 1),
      dotMap (v 0) (v 0) • dotMap (v 1) - dotMap (v 0) (v 1) • dotMap (v 0)]

/-- They are coordinates on the plane of two independent vectors. -/
theorem planeCoords_combination {v : Fin 2 → (Fin N → ℝ) × (Fin n → ℝ)}
    (h : LinearIndependent ℝ v) (y : Fin 2 → ℝ) : planeCoords v (∑ i, y i • v i) = y := by
  have hd := (gramDet_pos h).ne'
  funext i
  fin_cases i <;>
  · simp [planeCoords, Fin.sum_univ_two, dotMap_comm (v 1) (v 0)]
    field_simp
    rw [gramDet]
    ring

/-- They depend continuously on independent vectors. -/
theorem continuousAt_planeCoords {v : Fin 2 → (Fin N → ℝ) × (Fin n → ℝ)}
    (h : LinearIndependent ℝ v) : ContinuousAt planeCoords v := by
  have hm : ∀ i, Continuous fun w : Fin 2 → (Fin N → ℝ) × (Fin n → ℝ) ↦ dotMap (w i) :=
    fun i ↦ continuous_dotMap.comp (continuous_apply i :
      Continuous fun w : Fin 2 → (Fin N → ℝ) × (Fin n → ℝ) ↦ w i)
  have hd : ∀ i j, Continuous fun w : Fin 2 → (Fin N → ℝ) × (Fin n → ℝ) ↦
      dotMap (w i) (w j) := fun i j ↦ (hm i).clm_apply
    (continuous_apply j : Continuous fun w : Fin 2 → (Fin N → ℝ) × (Fin n → ℝ) ↦ w j)
  refine ((((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).pow 2)).continuousAt.inv₀
    (gramDet_pos h).ne').smul (Continuous.continuousAt ?_)
  refine continuous_clm_apply.2 fun e ↦ continuous_pi fun i ↦ ?_
  have he : ∀ i, Continuous fun w : Fin 2 → (Fin N → ℝ) × (Fin n → ℝ) ↦ dotMap (w i) e :=
    fun i ↦ (hm i).clm_apply continuous_const
  fin_cases i
  · exact ((hd 1 1).mul (he 0)).sub ((hd 0 1).mul (he 1))
  · exact ((hd 0 0).mul (he 1)).sub ((hd 0 1).mul (he 0))

end CobordismLow.Sites
