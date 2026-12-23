import Canon.Lemmas.CobordismLow.Sites.PlaneCoords
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Coordinates of the orthogonal projection onto a frame

For independent vectors of `ℝ^N × ℝ^n`, any number of them, the coordinates in them of the
orthogonal projection onto their span are given through the inverse of their Gram matrix: a linear
map, continuous in the vectors.  So a point with a frame of its tangent space has coordinates near
it which involve no choice.

## Main definitions

* `CobordismGeneral.Sites.dotGram`: the Gram matrix.
* `CobordismGeneral.Sites.frameCoords`: the coordinates of the projection.

## Main results

* `CobordismGeneral.Sites.frameCoords_combination`: they are coordinates on the span.
* `CobordismGeneral.Sites.continuousAt_frameCoords`: they depend continuously on the frame.
-/

open Matrix CobordismLow.Sites
open scoped Topology

noncomputable section

namespace CobordismGeneral.Sites

variable {d N n : ℕ}

/-- The Gram matrix of vectors of `ℝ^N × ℝ^n`. -/
def dotGram (v : Fin d → (Fin N → ℝ) × (Fin n → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ dotMap (v i) (v j)

/-- It is Mathlib's Gram matrix of the vectors read in the Euclidean space of both blocks. -/
theorem dotGram_eq_gram (v : Fin d → (Fin N → ℝ) × (Fin n → ℝ)) :
    dotGram v = Matrix.gram ℝ fun i ↦ WithLp.toLp 2 (Sum.elim (v i).1 (v i).2) := by
  ext i j
  simp [dotGram, dotMap_apply, PiLp.inner_apply, Fintype.sum_sum_type, mul_comm]

/-- The Gram matrix of independent vectors is invertible. -/
theorem isUnit_det_dotGram {v : Fin d → (Fin N → ℝ) × (Fin n → ℝ)}
    (h : LinearIndependent ℝ v) : IsUnit (dotGram v).det := by
  rw [dotGram_eq_gram, isUnit_iff_ne_zero, det_gram_ne_zero_iff_linearIndependent]
  exact h.map' ((LinearEquiv.sumArrowLequivProdArrow (Fin N) (Fin n) ℝ ℝ).symm ≪≫ₗ
    (WithLp.linearEquiv 2 ℝ _).symm).toLinearMap (LinearEquiv.ker _)

/-- The coordinates in vectors of the orthogonal projection onto their span. -/
def frameCoords (v : Fin d → (Fin N → ℝ) × (Fin n → ℝ)) :
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin d → ℝ) :=
  (dotGram v)⁻¹.mulVecLin.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i ↦ dotMap (v i))

/-- The coordinates are the inverse Gram matrix applied to the products. -/
theorem frameCoords_apply (v : Fin d → (Fin N → ℝ) × (Fin n → ℝ))
    (e : (Fin N → ℝ) × (Fin n → ℝ)) :
    frameCoords v e = (dotGram v)⁻¹ *ᵥ fun i ↦ dotMap (v i) e :=
  rfl

/-- They are coordinates on the span of independent vectors. -/
theorem frameCoords_combination {v : Fin d → (Fin N → ℝ) × (Fin n → ℝ)}
    (h : LinearIndependent ℝ v) (y : Fin d → ℝ) : frameCoords v (∑ i, y i • v i) = y := by
  have e : (fun i ↦ dotMap (v i) (∑ j, y j • v j)) = dotGram v *ᵥ y := funext fun i ↦ by
    simp [dotGram, mulVec, dotProduct, mul_comm]
  rw [frameCoords_apply, e, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_dotGram h), one_mulVec]

/-- Vectors with the same products, with each other and with a point, give it the same
coordinates. -/
theorem frameCoords_congr {N' n' : ℕ} {v : Fin d → (Fin N → ℝ) × (Fin n → ℝ)}
    {v' : Fin d → (Fin N' → ℝ) × (Fin n' → ℝ)} {e : (Fin N → ℝ) × (Fin n → ℝ)}
    {e' : (Fin N' → ℝ) × (Fin n' → ℝ)} (hv : ∀ i j, dotMap (v i) (v j) = dotMap (v' i) (v' j))
    (he : ∀ i, dotMap (v i) e = dotMap (v' i) e') : frameCoords v e = frameCoords v' e' := by
  simp only [frameCoords_apply, show dotGram v = dotGram v' from Matrix.ext hv, he]

/-- They depend continuously on independent vectors. -/
theorem continuousAt_frameCoords {v : Fin d → (Fin N → ℝ) × (Fin n → ℝ)}
    (h : LinearIndependent ℝ v) : ContinuousAt frameCoords v := by
  have hm : ∀ i, Continuous fun w : Fin d → (Fin N → ℝ) × (Fin n → ℝ) ↦ dotMap (w i) :=
    fun i ↦ continuous_dotMap.comp (continuous_apply i :
      Continuous fun w : Fin d → (Fin N → ℝ) × (Fin n → ℝ) ↦ w i)
  have hG : ContinuousAt (fun w : Fin d → (Fin N → ℝ) × (Fin n → ℝ) ↦ (dotGram w)⁻¹) v := by
    refine ContinuousAt.comp (g := fun G : Matrix (Fin d) (Fin d) ℝ ↦ G⁻¹)
      (continuousAt_matrix_inv _ ?_)
      (continuous_matrix fun i j ↦ (hm i).clm_apply
        (continuous_apply j : Continuous fun w : Fin d → (Fin N → ℝ) × (Fin n → ℝ) ↦ w j)
        ).continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_det_dotGram h).ne_zero
  refine continuousAt_clm_apply.2 fun e ↦ ?_
  exact (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp
    (hG.prodMk (continuous_pi fun i ↦ (hm i).clm_apply continuous_const).continuousAt)

end CobordismGeneral.Sites
