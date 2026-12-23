/-
The almost complex structure of an orthonormal frame with a Reeb field is tamed.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Structure
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm

/-!
# The structure of a frame with a Reeb field

An orthonormal frame in which the Reeb field `v` is a unit field gives an almost complex structure
of the product with the line. It is tamed by the contact form.

## Main results

* `SeibergWitten.LargeField.isTamedStructure_leftMul`: the structure is tamed by the form.
-/

open Manifold Manifold3 Set SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

namespace SeibergWitten.LargeField

open EmbeddedContact

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {o : Manifold.Orientation (𝓡 3) Y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}

/-- **The structure of a frame** is tamed by the contact form. -/
theorem isTamedStructure_leftMul (hα : IsReebFrame o he α v) :
    IsTamedStructure α (leftMul he v) := by
  have h0 (x : Y) : leftMul he v x (1, 0) = (0, ∑ k, v x k • e k x) := by
    have h1 : ((he.toBasisAt (mem_univ x)).repr (0 : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ) = 0 :=
      congrArg _ (map_zero (he.toBasisAt (mem_univ x)).repr)
    rw [leftMul_apply, h1, dotProduct_zero, map_zero]
    simp only [one_mul, Pi.zero_apply, add_zero, neg_zero]
    rfl
  refine ⟨Flat.isInvariantStructure_leftMul hα, fun x => ?_, fun x w hw => ?_⟩
  · rw [h0]
    exact ⟨rfl, hα.isReebVector x⟩
  · let E : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k => e k x
    obtain ⟨c, hc, hwc⟩ : ∃ c : Fin 3 → ℝ,
        ((he.toBasisAt (mem_univ x)).repr w.2 : Fin 3 → ℝ) = c ∧ w.2 = ∑ k, c k • E k := by
      refine ⟨_, rfl, ((he.toBasisAt (mem_univ x)).sum_repr w.2).symm.trans ?_⟩
      exact Finset.sum_congr rfl fun k _ => congrArg _ (he.toBasisAt_coe (mem_univ x) k)
    have h1 : c - (v x ⬝ᵥ c) • v x ≠ 0 := fun h => hw (v x ⬝ᵥ c) <| by
      rw [h0, hwc]
      change _ = (v x ⬝ᵥ c) • ∑ k, v x k • E k
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
      exact congrArg (· • E k) (congrFun (sub_eq_zero.1 h) k)
    rw [leftMul_apply, hc]
    refine lt_of_lt_of_eq ?_ ((congrArg (fun y => Manifold.extDeriv (𝓡 3) α x ![y, _]) hwc).trans
      (hα.extDeriv_apply x c (w.1 • v x + v x ⨯₃ c))).symm
    have h2 := hα.dotProduct_self x
    have h3 : 0 < (c - (v x ⬝ᵥ c) • v x) ⬝ᵥ (c - (v x ⬝ᵥ c) • v x) := by
      refine lt_of_le_of_ne' ?_ (dotProduct_self_eq_zero.not.2 h1)
      exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
    refine h3.trans_eq ?_
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h2 ⊢
    linear_combination ((v x 0 * c 0 + v x 1 * c 1 + v x 2 * c 2) ^ 2 -
      (c 0 * c 0 + c 1 * c 1 + c 2 * c 2)) * h2

end SeibergWitten.LargeField
