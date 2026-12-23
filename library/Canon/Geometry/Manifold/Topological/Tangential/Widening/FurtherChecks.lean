import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

namespace TopMfld.TangentialChecks

open Manifold Set

/-- The boundary witness: `0 = ⊥` is a boundary point of `[0, 1]` (modelled on `𝓡∂ 1`), its
fibre of Mathlib's tangent bundle has rank `1`, and it is not contained in the half-space of
the model: it holds a vector `v` inside the half-space `range (𝓡∂ 1)` whose negative lies
outside it, and both `⟨0, v⟩` and `⟨0, -v⟩` are points of `TangentBundle (𝓡∂ 1) [0, 1]`.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Freed, Bordism: old and new, Remark 1.10 and (1.11) (vectors pointing into and out of `X` at
a boundary point); Cohen, Bundles, Manifolds, and Homotopy, Definition 3.8; Michor, Topics in
Differential Geometry, 10.8.
Catalogue: ht-def-tangent-bundle-2. -/
theorem tangentBundle_Icc_bot_fibre_not_halfSpace :
    (𝓡∂ 1).IsBoundaryPoint (⊥ : Icc (0 : ℝ) 1) ∧
    Module.finrank ℝ (TangentSpace (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1)) = 1 ∧
    ∃ v : TangentSpace (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1),
      (⟨⊥, v⟩ : TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1)).2 ∈ range (𝓡∂ 1) ∧
      (⟨⊥, -v⟩ : TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1)).2 ∉ range (𝓡∂ 1) := by
  refine ⟨Icc_isBoundaryPoint_bot, finrank_euclideanSpace_fin,
    EuclideanSpace.single 0 1, ?_, ?_⟩
  · rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ (PiLp.single 2 (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0
    rw [PiLp.single_apply, if_pos rfl]
    exact zero_le_one
  · rw [range_modelWithCornersEuclideanHalfSpace]
    show ¬ (0 : ℝ) ≤ (-PiLp.single 2 (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0
    rw [PiLp.neg_apply, PiLp.single_apply, if_pos rfl]
    norm_num

end TopMfld.TangentialChecks
