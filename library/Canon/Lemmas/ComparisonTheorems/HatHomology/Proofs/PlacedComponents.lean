/-
Lemmas only: the basepoints of a placed diagram off the upper circles.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced

/-!
# Basepoints joined to further points

On a diagram placed for a knot the shadows of the arcs on the upper side join every basepoint to one
of the further points, off the upper circles.

## Main results

* `ComparisonTheorems.HatHomology.exists_mem_component_of_isArcPlaced`.
-/

open Set
open scoped Manifold ContDiff

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP

/-- Every basepoint of a placed diagram is joined to a further point off the upper circles. -/
theorem exists_mem_component_of_isArcPlaced {M : Canon.ClosedOrientedManifold 3}
    {D : PointedDiagram} {z : Set D.Surface} {K : Circle → M.carrier} {U : Set M.carrier}
    {e : D.Surface → M.carrier} (h : IsArcPlaced D z K U e) (i : Fin D.k) :
    ∃ x ∈ z, x ∈ connectedComponentIn (⋃ j, range (D.upper j))ᶜ (D.w i) := by
  obtain ⟨θ, θ', -, ⟨x, hx, hxe⟩, hw, -, σ, G, hσ, -, hav, hG, hends, -⟩ := h.upper_arc i
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hσ0 : σ 0 = D.w i := h.isEmbedding.injective
    ((hG 0 h0).1.symm.trans ((hends 0 h0).1.trans hw))
  have hσ1 : σ 1 = x := h.isEmbedding.injective
    ((hG 1 h1).1.symm.trans ((hends 0 h0).2.trans hxe.symm))
  refine ⟨x, hx, ?_⟩
  rw [← hσ0, ← hσ1]
  refine (isPreconnected_Icc.image σ hσ).subset_connectedComponentIn (mem_image_of_mem σ h0) ?_
    (mem_image_of_mem σ h1)
  rintro _ ⟨s, hs, rfl⟩
  exact hav s hs

end ComparisonTheorems.HatHomology
