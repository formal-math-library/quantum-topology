import Canon.MarkedSurface.TaggedArc.Associated.Proofs

/-!
# The ideal triangulation associated with a tagged triangulation

A labelled tagged triangulation of a bordered surface has exactly one associated family of
ordinary arcs, and this family is an ideal triangulation. So it has exactly one signed adjacency
matrix.

## Main results

* `Checks.existsUnique_isAssociatedIdealTriangulation`: there is one such family.
* `Checks.existsUnique_isTaggedSignedAdjacencyMatrix`: there is one such matrix.
-/

open Set Function MarkedSurface
open scoped Manifold ContDiff

namespace Checks

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}

/-- **The ideal triangulation of a tagged triangulation.** On a bordered surface exactly one
labelled family of ordinary arcs is associated with a labelled tagged triangulation. Its arcs are
distinct and form an ideal triangulation. -/
theorem existsUnique_isAssociatedIdealTriangulation (h : IsBordered o M) {ι : Type*}
    {T : ι → TaggedArc (𝓡∂ 2) M} (hinj : Injective T) (hT : IsTaggedTriangulation (range T)) :
    (∃! T₀, IsAssociatedIdealTriangulation T T₀) ∧
      ∀ T₀, IsAssociatedIdealTriangulation T T₀ →
        Injective T₀ ∧ IsIdealTriangulation (range T₀) := by
  obtain ⟨G, C, _, _, _, E, _, _, _, pr, cusp, κ, L, hL⟩ := h.exists_isPositiveLift
  have := L.isFareyAction
  obtain ⟨-, A, hA, hi, ht, hu⟩ := hL.exists_associated (h.hasEnoughEdges L) hinj hT
  exact ⟨⟨A, hA, hu⟩, fun T₀ h₀ => hu T₀ h₀ ▸ ⟨hi, ht⟩⟩

/-- **The signed adjacency matrix of a tagged triangulation.** On a bordered surface a labelled
tagged triangulation has exactly one signed adjacency matrix. -/
theorem existsUnique_isTaggedSignedAdjacencyMatrix (h : IsBordered o M) {ι : Type*}
    [DecidableEq ι] {T : ι → TaggedArc (𝓡∂ 2) M} (hinj : Injective T)
    (hT : IsTaggedTriangulation (range T)) : ∃! B, IsTaggedSignedAdjacencyMatrix o T B := by
  obtain ⟨G, C, _, _, _, E, _, _, _, pr, cusp, κ, L, hL⟩ := h.exists_isPositiveLift
  have := L.isFareyAction
  obtain ⟨hfin, A, hA, hi, ht, hu⟩ := hL.exists_associated (h.hasEnoughEdges L) hinj hT
  obtain ⟨B, hB, hB'⟩ := hL.existsUnique_isSignedAdjacencyMatrix hi ht
  exact ⟨B, ⟨A, hA, hB⟩, fun B₁ ⟨A₁, hA₁, hB₁⟩ => hB' B₁ (hu A₁ hA₁ ▸ hB₁)⟩

end Checks
