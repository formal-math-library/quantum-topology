/-
Orientability of a differentiable structure from that of the topological manifold.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.NormalSurfaces.TorusFamily.OrientableInterior
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold

/-!
# Orientability of a differentiable 3-manifold with boundary

## Main results

* `Bridge.isOrientableB_halfSpace_of_isOrientableManifold`
-/

noncomputable section

open Set Function Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Bridge

/-- A manifold with boundary that is orientable as a topological manifold is orientable in each
of its differentiable structures. -/
theorem isOrientableB_halfSpace_of_isOrientableManifold {M : Type} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 M] (h : Canon.IsOrientableManifold 3 M) :
    Manifold.IsOrientableB (𝓡∂ 3) M := by
  let U : Opens M := ⟨Canon.manifoldInterior 3 M, Canon.isOpen_manifoldInterior⟩
  have hU : ∀ z, (𝓡∂ 3).IsInteriorPoint z → z ∈ U := fun z hz => by
    show z ∈ Canon.manifoldInterior 3 M
    rw [TopManifold.other_manifoldInterior_eq_modelInterior]
    exact hz
  refine NormalSurfaces.TorusFamily.isOrientableB_of_forall_isInteriorPoint_mem hU ?_
  rcases isEmpty_or_nonempty U with hE | hN
  · exact ⟨⟨fun x => hE.elim x, fun x => hE.elim x⟩⟩
  have : BoundarylessManifold (𝓡∂ 3) U := ⟨fun z => by
    have hz : (z : M) ∈ (𝓡∂ 3).interior M := by
      rw [← TopManifold.other_manifoldInterior_eq_modelInterior]
      exact z.2
    exact (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph _ z).2 (by
      obtain ⟨e, he⟩ :=
        (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3) (z : M)).1 hz
      exact ⟨(U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans e,
        mem_univ _, he⟩)⟩
  rw [Manifold.isOrientableB_iff_nonempty_orientation, finrank_euclideanSpace_fin]
  exact Export.nonempty_orientation_of_isOrientableManifold
    (h.of_isOpenEmbedding U.isOpen.isOpenEmbedding_subtypeVal)

end Bridge
