/-
Stabilisers beside the top surface have infinite index.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.TopEnds
import Canon.Bridge.Proofs.Manifold3.TopSurface.Core
import Canon.Bridge.Proofs.Manifold3.TopSurface.Nonseparating

/-!
# No product beside the top surface

Cut a manifold without spheres in the boundary along the surface of a class that is not fibred, of
negative Euler characteristic.  The surface does not separate, so what is left is connected, and if
the group of a lifted surface had finite index in that of a lifted piece beside it, both copies of
the surface would carry the group of the cut manifold, which they do not.

## Main results

* `NormalSurfaces.Haken.Hierarchy.IsTopCutSurface.relIndex_stabilizer_eq_zero`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **No product beside the top surface.**  The stabiliser of a lift of the surface has infinite
index in the stabiliser of a lifted piece beside it. -/
theorem IsTopCutSurface.relIndex_stabilizer_eq_zero {S : Set M} (hS : IsTopCutSurface S)
    (D : CutFrame S) (hor : IsOrientableManifold 3 M)
    (hP : TopManifold.IsProperSubmanifold 3 2 S) {χ : ℤ} (hχ : χ < 0) (hχS : HasEulerChar S χ)
    (hsph : ∀ x ∈ TopManifold.boundary 3 M,
      IsEmpty (connectedComponentIn (TopManifold.boundary 3 M) x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {W : Type} [TopologicalSpace W] {p : W → M} (hp : IsUniversalCover p) {e v : W}
    (hv : p v ∉ S)
    (hmeet : (closure (connectedComponentIn (p ⁻¹' Sᶜ) v) ∩
      connectedComponentIn (p ⁻¹' S) e).Nonempty) :
    (stabilizer (deckTransformations p) (connectedComponentIn (p ⁻¹' S) e)).relIndex
      (stabilizer (deckTransformations p) (connectedComponentIn (p ⁻¹' Sᶜ) v)) = 0 := by
  by_contra hrel
  have hS' := hS
  obtain ⟨hsm, hinj, hc, hb, f, ⟨θ, hθ, hθf⟩, hno, -⟩ := hS'
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hor.1.secondCountable
  have : LocallyPathConnectedSpace W := hp.isCoveringMap.locallyPathConnectedSpace
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)
  obtain ⟨C, hC⟩ := hsm.isTwoSided.exists_twoSidedCut hsm.1.isCompact
  obtain ⟨q, A, B, hq, -⟩ := Manifold3.exists_isSplitting_cutCore hP D
  subst hC
  have hX' := Manifold3.isTopologicalManifold_cutCore hsm D
  have : CompactSpace D.cutCore := isCompact_iff_compactSpace.1
    D.isClosed_cutCore.isCompact
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hc
  have : LocallyPathConnectedSpace C.surface := C.locallyPathConnectedSpace_surface
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hSc : IsPathConnected C.surface := isPathConnected_iff_pathConnectedSpace.2
    (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
  have : PreconnectedSpace D.cutCore := hq.preconnectedSpace_of_compl hX' <|
    C.isPreconnected_compl hloc hSc f hθ hθf fun L => by
      by_contra! hL
      exact hno ⟨L, L.continuous.continuousOn, fun x _ => hL x⟩
  have : Nonempty D.cutCore := ⟨(hq.surjective hc.nonempty.choose).choose⟩
  have : ConnectedSpace D.cutCore := ⟨‹_›⟩
  obtain ⟨hA, hB⟩ := hq.surjective_sides_of_relIndex_ne_zero
    (TopManifold.IsTopologicalManifold.ofOther hsm.isTopologicalManifoldWithBoundary) hp
    (TopManifold.IsTopologicalManifold.ofOther hor.1) hX'
    (Manifold3.isOrientableManifold_cutCore hor hsm D) hc
    (by rwa [TopManifold.boundary_eq_other_of_chartedSpace]) hinj hχ hχS hsph hv hmeet hrel
  exact hS.false_of_ends rfl hq hA hB

end NormalSurfaces.Haken.Hierarchy

end
