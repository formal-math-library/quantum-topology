/-
Arcs of the boundary that return to a least cut surface close up along its rim.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.ArcBand
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Minimal
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Returns

/-!
# Returning arcs of least cut surfaces

An arc of the boundary with its interior off a least cut surface that is homotopic into it is
the axis of a band, and no band shortcuts a least cut surface in a manifold with incompressible
boundary, so the arc closes up with an arc of the rim to a null loop of the boundary.

## Main results

* `Manifold3.Hyperbolisation.hasReturningArcs_of_least`
-/

noncomputable section

open Set Metric Function Topology
open NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {S : Set M}

/-- **Returning arcs close up** for a least cut surface. -/
theorem hasReturningArcs_of_least (o : Manifold.Orientation (𝓡∂ 3) M) (hS : IsCutSurface S)
    (hinc : ∀ γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Canon.manifoldBoundary 3 M),
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(Canon.manifoldBoundary 3 M, M)).comp γ).Nullhomotopic → γ.Nullhomotopic)
    (hmin : ∀ U : Set M, IsCutSurface U → (IsTopCutSurface S → IsTopCutSurface U) →
      surfaceComplexity S ≤ surfaceComplexity U) :
    HasReturningArcs S (Canon.manifoldBoundary 3 M) := by
  rintro a b δ hδ hfree ha hb ⟨γ, hγ, hhom⟩
  obtain ⟨B, h0, h1, hax⟩ := Canon.exists_slabBand_of_arc hS δ hδ hfree ha hb γ hγ hhom
  exact exists_rimArc_of_homotopic_axis o hS hinc hmin δ γ hγ hhom B h0 h1 hax

end Manifold3.Hyperbolisation

end
