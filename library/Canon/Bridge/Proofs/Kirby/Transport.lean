import Canon.Bridge.Proofs.Surgery.Gluing
import Canon.Bridge.Proofs.Surgery.Presentation
import Canon.Bridge.Proofs.Surgery.Sphere
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans

/-!
# Presented manifolds as results of surgery on manifolds over the half-space

A closed oriented manifold over the half-space that is orientation-preservingly homeomorphic to
a manifold presented by integral surgery is orientation-preservingly diffeomorphic to it, so it
is itself the result of surgery on a framed link of the sphere.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- A manifold homeomorphic, with orientation, to the result of integral surgery on a link of
period one is the result of surgery on that link read in period `2π` in the sphere. -/
theorem isSurgery_of_areOrientedHomeomorphic {n : ℕ} {L : Canon.Link}
    {f : Fin L.numComponents → ℤ} {N : Canon.ClosedOrientedManifold 3}
    (hN : L.IsIntegralSurgery f N.orientation) (e : Fin n ≃ Fin L.numComponents)
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M)
    (h : Canon.AreOrientedHomeomorphic (Manifold.OverEuclidean.orientation 3 o).toOther
      N.orientation) :
    IsSurgery ⟨(Knot.Link.ofPeriodOne L e).toSphere, fun i => f (e i)⟩ M o := by
  obtain ⟨g, hg⟩ := h.symm
  have : ConnectedSpace N.carrier := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ g hg
  refine IsSurgery.of_overEuclidean
    ((isSurgery_of_isIntegralSurgery hN e).of_diffeomorphic ⟨Φ, ?_⟩)
  exact (Manifold.Orientation.preserves_toOther_iff _ _ Φ).1 hΦ

end Kirby
