import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.Surgery.Gluing
import Canon.Bridge.Proofs.Surgery.Presentation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence

/-!
# Presented manifolds as results of surgery

A framed link of space and an integer framed link with the same curves and its framing numbers
have a common result of surgery.

## Main results

* `Kirby.exists_isSurgeryPresentation_and_isSurgery`: a common result of the two surgeries.
* `Kirby.IsSurgery.exists_isSurgeryPresentation_toSphere`: a result of surgery is presented up to an
  orientation-preserving homeomorphism.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Kirby

variable {k : ℕ} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
  {F : Canon.SpatialFramedLink} {e : Fin k ≃ Fin F.numComponents}

/-- Every corresponding framed link has a result of surgery that it also presents. -/
theorem exists_isSurgeryPresentation_and_isSurgery
    (hl : L.toLink = Knot.Link.ofPeriodOne F.toLink e)
    (hf : ∀ i, L.framing i = F.framingNumber (e i)) :
    ∃ N : Canon.ClosedOrientedManifold 3, F.IsSurgeryPresentation N.orientation ∧
      IsSurgery L.toSphere N.carrier (Manifold.Orientation.ofOther N.orientation) := by
  obtain ⟨τ, hτ⟩ := F.exists_hasTubeFramings
  obtain ⟨N, ψ, σ, g⟩ := hτ.1.exists_isSurgeryGluing
  refine ⟨N, ⟨F, Canon.SpatialFramedLink.isIsotopicUnoriented_refl F, τ, ψ, σ, hτ, g⟩, ?_⟩
  have h := isSurgery_of_isIntegralSurgery (L := F.toLink) ⟨τ, ψ, σ, hτ, g⟩ e
  have hL : L.toSphere = ⟨(Knot.Link.ofPeriodOne F.toLink e).toSphere,
      fun i => F.framingNumber (e i)⟩ := by
    rw [Knot.IntFramedLink.toSphere, hl, funext hf]
  rw [hL]
  exact h

/-- A result of surgery on an integer framed link is orientation-preservingly homeomorphic to a
manifold presented by a corresponding framed link. -/
theorem IsSurgery.exists_isSurgeryPresentation_toSphere {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    (h : IsSurgery L.toSphere M o) (hl : L.toLink = Knot.Link.ofPeriodOne F.toLink e)
    (hf : ∀ i, L.framing i = F.framingNumber (e i)) :
    ∃ N : Canon.ClosedOrientedManifold 3, F.IsSurgeryPresentation N.orientation ∧
      Canon.AreOrientedHomeomorphic N.orientation o.toOther := by
  obtain ⟨N, hN, hS⟩ := exists_isSurgeryPresentation_and_isSurgery hl hf
  exact ⟨N, hN, hS.areOrientedHomeomorphic h⟩

end Kirby

end
