/-
Spatial framed links of integer framed links of space.
-/
import Canon.Bridge.Proofs.LMO.SurgeryExistence
import Canon.Bridge.Proofs.Surgery.CorrespondingMatrix
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy

/-!
# Framed links of space from integer framed links

An integer framed link of `ℝ³` has a framed link of period one with the same curves whose framing
numbers are its integers.

## Main result

* `Knot.IntFramedLink.exists_spatialFramedLink`: every integer framed link has a corresponding
  framed link with the same curves.
-/

open scoped Manifold ContDiff

namespace Knot.IntFramedLink

variable {k : ℕ}

/-- An integer framed link of space carries a framing whose framing numbers are its integers. -/
theorem exists_spatialFramedLink (L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ (F : Canon.SpatialFramedLink) (e : Fin k ≃ Fin F.numComponents),
      F.toLink = L.toLink.toPeriodOne ∧ L.toLink = Link.ofPeriodOne F.toLink e ∧
        ∀ i, L.framing i = F.framingNumber (e i) := by
  obtain ⟨v, hv, hn⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply
    L.toLink.toPeriodOne L.framing
  exact ⟨⟨L.toLink.toPeriodOne, v, hv⟩, Equiv.refl (Fin k), rfl,
    (Link.ofPeriodOne_toPeriodOne _).symm, fun i => (hn i).symm⟩

end Knot.IntFramedLink
