import Canon.Bridge.Proofs.Export.Surgery.RokhlinPresentation
import Canon.Export.Surgery.ExistsIsRokhlinInvariant.Statements

/-!
# Existence of the Rokhlin invariant: proof
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Export

/-- An oriented integral homology sphere has a Rokhlin invariant, read on an even unimodular
surgery presentation.

Route: `Export.exists_isRokhlinInvariantMod2_evenPresentation`. There
`Canon.ClosedOrientedManifold.exists_isRokhlinInvariant` gives a framed link with even unimodular
linking matrix of signature `8 * k` on which surgery is the manifold; it is carried to the sphere
by `Kirby.isSurgery_of_isIntegralSurgery`, with the same matrix
(`Knot.IntFramedLink.linkingMatrix_toSphere_ofPeriodOne`) and the same signature
(`Export.signature_map_intCast_eq_integralFormSignature`). That the class of `k` is the invariant
read on spin fillings is the congruence of the Casson invariant with both
(`Canon.IsCassonInvariant.intCast_eq_rokhlin`, `Casson.isRokhlinInvariantMod2_iff_of_agree`).
Departures: Rokhlin's theorem is not quoted; a Casson invariant, which exists by
`Canon.existsUnique_cassonInvariant_proved`, compares the two readings. -/
theorem exists_isRokhlinInvariant_proved (M : BordismB.ClosedOrientedManifold 3)
    (hM : M.IsIntegralHomologySphere) :
    ∃ μ : ZMod 2, Manifold3.IsRokhlinInvariantMod2 M.orientation μ ∧
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (k : ℤ),
        Kirby.IsSurgery L M.carrier M.orientation ∧ (∀ i, Even (L.framing i)) ∧
          IsUnit (L.toLink.linkingMatrix L.framing).det ∧
          ((L.toLink.linkingMatrix L.framing).map fun a : ℤ => (a : ℝ)).signature = 8 * k ∧
          μ = (k : ZMod 2) :=
  exists_isRokhlinInvariantMod2_evenPresentation M hM

end Export

end
