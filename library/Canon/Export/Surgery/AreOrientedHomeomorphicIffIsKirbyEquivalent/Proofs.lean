/-
Comparing surgery presentations by moves on framed links: proof.
-/
import Canon.Export.Surgery.AreOrientedHomeomorphicIffIsKirbyEquivalent.Statements
import Canon.Bridge.Proofs.Export.Surgery.PresentedHomeomorph
import Canon.Bridge.Proofs.Kirby.HandleSlide
import Canon.Bridge.Proofs.Kirby.MoveTranslation

/-!
# Comparing surgery presentations by moves on framed links: proof
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Export

/-- Kirby's theorem for manifolds homeomorphic to results of surgery.

Route: the manifolds are compared with ones presented by framed links of period one in space
(`Export.exists_presentation_iff_homeomorphPreserves`), for which the earlier theorem is
`Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`:
moves keep the manifold as moves of Fenn and Rourke, homeomorphic manifolds are diffeomorphic
(`Canon.exists_diffeomorph_of_homeomorph`), and then the links are Kirby equivalent
(`Canon.SpatialFramedLink.IsSurgeryPresentation.isKirbyEquivalent`). Moves are carried across by
`Kirby.IsMove.isKirbyEquivalent` and `Canon.SpatialFramedLink.IsKirbyMove.eqvGen_isMove`.
Departures: smooth manifolds; cut systems and words of twists replace four-manifolds. -/
theorem areOrientedHomeomorphic_iff_isKirbyEquivalent_proved
    (M M' : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    [ConnectedSpace M'.carrier] {m n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hL : ∃ N : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L N.carrier N.orientation ∧
      ∃ h : N.carrier ≃ₜ M.carrier, N.orientation.HomeomorphPreserves M.orientation h)
    (hL' : ∃ N : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L' N.carrier N.orientation ∧
      ∃ h : N.carrier ≃ₜ M'.carrier, N.orientation.HomeomorphPreserves M'.orientation h) :
    (∃ h : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation h) ↔
      Kirby.Equivalent L L' := by
  obtain ⟨F, G, P, P', hF, hG, hP, hP', h⟩ := exists_presentation_iff_homeomorphPreserves M M' hL hL'
  rw [h, hP.areOrientedHomeomorphic_iff_isKirbyEquivalent hP']
  exact (Kirby.eqvGen_iff_of_bridge (Q := @Kirby.IsMove)
    (fun _ _ h hF hG => h.isKirbyEquivalent hF hG) (fun a b h => h.eqvGen_isMove a b)
    (x := ⟨m, L⟩) (y := ⟨n, L'⟩) hF hG).symm

end Export
