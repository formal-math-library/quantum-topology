/-
Comparing surgery presentations by moves on framed links: proof.
-/
import Canon.Export.Surgery.AreOrientedHomeomorphicIffIsFennRourkeEquivalent.Statements
import Canon.Bridge.Proofs.Export.Surgery.PresentedHomeomorph
import Canon.Bridge.Proofs.Kirby.FennRourke

/-!
# Comparing surgery presentations by moves on framed links: proof
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Export

/-- The theorem of Fenn and Rourke for manifolds homeomorphic to results of surgery.

Route: the manifolds are compared with ones presented by framed links of period one in space
(`Export.exists_presentation_iff_homeomorphPreserves`), for which the earlier theorem is
`Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isFennRourkeEquivalent`:
a move of Fenn and Rourke keeps the manifold, and homeomorphic manifolds have Kirby equivalent
links, whose moves are chains of these moves
(`Canon.SpatialFramedLink.IsKirbyEquivalent.isFennRourkeEquivalent`). Moves are carried across by
`Kirby.IsFennRourkeMove.isFennRourkeEquivalent_ofPeriodOne` and
`Kirby.eqvGen_of_spatial_isFennRourkeMove`. Departures: smooth manifolds. -/
theorem areOrientedHomeomorphic_iff_isFennRourkeEquivalent_proved
    (M M' : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    [ConnectedSpace M'.carrier] {m n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hL : ∃ N : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L N.carrier N.orientation ∧
      ∃ h : N.carrier ≃ₜ M.carrier, N.orientation.HomeomorphPreserves M.orientation h)
    (hL' : ∃ N : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L' N.carrier N.orientation ∧
      ∃ h : N.carrier ≃ₜ M'.carrier, N.orientation.HomeomorphPreserves M'.orientation h) :
    (∃ h : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation h) ↔
      Kirby.FennRourkeEquivalent L L' := by
  obtain ⟨F, G, P, P', hF, hG, hP, hP', h⟩ := exists_presentation_iff_homeomorphPreserves M M' hL hL'
  rw [h, hP.areOrientedHomeomorphic_iff_isFennRourkeEquivalent hP',
    Kirby.fennRourkeEquivalent_iff_eqvGen]
  exact (Kirby.eqvGen_iff_of_bridge (Q := @Kirby.IsFennRourkeMove)
    (fun a b h hF hG => h.isFennRourkeEquivalent_ofPeriodOne a b hF hG)
    (fun a b h => Kirby.eqvGen_of_spatial_isFennRourkeMove a b h)
    (x := ⟨m, L⟩) (y := ⟨n, L'⟩) hF hG).symm

end Export
