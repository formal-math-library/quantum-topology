import Canon.Bridge.Proofs.BHMV.PairExistence
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Export.TQFT.ExistsPairValue.Statements

/-!
# Values of the Kauffman bracket invariant of banded links: proof
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- A framed link in a closed connected oriented 3-manifold has a value of the invariant.

Route: `WRT.exists_isPairValue`, at the manifold read in the older part of the library. Its surgery
presentation of manifold and link is `Canon.ClosedOrientedManifold.exists_isLinkPresentedBy`, and
`WRT.exists_isPairDiagram_of_linkClass` draws it as a framed diagram, isotopic bands being carried
to each other by diffeomorphisms. No departure: existence holds at every unit and every level. -/
theorem closedOrientedManifold_exists_isPairValue_proved (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (L : Skein.FramedLink (𝓡 3) M.carrier) :
    ∃ x : ℂ, WRT.IsPairValue p A M.carrier M.orientation L x :=
  WRT.exists_isPairValue M.toOther p A L

end Export

end
