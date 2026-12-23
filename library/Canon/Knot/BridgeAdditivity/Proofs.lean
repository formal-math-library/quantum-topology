import Canon.Knot.BridgeAdditivity.Statements
import Canon.Bridge.Proofs.Knot.BridgeNumber
import Canon.Bridge.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Knot.BridgeNumber.Proofs

/-!
# Proof of the additivity of the bridge number

A connected sum is, after passing to period one, a plane sum. Schubert's theorem for those sums
gives the statement.
-/

noncomputable section

open scoped Manifold

namespace Knot

/-- Schubert's theorem on the bridge number.
Route: Schubert's theorem is proved for knots of period one
(`Canon.bridgeNumber_connectedSum_proved`) and carried over by
`Knot.IsConnectedSum.toPeriodOneKnot` and `Knot.Link.bridgeNumber_toPeriodOneKnot`.  One bound is
the splicing of two presentations (`Canon.Knot.IsConnectedSum.bridgeNumber_add_one_le`), the other
is an induction on the critical points of the height on a decomposing sphere
(`Canon.Knot.IsConnectedSum.add_le_bridgeNumber_add_one`).  The two lemmas that remove inessential
saddles are `Canon.BridgeSphere.exists_outer` and `Canon.BridgeSphere.exists_fewer_of_free`, the one
on nested saddles is `Canon.BridgeSphere.IsZigzag.exists_exchange`.  Departures: a sphere meeting
the knot twice stands for the companion torus of Schubert's argument, the levels of the height are
spheres about a point, and the inequality for satellites is not used. -/
theorem bridgeNumber_add_one_of_isConnectedSum_proved
    (K₁ K₂ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsConnectedSum K₁ K₂ K) :
    bridgeNumber K + 1 = bridgeNumber K₁ + bridgeNumber K₂ := by
  rw [← Link.bridgeNumber_toPeriodOneKnot K, ← Link.bridgeNumber_toPeriodOneKnot K₁,
    ← Link.bridgeNumber_toPeriodOneKnot K₂]
  exact Canon.bridgeNumber_connectedSum_proved _ _ _ h.toPeriodOneKnot

end Knot
