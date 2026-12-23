import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Montesinos.BridgeLower
import Canon.Bridge.Proofs.Montesinos.BridgeUpper
import Canon.Bridge.Proofs.Montesinos.Classification.Positive
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkSmoothDiagrams
import Canon.Bridge.Proofs.Montesinos.RowCode
import Canon.Bridge.Proofs.Montesinos.Small.Classification
import Canon.Knot.MontesinosClassification.Statements
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Knot.MontesinosClassification.Proofs.Isotopic

/-!
# The proof of `Knot.IsMontesinosLink.linkBridgeNumber_eq_length_proved`

## Main results

* `Knot.IsMontesinosLink.linkBridgeNumber_eq_length_proved`
-/

open scoped Manifold

namespace Knot

open Canon.UnorientedWord

attribute [local instance 10000] chartedSpaceSelf in
/-- **Boileau–Zieschang.**

Route: the closed row is redrawn as a word with `k` maxima, which a Morse link realises
(`Knot.IsMontesinosLink.exists_isMorse_encard_eq_length`).  The lower bound is
`Knot.IsMontesinosLink.length_le_of_isotopicB`, by meridians: in a position with `b` maxima `b`
meridians generate the group of the link (`Knot.Link.exists_represents_generators`), which maps onto
the Coxeter group of a `k`-gon as the closed row has a colouring by reflections
(`Diagram.exists_montesinosEndSlots`, `Knot.MontesinosBridge.exists_dual_reflections`), and fewer
than `k` conjugates of reflections do not generate that group
(`Knot.MontesinosBridge.card_le_card_of_conjugates`). -/
theorem IsMontesinosLink.linkBridgeNumber_eq_length_proved {n : ℕ} {e : ℤ} {r : List ℚ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : IsMontesinosLink e r L.toSphere) (hr : 3 ≤ r.length) :
    linkBridgeNumber L = r.length := by
  obtain ⟨L', hiso, hM, hc⟩ := hL.exists_isMorse_encard_eq_length (by omega)
  exact hL.linkBridgeNumber_eq_length_of_exists hr ⟨L', hiso, hM, hc.le⟩

end Knot
