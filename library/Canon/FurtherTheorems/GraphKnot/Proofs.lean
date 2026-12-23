/-
The slope conjecture for graph knots.
-/
import Canon.FurtherTheorems.GraphKnot.Proofs.Induction
import Canon.FurtherTheorems.GraphKnot.Proofs.OpenTori
import Canon.FurtherTheorems.GraphKnot.Statements

/-!
# The slope conjecture for graph knots

Graph knots are obtained from the unknot by cabling and connected sums, and both operations keep
the Jones slopes of a knot boundary slopes.
-/

open scoped Manifold

namespace FurtherTheorems

/-- Every graph knot satisfies the slope conjecture.

Route: the proof of Motegi and Takata in Section 4.  Their class of knots in Proposition 4.2 is
`HasIntegralJonesSlopes`.  It is closed under connected sums
(`HasIntegralJonesSlopes.connectedSum`, with Theorem 1.2 as
`Slope.slope_conjecture_connectedSum_proved`) and under cabling (`HasIntegralJonesSlopes.cable`,
with the results of Kalfagianni and Tran as `Knot.IsCable.satisfiesSlopeConjecture_of_transfer` and
`Knot.IsCable.exists_maxQDegree`, and Lemma 3.2 as `Knot.IsCable.isBoundarySlope_of_ne`).
Departures: condition (2) of Definition 4.1 is not needed; torus knots are treated as cables of the
trivial knot, so that Garoufalidis's formula for them is not used
(`GraphKnot.hasIntegralJonesSlopes_of_nonempty_seifertFibration`); in place of Gordon's Corollary
4.2 the piece next to the knot is split off, by induction on the number of tori
(`GraphKnot.IsTorusCut.hasIntegralJonesSlopes`), and there the companions and summands are known
through their complements only, which is enough by the theorem of Gordon and Luecke
(`StandardForms.KnotEncodings.smoothAmbientIsotopic_of_homeomorph_compl`). -/
theorem satisfiesSlopeConjecture_of_isGraphKnot_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : IsGraphKnot K) : Knot.SatisfiesSlopeConjecture K := by
  obtain ⟨n, e, he⟩ := GraphKnot.exists_isTorusCut_of_isGraphKnot hK
  exact he.hasIntegralJonesSlopes.satisfiesSlopeConjecture

end FurtherTheorems
