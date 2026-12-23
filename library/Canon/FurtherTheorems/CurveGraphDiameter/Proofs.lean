/-
The infinite diameter of the curve graph: proof.
-/
import Canon.FurtherTheorems.CurveGraphDiameter.Proofs.General
import Canon.FurtherTheorems.CurveGraphDiameter.Proofs.Sporadic
import Canon.FurtherTheorems.CurveGraphDiameter.Statements

/-!
# The infinite diameter of the curve graph: proof

* `FurtherTheorems.CurveGraphDiameter.exists_lt_dist_curveGraph_proved`
-/

open Surface

namespace FurtherTheorems.CurveGraphDiameter

/-- The curve graph has infinite diameter.

Route: for `5 ≤ 3 * g + n` the corollary that Masur and Minsky draw from their positive translation
distance of pseudo-Anosov classes, which is
`Surface.isLoxodromic_curveGraphAction_of_isPseudoAnosovClass_proved`.  They take Thurston's
existence of pseudo-Anosov maps as known; here it is `exists_isPseudoAnosovMap_standard`.  Departure
from Thurston, who composes twists about filling curves: a linear Anosov map of the torus with many
fixed points descends to the pillowcase (`exists_pillowcase_stretch`) and lifts to the double
covering of the sphere branched at some of them (`Surface.BirmanHilden.exists_lift`), and the local
lifts to the plane are the coordinates of the foliations
(`IsHalfTranslationCover.isPseudoAnosovMap`).  Connectedness is
`Surface.curveGraph_isSlimHyperbolic_proved`.

For the tori with at most one puncture and the sphere with four punctures the curves have slopes,
and the graph lies over the Farey graph, in which a hyperbolic matrix moves the vertices arbitrarily
far (`exists_lt_dist_sporadicCurveGraph`). -/
theorem exists_lt_dist_curveGraph_proved {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] (ι : S → Sbar) (g n : ℕ) (hS : IsPuncturedSurface ι g n) :
    (5 ≤ 3 * g + n → (curveGraph S).Connected ∧
      ∀ N : ℕ, ∃ a b : EssentialCurveClass S, N < (curveGraph S).dist a b) ∧
    (g = 1 ∧ n ≤ 1 ∨ g = 0 ∧ n = 4 → (sporadicCurveGraph S).Connected ∧
      ∀ N : ℕ, ∃ a b : EssentialCurveClass S, N < (sporadicCurveGraph S).dist a b) :=
  ⟨exists_lt_dist_curveGraph_of_le hS, exists_lt_dist_sporadicCurveGraph hS⟩

end FurtherTheorems.CurveGraphDiameter
