/-
The value of τ on torus knots, proved.
-/
import Canon.KnotFloer.Tau.Proofs.OfTriangles
import Canon.KnotFloer.Tau.Statements
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles

/-!
# The value of τ on torus knots, proved

## Main results

* `KnotFloer.isTau_torusKnot_proved`
-/

namespace KnotFloer

open scoped Manifold
open Metric

/-- `2 τ(T(p, q)) = (p - 1) (q - 1)`.

Route: Ozsváth and Szabó read the value off the Alexander polynomial, since a surgery on the torus
knot is a lens space; the cited page has it from the theorem of Livingston and Rudolph that `τ` of a
positive knot is its genus.  Departure: neither is used.  It is computed on grid diagrams of the
torus braid,
`GridConcordance.exists_isGridTau_torusKnot`, with the lower bound
`Grid.exists_le_hasHatCycle_torusKnot` and the upper bound by inserted letters
`Grid.Diagram.hasHatCycle_of_sublist`.  Grid diagrams compute `τ` by
`KnotFloer.forall_exists_isHatTau_and_isTau_iff_of_triangles` and the theorem on triangles
(`FloerAnalysis.MultiAnalyticData.holdsForGenericPaths_triangleFacts`). -/
theorem isTau_torusKnot_proved (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (h : Int.gcd p q = 1) :
    (∃! m : ℤ, IsTau (Knot.torusKnot p q h) m) ∧
      ∀ m : ℤ, IsTau (Knot.torusKnot p q h) m → 2 * m = (p - 1) * (q - 1) :=
  isTau_torusKnot_of_triangles (fun _ Δ _ => Δ.holdsForGenericPaths_triangleFacts) p q hp hq h

end KnotFloer
