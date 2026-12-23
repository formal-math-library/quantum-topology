/-
The slope conjecture for graph knots: statement.
-/
import Canon.FurtherTheorems.GraphKnot
import Canon.Slope.SlopeConjecture

/-!
# The slope conjecture for graph knots: statement

* `FurtherTheorems.satisfiesSlopeConjecture_of_isGraphKnot`: every graph knot satisfies the slope
  conjecture (Motegi–Takata).
-/

open scoped Manifold

namespace FurtherTheorems

/-- **The slope conjecture for graph knots.**  Let `K` be a graph knot, a knot in the 3-sphere
whose exterior is a graph manifold.  Then `K` satisfies the slope conjecture: every cluster point
of the sequences `4 * δ(n) / n ^ 2` and `4 * δ*(n) / n ^ 2`, with `δ(n)` and `δ*(n)` the highest
and the lowest power of `q` in the coloured Jones polynomial of colour `n`, is a boundary slope of
`K`.

Catalogue: qt-thm-w-part-slope-conjecture-1 -/
theorem satisfiesSlopeConjecture_of_isGraphKnot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : IsGraphKnot K) : Knot.SatisfiesSlopeConjecture K := sorry

end FurtherTheorems
