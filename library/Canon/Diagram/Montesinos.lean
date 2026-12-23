/-
Closed rows of rational tangle diagrams, and pretzel link diagrams.
-/
import Canon.Diagram.TangleSum

/-!
# Closed rows of rational tangles and pretzel link diagrams

Diagrams of rational tangles are placed in a row by the sum of tangle diagrams
(`Diagram.tangleSum`), and the row is closed up by the numerator closure.  A pretzel link diagram
is such a closed row in which every tangle is a vertical band of crossings; the diagrams of
Montesinos links are closed rows that end with a horizontal band.

## Main definitions

* `Diagram.closedRow`: the numerator closure of the row of the rational tangle diagrams of a list
  of continued fractions.
* `Diagram.pretzel`: the pretzel link diagram of a list of integers.
-/

namespace Diagram

/-- The closed row of the rational tangles of a list of continued fractions: the numerator
closure of the sum `T₁ + ⋯ + Tₙ` of the diagrams of these tangles, placed in a row from left to
right.  Each tangle is given by a continued fraction as in `Diagram.rationalTangle`.  The sum of
no tangles is the diagram of two arcs joining the top ends and the bottom ends, so the empty
list gives two circles. -/
def closedRow (a : List (List ℤ)) : PD :=
  numerator ((a.map rationalTangle).foldr tangleSum zeroTangle)

/-- The pretzel link diagram `P(q₁, …, qₙ)` of a list of integers: the closed row whose `i`-th
tangle is a vertical band of `|qᵢ|` crossings, the rational tangle of the continued fraction
`[0, qᵢ] = 1/qᵢ`.  In the band of `qᵢ` the overcrossing strands have positive slope if `qᵢ > 0`
and negative slope if `qᵢ < 0`.

See more: standard textbooks
Convention: with this sign `P(-1, -1, -1)` is a diagram of the right-handed trefoil, `P(1, 1, 1)` of the left-handed trefoil, and `P(-2, 3, 7)` is A-adequate; each band is vertical, an entry `0` giving two vertical arcs without crossings; the empty list gives two circles. -/
def pretzel (q : List ℤ) : PD := closedRow (q.map fun k => [0, k])

end Diagram
