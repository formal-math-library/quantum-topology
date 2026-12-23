/-
Double twist knots and links `J(k, l)` and twist knots in the 3-sphere.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Rational

/-!
# Double twist knots and twist knots

A double twist knot or link has a diagram made of two bands of half twists placed at right
angles: the two bands of the 2-bridge diagram of a continued fraction with two entries.  A twist
knot is a double twist knot one of whose bands is a clasp, that is, a band of two half twists, and
whose other band is made of full twists.

## Main definitions

* `Knot.doubleTwistDiagram k l`: the diagram of `J(k, l)`, with `k` half twists in one band and
  `l` half twists in the other; positive numbers count right-handed half twists.
* `Knot.IsDoubleTwist k l K`: the knot or link `K` in the 3-sphere is the double twist knot or
  link `J(k, l)`.
* `Knot.twistKnotDiagram p`: the diagram of the twist knot `K_p`, a clasp and `p` full twists.
* `Knot.IsTwistKnot p K`: the knot `K` in the 3-sphere is the twist knot `K_p` with `p` full
  twists, the double twist knot `J(2, 2 p)`; `K_{-1}` is the figure-eight knot, `K_1` the
  left-handed trefoil and `K_{-2}` the knot `6_1`, and a knot `K_0` is trivial.

The 3-sphere is the unit sphere of `ℝ⁴`; a link in it has `n` components, and a knot is a link
with one component.
-/

open scoped Manifold

namespace Knot

/-- The diagram of the double twist link `J(k, l)`: the 2-bridge diagram of the list `[k, -l]`.
It has a vertical band of `|k|` crossings and a horizontal band of `|l|` crossings.  In the
vertical band the two strands are twisted about each other right-handedly if `k > 0` and
left-handedly if `k < 0`; in the horizontal band they are twisted right-handedly if `l > 0` and
left-handedly if `l < 0`.  The horizontal band of a 2-bridge diagram is right-handed when its
entry is negative, whence the entry `-l`. -/
def doubleTwistDiagram (k l : ℤ) : Diagram.PD := Diagram.twoBridge [k, -l]

/-- The knot or link `K` in the 3-sphere is the double twist knot or link `J(k, l)`: the diagram
of `J(k, l)`, with some direction, is a diagram of `K`.  This diagram has two bands of half twists
at right angles, one of `|k|` crossings and one of `|l|` crossings; the two strands of the first
band are twisted about each other right-handedly if `k > 0` and left-handedly if `k < 0`, and
likewise for the second band and `l`.  The link `K` has as many components as the diagram: it is
a knot exactly when `k` or `l` is even, and a link of two components when `k` and `l` are both
odd.  Thus `J(2, -2)` is the figure-eight knot, `J(2, 2)` is the left-handed trefoil, `J(2, -1)`
and `J(1, -2)` are the two trefoils, `J(2, 1)` is the unknot, and `J(1, -1)` is the Hopf link.

See more: le-tran-aj-conjecture p.3
See more: le-tran-aj-conjecture p.2
See more: detcherry-kalfagianni-sikora-small-manifolds p.25
Convention: a band is right-handed when its strands form a right-handed helix, as for Hoste and Shanahan: `J(2, -2)` is the figure-eight knot, `J(2, 2)` the left-handed trefoil; a source whose `J(2, 2)` is the figure-eight knot means this `J(k, -l)`; `K` is a link with any number of components. -/
def IsDoubleTwist (k l : ℤ) {n : ℕ}
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ o : (doubleTwistDiagram k l).Orientation, (doubleTwistDiagram k l).IsDiagramOfSphere o K

/-- The diagram of the twist knot `K_p` with `p` full twists: the diagram of `J(2, 2 p)`, a clasp
of two right-handed half twists joined to a band of `|p|` full twists, that is of `2 |p|` half
twists, right-handed as the clasp if `p > 0` and left-handed if `p < 0`.  It has `2 |p| + 2`
crossings, and for `p < 0` the band is twisted against the clasp and the diagram is
alternating. -/
def twistKnotDiagram (p : ℤ) : Diagram.PD := doubleTwistDiagram 2 (2 * p)

/-- The knot `K` in the 3-sphere is the twist knot `K_p` with `p` full twists: the diagram made
of a clasp of two crossings joined to a band of `|p|` full twists, with `2 |p| + 2` crossings in
all, is, with some direction, a diagram of `K`.  The two crossings of the clasp are negative.
For `p > 0` the band is twisted the same way as the clasp; this gives the left-handed trefoil
for `p = 1` and the knot `5_2` for `p = 2`.  For `p < 0` the band is twisted against the clasp,
so that the diagram is alternating; this gives the figure-eight knot for `p = -1` and the
stevedore knot `6_1` for `p = -2`.  A knot `K_0` is trivial.  The knot `K_p` is the double twist
knot `J(2, 2 p)`.  The caption of the source's figure puts the stevedore knot at `p = 2`, against
its own values at `p = 1` and `p = -1`, which fix the rule above.

See more: garoufalidis-le-q-holonomic p.20
See more: le-colored-jones-a-polynomial p.4
Convention: `p` counts full twists and is positive when they turn the same way as the clasp, so that `K_1` is the left-handed trefoil and `K_{-1}` the figure-eight knot; the clasp is negative. -/
def IsTwistKnot (p : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ o : (twistKnotDiagram p).Orientation, (twistKnotDiagram p).IsDiagramOfSphere o K

end Knot
