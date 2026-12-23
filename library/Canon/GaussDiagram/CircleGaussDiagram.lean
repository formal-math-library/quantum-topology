/-
Gauss diagrams on one oriented circle, up to orientation-preserving homeomorphism.
-/
import Canon.GaussDiagram.Reidemeister

/-!
# Gauss diagrams on a circle

A Gauss diagram is an oriented circle with finitely many distinct points on it that are divided
into ordered pairs, each pair with a sign; a pair is drawn as an arrow from its first point, the
tail, to its second point, the head.  Two Gauss diagrams are the same if an orientation-preserving
homeomorphism between the circles carries the arrows of one to the arrows of the other, tails to
tails and heads to heads, and keeps the signs.

All that such homeomorphisms keep of the points is their cyclic order, which a `GaussDiagramB 1`
stores as a cyclic word in the ends of numbered arrows.  The numbering is a choice, and the Gauss
diagrams are the classes of these words up to renumbering.

## Main definitions

* `CircleGaussDiagram`: the type of Gauss diagrams on one circle.
* `CircleGaussDiagram.ofDiagram`: the Gauss diagram given by a cyclic word with numbered arrows.
-/

/-- The type of Gauss diagrams on one oriented circle: finitely many distinct points of the
circle, divided into ordered pairs, the arrows, each with a sign `1` or `-1`, and all of this
considered up to orientation-preserving homeomorphisms of the circle.  A Gauss diagram is given
by the cyclic word of the tails and heads of its arrows met along the circle, with the arrows
numbered, and by the signs; two such words give the same Gauss diagram exactly if a renumbering of
the arrows carries the cyclic word of the first to that of the second, tails to tails and heads
to heads, and the sign of each arrow to the sign of its image.

See more: cdm-vassiliev-book p.34
Convention: the points on the circle are recorded, up to orientation-preserving homeomorphism, by the cyclic word of arrow ends met along the circle (tail: first point of a pair, head: second point); the number of arrows is any natural number, zero included. -/
def CircleGaussDiagram : Type :=
  Quot (GaussDiagramB.Iso (n := 1))

/-- The Gauss diagram given by a cyclic word in the ends of numbered arrows: its class up to
renumbering. -/
def CircleGaussDiagram.ofDiagram (D : GaussDiagramB 1) : CircleGaussDiagram :=
  Quot.mk _ D
