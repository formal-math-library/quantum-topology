/-
Crossing pairs of points of a cyclically ordered set, such as the Farey set of a surface.
-/
import Mathlib.Order.Circular
import Mathlib.Data.Sym.Sym2

/-!
# Crossing pairs of cusps of a Farey set

Let `S` be a surface with punctures (and possibly marked points on its boundary) whose universal
cover is a disc.  The punctures lift to a set `C` of points on the boundary circle of that disc,
the *cusps*; `C` inherits the cyclic order of the circle, and the fundamental group `G` of `S`
acts on `C` by deck transformations, preserving the cyclic order.  This cyclic `G`-set is the
Farey set of `S`.  For the sphere with three punctures it is the rational projective line with
the action of the integral matrices of determinant one that are congruent to the identity modulo
`2` and have diagonal entries congruent to `1` modulo `4`; for a disc with marked points on its
boundary it is the finite cyclic set of marked points, with the trivial group.

Everything that depends only on isotopy classes of arcs joining punctures can be read on the
Farey set: an isotopy class of arcs is an orbit of unordered pairs of cusps, and two arcs can be
made disjoint exactly when no pair of the first orbit is linked with a pair of the second.

## Main definitions

* `FareySet.Crosses s t`: the unordered pairs `s` and `t` of points of a cyclically ordered set
  are linked.

## Conventions

`sbtw a b c` is read as: the points `a`, `b`, `c` are distinct and occur in this order when the
boundary circle is run through counterclockwise.
-/

namespace FareySet

variable {C : Type*} [CircularOrder C]

/-- Two unordered pairs of points of a cyclically ordered set *cross* when they are linked: the
first is `{a, b}`, the second `{c, d}`, with `c` strictly between `a` and `b` and `d` strictly
between `b` and `a`.  For cusps on the boundary circle of a disc this says that the chords (or
geodesics) joining `a` to `b` and `c` to `d` meet in the interior of the disc.  Pairs that share
a point, and degenerate pairs, cross nothing.

See more: fock-goncharov-moduli-local-systems p.9 -/
def Crosses (s t : Sym2 C) : Prop :=
  ∃ a b c d : C, s = s(a, b) ∧ t = s(c, d) ∧ sbtw a c b ∧ sbtw b d a

end FareySet
