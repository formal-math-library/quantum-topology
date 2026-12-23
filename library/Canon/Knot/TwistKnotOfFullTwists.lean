/-
The twist knots `K_p`, indexed by the number of full twists.
-/
import Canon.Knot.DoubleTwist

/-!
# The twist knot `K_p`

For an integer `p`, the twist knot `K_p` is the knot of the 3-sphere with a diagram made of a
twist region of `|p|` full twists and a negative clasp, with `2 |p| + 2` crossings in all.  The
sign of `p` is fixed by the two smallest knots of the family: `K_1` is a trefoil and `K_{-1}` the
figure-eight knot.

## Main definitions

* `Knot.IsTwistKnotOfFullTwists p K`: the knot `K` in the 3-sphere is the twist knot `K_p`.
-/

open scoped Manifold

namespace Knot

/-- The knot `K` in the 3-sphere is the twist knot `K_p`: it has the diagram made of a twist
region of `|p|` full twists, with `2 |p|` crossings, and of a negative clasp, with two
crossings.  The twisting changes its handedness with the sign of `p`; `K_1` is the left-handed
trefoil and `K_{-1}` the figure-eight knot.

See more: purcell-hyperbolic-knot-theory p.21
See more: purcell-hyperbolic-knot-theory p.139
See more: purcell-hyperbolic-knot-theory p.21
Convention: `p` counts full twists, positive when they turn the same way as the clasp, as for `Knot.IsTwistKnot`: the trefoil `K_1` is the left-handed one; the knot type is meant, whatever the direction of the knot. -/
def IsTwistKnotOfFullTwists (p : ℤ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  IsTwistKnot p K

end Knot
