/-
Newton polygons of polynomials in two variables and their sides.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Newton polygons of polynomials in two variables

For a polynomial `p` in the two variables `X 0` and `X 1`, the Newton polygon is the convex hull in
the real plane of the exponent pairs of the monomials that occur in `p`.  Its sides are its
one-dimensional faces; each side joins two lattice points.

* `MvPolynomial.newtonPolygon p` : the polygon, a subset of `ℝ × ℝ`;
* `MvPolynomial.IsNewtonSide p u v` : the segment from `u` to `v` is a side of the polygon.
-/

namespace MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- The Newton polygon of a polynomial `p` in two variables: the convex hull, in the real plane, of
the points `(i, j)` such that the monomial `X 0 ^ i * X 1 ^ j` has a non-zero coefficient in `p`.
It is empty for `p = 0`, and a point or a segment when the exponent pairs are collinear.

See more: purcell-hyperbolic-knot-theory p.340
Convention: the exponent of `X 0` is the horizontal coordinate and the exponent of `X 1` the vertical one -/
def newtonPolygon (p : MvPolynomial (Fin 2) R) : Set (ℝ × ℝ) :=
  convexHull ℝ ((fun e : Fin 2 →₀ ℕ => ((e 0 : ℝ), (e 1 : ℝ))) '' (p.support : Set (Fin 2 →₀ ℕ)))

/-- `IsNewtonSide p u v` says that the segment joining the distinct lattice points `u` and `v` is a
side of the Newton polygon of `p`: it is a face of the polygon, cut out by a supporting line.  When
the polygon is itself a segment, that segment is its only side; a polygon reduced to a point, or
empty, has no side.  Each side occurs with both orderings of its end points.

See more: standard textbooks
Convention: a face is an exposed face in the sense of convex geometry, the set of points of the polygon at which some linear form is greatest -/
def IsNewtonSide (p : MvPolynomial (Fin 2) R) (u v : ℤ × ℤ) : Prop :=
  u ≠ v ∧ IsExposed ℝ (newtonPolygon p)
    (segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) (((v.1 : ℝ), (v.2 : ℝ)) : ℝ × ℝ))

end MvPolynomial
