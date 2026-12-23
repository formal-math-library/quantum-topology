/-
The shape parameter of an ideal hyperbolic tetrahedron.
-/
import Canon.Hyperbolic.IdealSimplex

/-!
# The shape parameter of an ideal hyperbolic tetrahedron

In the upper half-space model the plane at infinity is `ℂ`.  The link of a vertex of an ideal
tetrahedron is a Euclidean triangle, well defined up to similarity, and a triangle in `ℂ` is
given up to similarity by the ratio of two of its sides, a complex number.  An oriented ideal
tetrahedron thus carries a complex label on each edge, its shape parameters, and can be moved to
the position with vertices `∞`, `0`, `1`, `z`, where `z` is the label of the edge from `∞` to `0`.

## Main definitions

* `Hyperbolic.shapeParameter v`: the shape parameter of the oriented ideal tetrahedron with
  vertices `v 0, v 1, v 2, v 3`, a cross-ratio: the label of the edge from `v 0` to `v 1`.
-/

noncomputable section

namespace Hyperbolic

open scoped OnePoint

/-- Homogeneous coordinates of a point at infinity: `(x, 1)` for a point `x` of the boundary
plane `ℂ`, and `(1, 0)` for the point `∞`. -/
def homogeneousCoord : OnePoint ℂ → ℂ × ℂ
  | ∞ => (1, 0)
  | (x : ℂ) => (x, 1)

/-- The determinant `[x, y]` of the homogeneous coordinates of two points at infinity: `x - y` for
two points of the boundary plane, `1` for `x = ∞` and `y` in the plane, `-1` for `x` in the plane
and `y = ∞`, and `0` for `x = y = ∞`.  It vanishes exactly when `x = y`. -/
def idealBracket (x y : OnePoint ℂ) : ℂ :=
  (homogeneousCoord x).1 * (homogeneousCoord y).2 - (homogeneousCoord x).2 * (homogeneousCoord y).1

/-- The shape parameter of the oriented ideal hyperbolic tetrahedron with vertices the four
points at infinity `v 0, v 1, v 2, v 3`, read at its edge from `v 0` to `v 1`: the cross-ratio
`[v 0, v 2] [v 1, v 3] / ([v 0, v 3] [v 1, v 2])`, where `[x, y] = x - y` for points of the
boundary plane `ℂ`.  It is the complex label `z(e)` of the edge `e = v 0 v 1`: when `v 0 = ∞` the
link of the vertex `∞` is the triangle `v 1, v 2, v 3` of the plane, and the value is its
invariant `(v 3 - v 1) / (v 2 - v 1)` at the corner `v 1`, the ratio of the two sides at that
corner.  It is unchanged by Möbius transformations, and the one which takes `v 0, v 1, v 2` to
`∞, 0, 1` takes `v 3` to the shape parameter: the tetrahedron `Δ(z)` with vertices `∞, 0, 1, z`
has the shape parameter `z`.

See more: murakami-intro-volume-conjecture p.26
See more: thurston-gt3m-notes p.56
Convention: the four vertices, points of `ℂ ∪ {∞}`, come in order; the order names the edge `v 0 v 1` whose label is taken and carries the orientation, positive when the value has positive imaginary part. Nothing is asked of them: if `v 0 = v 3` or `v 1 = v 2` the value is `0`, division by zero giving `0`. -/
def shapeParameter (v : Fin 4 → OnePoint ℂ) : ℂ :=
  idealBracket (v 0) (v 2) * idealBracket (v 1) (v 3) /
    (idealBracket (v 0) (v 3) * idealBracket (v 1) (v 2))

end Hyperbolic
