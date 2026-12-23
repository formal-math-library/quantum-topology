import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The shape parameter and the edge labels of an ideal tetrahedron

An ideal tetrahedron of hyperbolic 3-space is given, in the upper half-space model, by its four
vertices on the sphere at infinity `ℂ ∪ {∞}`.  This file defines

* `UpperHalfSpace.shapeParameter a b c d`, the complex label of the edge from `a` to `b` of the
  tetrahedron with vertices `a`, `b`, `c`, `d`, a cross-ratio of the four points;
* `UpperHalfSpace.edgeParameters z`, the three labels of the tetrahedron `Δ(z)` with vertices
  `∞`, `0`, `1`, `z`.
-/

noncomputable section
open scoped OnePoint

/-- The *shape parameter* of the oriented ideal hyperbolic tetrahedron with vertices `a`, `b`,
`c`, `d`, points of the sphere at infinity `ℂ ∪ {∞}` of the upper half-space model of hyperbolic
3-space: the complex label of its edge from `a` to `b`, the cross-ratio
`(d - b) (c - a) / ((d - a) (c - b))`, read in the usual way when one of the four points is `∞`.
When `a = ∞`, the link of the vertex `∞` is the triangle `b`, `c`, `d` of the plane, and the
value `(d - b) / (c - b)` is its invariant at the corner `b`, the ratio of the two sides at that
corner.  For four distinct points the value is unchanged by Möbius transformations, and the one
that takes `a`, `b`, `c` to `∞`, `0`, `1` takes `d` to it: the tetrahedron `Δ(z)` with vertices
`∞`, `0`, `1`, `z` has the shape parameter `z`.  The order of the vertices carries the orientation
of the tetrahedron, which is positive when the value has positive imaginary part; interchanging
the last two vertices inverts the value.

See more: murakami-intro-volume-conjecture p.26
See more: thurston-gt3m-notes p.56
Convention: the vertices are four arguments in order; the value is the label of the edge from the first to the second. Nothing is asked of the points: if two of them are `∞` the value is `0`; if two coincide otherwise it is `0` or `1`, as the formula gives with division by zero read as `0`. -/
def UpperHalfSpace.shapeParameter : OnePoint ℂ → OnePoint ℂ → OnePoint ℂ → OnePoint ℂ → ℂ
  | (a : ℂ), (b : ℂ), (c : ℂ), (d : ℂ) => (d - b) * (c - a) / ((d - a) * (c - b))
  | ∞, (b : ℂ), (c : ℂ), (d : ℂ) => (d - b) / (c - b)
  | (a : ℂ), ∞, (c : ℂ), (d : ℂ) => (c - a) / (d - a)
  | (a : ℂ), (b : ℂ), ∞, (d : ℂ) => (d - b) / (d - a)
  | (a : ℂ), (b : ℂ), (c : ℂ), ∞ => (c - a) / (c - b)
  | _, _, _, _ => 0

/-- The three *edge labels* of the ideal hyperbolic tetrahedron `Δ(z)` with vertices `∞`, `0`,
`1`, `z`: the invariants of its link triangle at the corners `0`, `1` and `z`, in this order.
They are `z` at `0`, `1 / (1 - z)` at `1` and `1 - 1 / z = (z - 1) / z` at `z`; the edges from
`∞` to `0`, to `1` and to `z` carry them, and the edge opposite to each of these carries the same
label.  For `z` other than `0` and `1` the product of the three is `-1`, and any one of them
determines the other two: the label `z₂` that follows a label `z₁` in the clockwise order of the
corners satisfies `1 - z₁ + z₁ z₂ = 0`.

See more: murakami-intro-volume-conjecture p.26
See more: thurston-gt3m-notes p.56
Convention: all complex `z` are allowed, not only `Im z > 0`: division by zero gives `(0, 1, 1)` at `z = 0` and `(1, 0, 0)` at `z = 1`. The index runs over the corners `0`, `1`, `z` in this order; the source's clockwise list `z`, `(z - 1) / z`, `1 / (1 - z)` is the indices `0`, `2`, `1`. -/
def UpperHalfSpace.edgeParameters (z : ℂ) : Fin 3 → ℂ := ![z, 1 / (1 - z), 1 - 1 / z]
