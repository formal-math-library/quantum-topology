/-
Polygonal links given by lists of rational vertices.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Polygonal links given by lists of vertices

An ordered oriented polygonal link in `ℝ³` with rational vertices is given by finite data, so it
can be the input of an algorithm.  A rational number is coded by a pair `(a, b)` standing for
`a / (b + 1)`, which keeps the code computable from numerator and denominator.

## Main definitions

* `Knot.RationalVertexList`: finite cyclic lists of rational points, as finite data.
* `Knot.PolygonCode.curve c`: the closed curve through the vertices of the code `c`.
* `Knot.PolygonCode.IsLink n L`: the list `L` codes an `n`-component link.
-/

noncomputable section

namespace Knot

/-- A finite list of points of `ℝ³` with rational coordinates, to be read cyclically: the raw input
that describes a polygonal curve to an algorithm.  A point is three pairs, and a pair `(a, b)`
stands for the rational number `a / (b + 1)`.

See more: standard textbooks
Convention: a coordinate is a pair `(a, b)` meaning the rational `a / (b + 1)`, so every pair is one rational and none has denominator zero; the list is arbitrary, points may repeat and edges may cross, simplicity being the condition `Knot.PolygonCode.IsLink`, no part of the code.
-/
abbrev RationalVertexList : Type := List ((ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ))

namespace PolygonCode

/-- The point of `ℝ³` that a vertex code names. -/
def point (v : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)) : ℝ × ℝ × ℝ :=
  ((v.1.1 : ℝ) / (v.1.2 + 1), (v.2.1.1 : ℝ) / (v.2.1.2 + 1), (v.2.2.1 : ℝ) / (v.2.2.2 + 1))

/-- The `k`-th vertex of a code, the indices running cyclically. -/
def vertex (c : RationalVertexList) (k : ℕ) : ℝ × ℝ × ℝ :=
  point (c.getD (k % c.length) ((0, 0), (0, 0), 0, 0))

/-- The closed curve of period `2π` that runs through the vertices of `c` in the order of the
list and back to the first, straight between consecutive ones, each edge taking an equal share of
the period.

See more: standard textbooks
Convention: all edges take equal parameter time, and the first vertex is at the parameter `0`; the empty list gives a constant curve, which is no link component. -/
def curve (c : RationalVertexList) (θ : ℝ) : ℝ × ℝ × ℝ :=
  AffineMap.lineMap (vertex c ⌊Int.fract (θ / (2 * Real.pi)) * c.length⌋₊)
    (vertex c (⌊Int.fract (θ / (2 * Real.pi)) * c.length⌋₊ + 1))
    (Int.fract (Int.fract (θ / (2 * Real.pi)) * c.length))

/-- The list `L` of codes is an `n`-component link: it has `n` members, their curves are injective
on the circle, and different ones are disjoint.

See more: standard textbooks
-/
def IsLink (n : ℕ) (L : List RationalVertexList) : Prop :=
  L.length = n ∧ ∀ i j : Fin n, ∀ s t : ℝ,
    curve (L.getD i []) s = curve (L.getD j []) t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)

/-- The components of a list of polygon codes, as a family of closed curves.

See more: standard textbooks
Convention: missing entries are empty codes. -/
def components (n : ℕ) (L : List RationalVertexList) (i : Fin n) : ℝ → ℝ × ℝ × ℝ :=
  curve (L.getD i [])

end PolygonCode

end Knot
