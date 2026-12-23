/-
Explicit closed polygons in Euclidean 3-space and the arithmetic of their vertical projections.
-/
import Canon.Knot.Polygonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Explicit polygons and their shadows

This file lists the vertices of a few closed polygons in `ℝ³` and determines, by exact arithmetic,
all pairs of points of each polygon that lie on one vertical line.  A point of a polygon is given
by the index `i` of an edge and a position `s` on that edge, as in `Knot.polygonPath`; the shadow
of a point is the pair of its first two coordinates.

The statements only involve `Knot.polygonPath` and coordinates, so that they can serve as witnesses
in tests of any notion built on polygons.

* `triangle`: a triangle in the plane `z = 0`; no two of its points have the same shadow.
* `skewQuad`: a quadrilateral whose shadow is a bow tie; exactly one pair of points has the same
  shadow.
* `turnedQuad`: the same quadrilateral after a quarter turn about the first axis; no two of its
  points have the same shadow.
* `trefoilHexagon`: a hexagon whose shadow has exactly three double points, the strands passing
  alternately over and under: a trefoil knot with six edges.
* `hopfFirst`, `hopfSecond`: two linked triangles, whose shadows cross twice.
* `farTriangle`: a translate of `triangle` whose shadow is disjoint from that of `triangle`.
* `vertexOver`, `verticalEdge`, `flatBowTie`: polygons without a regular projection, or with a
  self-intersection.
* `mirrorQuad`: the mirror image of `skewQuad` in the plane `z = 0`; `skewQuad_det`,
  `skewQuad_det'`: the side on which the shadows of the two crossing edges of `skewQuad` pass
  each other.
-/

namespace Diagram

namespace PolygonWitness

open Knot

/-- The coordinates of a point of a closed polygonal path: on the edge `i`, at position `s`, the
`k`-th coordinate interpolates between those of the vertices `v i` and `v (i + 1)`. -/
theorem polygonPath_apply {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (i : Fin (n + 1))
    (s : ℝ) (k : Fin 3) :
    polygonPath v (i, s) k = (1 - s) * v i k + s * v (i + 1) k := by
  simp [polygonPath, AffineMap.lineMap_apply]
  ring

/-! ### A triangle -/

/-- The triangle with vertices `(0,0,0)`, `(1,0,0)`, `(0,1,0)`. -/
def triangle : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0]]

/-- No two distinct points of `triangle` have the same shadow. -/
theorem triangle_shadow (i i' : Fin 3) (s s' : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ico (0 : ℝ) 1)
    (h0 : polygonPath triangle (i, s) 0 = polygonPath triangle (i', s') 0)
    (h1 : polygonPath triangle (i, s) 1 = polygonPath triangle (i', s') 1) :
    i = i' ∧ s = s' := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  rw [polygonPath_apply, polygonPath_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [triangle] at h0 h1 <;>
    first
    | exact ⟨rfl, by linarith⟩
    | (exfalso; linarith)

/-! ### A quadrilateral with one crossing -/

/-- The quadrilateral with vertices `A = (0,0,0)`, `B = (2,2,0)`, `C = (2,0,1)`, `D = (0,2,1)`.
Its shadow is a bow tie: the shadows of the edges `AB` and `CD` cross at `(1,1)`, the edge `CD`
passing above the edge `AB`. -/
def skewQuad : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 0], !₂[2, 2, 0], !₂[2, 0, 1], !₂[0, 2, 1]]

/-- Two distinct points of `skewQuad` with the same shadow are the midpoints of the edges `AB`
and `CD`. -/
theorem skewQuad_shadow (i i' : Fin 4) (s s' : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ico (0 : ℝ) 1)
    (h0 : polygonPath skewQuad (i, s) 0 = polygonPath skewQuad (i', s') 0)
    (h1 : polygonPath skewQuad (i, s) 1 = polygonPath skewQuad (i', s') 1) :
    (i = i' ∧ s = s') ∨ (i = 0 ∧ s = 1 / 2 ∧ i' = 2 ∧ s' = 1 / 2) ∨
      (i = 2 ∧ s = 1 / 2 ∧ i' = 0 ∧ s' = 1 / 2) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  rw [polygonPath_apply, polygonPath_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [skewQuad] at h0 h1 <;>
    first
    | exact Or.inl ⟨rfl, by linarith⟩
    | exact Or.inr (Or.inl ⟨rfl, by linarith, rfl, by linarith⟩)
    | exact Or.inr (Or.inr ⟨rfl, by linarith, rfl, by linarith⟩)
    | (exfalso; linarith)

/-- The midpoint of the edge `AB` of `skewQuad` is the point `(1,1,0)`. -/
theorem skewQuad_under (k : Fin 3) :
    polygonPath skewQuad (0, 1 / 2) k = (![1, 1, 0] : Fin 3 → ℝ) k := by
  rw [polygonPath_apply]
  fin_cases k <;> simp [skewQuad]

/-- The midpoint of the edge `CD` of `skewQuad` is the point `(1,1,1)`, above the midpoint of
`AB`. -/
theorem skewQuad_over (k : Fin 3) :
    polygonPath skewQuad (2, 1 / 2) k = (![1, 1, 1] : Fin 3 → ℝ) k := by
  rw [polygonPath_apply]
  fin_cases k <;> simp [skewQuad]
  norm_num

/-- The quadrilateral `skewQuad` after the quarter turn `(x, y, z) ↦ (x, -z, y)` about the first
axis: its vertices are `(0,0,0)`, `(2,0,2)`, `(2,-1,0)`, `(0,-1,2)`, and its shadow is a
rectangle. -/
def turnedQuad : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 0], !₂[2, 0, 2], !₂[2, -1, 0], !₂[0, -1, 2]]

/-- No two distinct points of `turnedQuad` have the same shadow. -/
theorem turnedQuad_shadow (i i' : Fin 4) (s s' : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ico (0 : ℝ) 1)
    (h0 : polygonPath turnedQuad (i, s) 0 = polygonPath turnedQuad (i', s') 0)
    (h1 : polygonPath turnedQuad (i, s) 1 = polygonPath turnedQuad (i', s') 1) :
    i = i' ∧ s = s' := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  rw [polygonPath_apply, polygonPath_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [turnedQuad] at h0 h1 <;>
    first
    | exact ⟨rfl, by linarith⟩
    | (exfalso; linarith)

/-! ### A trefoil with six edges -/

/-- The hexagon with vertices `(1,1,2)`, `(-3,-3,-3)`, `(1,-3,0)`, `(-1,1,0)`, `(-2,-1,1)`,
`(1,-1,-2)`.  Its shadow has three double points, on the edges `0`, `2`, `4`, and along the
hexagon the strands pass alternately under and over: it is a trefoil knot. -/
def trefoilHexagon : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 1, 2], !₂[-3, -3, -3], !₂[1, -3, 0], !₂[-1, 1, 0], !₂[-2, -1, 1], !₂[1, -1, -2]]

/-- Two distinct points of `trefoilHexagon` with the same shadow form one of three pairs: the
points at positions `1/3` of the edge `0` and `2/3` of the edge `2`; at `1/2` of the edge `0` and
`1/3` of the edge `4`; at `1/2` of the edge `2` and `2/3` of the edge `4`. -/
theorem trefoilHexagon_shadow (i i' : Fin 6) (s s' : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ico (0 : ℝ) 1)
    (h0 : polygonPath trefoilHexagon (i, s) 0 = polygonPath trefoilHexagon (i', s') 0)
    (h1 : polygonPath trefoilHexagon (i, s) 1 = polygonPath trefoilHexagon (i', s') 1) :
    (i = i' ∧ s = s') ∨
      (i = 0 ∧ s = 1 / 3 ∧ i' = 2 ∧ s' = 2 / 3) ∨ (i = 2 ∧ s = 2 / 3 ∧ i' = 0 ∧ s' = 1 / 3) ∨
      (i = 0 ∧ s = 1 / 2 ∧ i' = 4 ∧ s' = 1 / 3) ∨ (i = 4 ∧ s = 1 / 3 ∧ i' = 0 ∧ s' = 1 / 2) ∨
      (i = 2 ∧ s = 1 / 2 ∧ i' = 4 ∧ s' = 2 / 3) ∨ (i = 4 ∧ s = 2 / 3 ∧ i' = 2 ∧ s' = 1 / 2) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  rw [polygonPath_apply, polygonPath_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [trefoilHexagon] at h0 h1 <;>
    first
    | exact Or.inl ⟨rfl, by linarith⟩
    | exact Or.inr (Or.inl ⟨rfl, by linarith, rfl, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, rfl, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, rfl, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, rfl, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, by linarith, rfl, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, by linarith, rfl, by linarith⟩)))))
    | (exfalso; linarith)

/-- The six points of `trefoilHexagon` that share their shadow with another point.  The points at
`2/3` of the edge `2`, at `1/2` of the edge `0` and at `2/3` of the edge `4` lie below the points
at `1/3` of the edge `0`, at `1/3` of the edge `4` and at `1/2` of the edge `2` respectively. -/
theorem trefoilHexagon_passages (k : Fin 3) :
    polygonPath trefoilHexagon (2, 2 / 3) k = (![-1 / 3, -1 / 3, 0] : Fin 3 → ℝ) k ∧
    polygonPath trefoilHexagon (0, 1 / 3) k = (![-1 / 3, -1 / 3, 1 / 3] : Fin 3 → ℝ) k ∧
    polygonPath trefoilHexagon (0, 1 / 2) k = (![-1, -1, -1 / 2] : Fin 3 → ℝ) k ∧
    polygonPath trefoilHexagon (4, 1 / 3) k = (![-1, -1, 0] : Fin 3 → ℝ) k ∧
    polygonPath trefoilHexagon (4, 2 / 3) k = (![0, -1, -1] : Fin 3 → ℝ) k ∧
    polygonPath trefoilHexagon (2, 1 / 2) k = (![0, -1, 0] : Fin 3 → ℝ) k := by
  simp only [polygonPath_apply]
  fin_cases k <;> simp [trefoilHexagon] <;> norm_num

/-! ### Two linked triangles -/

/-- The triangle with vertices `(0,0,-2)`, `(1,0,0)`, `(0,1,0)`: the first component of a Hopf
link. -/
def hopfFirst : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, -2], !₂[1, 0, 0], !₂[0, 1, 0]]

/-- The triangle with vertices `(2,0,-1)`, `(0,-2,1)`, `(-2,1,1)`: the second component of a Hopf
link.  Its edge `2` passes under the edge `1` of `hopfFirst` and over the edge `2` of
`hopfFirst`. -/
def hopfSecond : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[2, 0, -1], !₂[0, -2, 1], !₂[-2, 1, 1]]

/-- No two distinct points of `hopfFirst` have the same shadow. -/
theorem hopfFirst_shadow (i i' : Fin 3) (s s' : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ico (0 : ℝ) 1)
    (h0 : polygonPath hopfFirst (i, s) 0 = polygonPath hopfFirst (i', s') 0)
    (h1 : polygonPath hopfFirst (i, s) 1 = polygonPath hopfFirst (i', s') 1) :
    i = i' ∧ s = s' := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  rw [polygonPath_apply, polygonPath_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [hopfFirst] at h0 h1 <;>
    first
    | exact ⟨rfl, by linarith⟩
    | (exfalso; linarith)

/-- No two distinct points of `hopfSecond` have the same shadow. -/
theorem hopfSecond_shadow (i i' : Fin 3) (s s' : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ico (0 : ℝ) 1)
    (h0 : polygonPath hopfSecond (i, s) 0 = polygonPath hopfSecond (i', s') 0)
    (h1 : polygonPath hopfSecond (i, s) 1 = polygonPath hopfSecond (i', s') 1) :
    i = i' ∧ s = s' := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  rw [polygonPath_apply, polygonPath_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [hopfSecond] at h0 h1 <;>
    first
    | exact ⟨rfl, by linarith⟩
    | (exfalso; linarith)

/-- A point of `hopfFirst` and a point of `hopfSecond` with the same shadow form one of two pairs:
the points at `1/3` of the edge `1` of the first triangle and at `2/3` of the edge `2` of the
second; the points at `1/2` of the edges `2` of both triangles. -/
theorem hopf_shadow (i i' : Fin 3) (s s' : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ico (0 : ℝ) 1)
    (h0 : polygonPath hopfFirst (i, s) 0 = polygonPath hopfSecond (i', s') 0)
    (h1 : polygonPath hopfFirst (i, s) 1 = polygonPath hopfSecond (i', s') 1) :
    (i = 1 ∧ s = 1 / 3 ∧ i' = 2 ∧ s' = 2 / 3) ∨ (i = 2 ∧ s = 1 / 2 ∧ i' = 2 ∧ s' = 1 / 2) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  rw [polygonPath_apply, polygonPath_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [hopfFirst, hopfSecond] at h0 h1 <;>
    first
    | exact Or.inl ⟨rfl, by linarith, rfl, by linarith⟩
    | exact Or.inr ⟨rfl, by linarith, rfl, by linarith⟩
    | (exfalso; linarith)

/-- The four points of the two linked triangles that share their shadow with a point of the other
triangle.  At the first crossing the first triangle is above, at the second crossing the second
triangle is above. -/
theorem hopf_passages (k : Fin 3) :
    polygonPath hopfFirst (1, 1 / 3) k = (![2 / 3, 1 / 3, 0] : Fin 3 → ℝ) k ∧
    polygonPath hopfSecond (2, 2 / 3) k = (![2 / 3, 1 / 3, -1 / 3] : Fin 3 → ℝ) k ∧
    polygonPath hopfFirst (2, 1 / 2) k = (![0, 1 / 2, -1] : Fin 3 → ℝ) k ∧
    polygonPath hopfSecond (2, 1 / 2) k = (![0, 1 / 2, 0] : Fin 3 → ℝ) k := by
  simp only [polygonPath_apply]
  fin_cases k <;> simp [hopfFirst, hopfSecond] <;> norm_num

/-! ### Two triangles far apart -/

/-- The triangle with vertices `(3,0,0)`, `(4,0,0)`, `(3,1,0)`: the translate of `triangle` by
three units along the first axis. -/
def farTriangle : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[3, 0, 0], !₂[4, 0, 0], !₂[3, 1, 0]]

/-- No two distinct points of `farTriangle` have the same shadow. -/
theorem farTriangle_shadow (i i' : Fin 3) (s s' : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ico (0 : ℝ) 1)
    (h0 : polygonPath farTriangle (i, s) 0 = polygonPath farTriangle (i', s') 0)
    (h1 : polygonPath farTriangle (i, s) 1 = polygonPath farTriangle (i', s') 1) :
    i = i' ∧ s = s' := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  rw [polygonPath_apply, polygonPath_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [farTriangle] at h0 h1 <;>
    first
    | exact ⟨rfl, by linarith⟩
    | (exfalso; linarith)

/-- No point of `triangle` has the same first coordinate as a point of `farTriangle`: the first
coordinates are at most `1` on the one and at least `3` on the other. -/
theorem triangle_farTriangle_shadow (i i' : Fin 3) (s s' : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ico (0 : ℝ) 1) :
    polygonPath triangle (i, s) 0 ≠ polygonPath farTriangle (i', s') 0 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  intro h0
  rw [polygonPath_apply, polygonPath_apply] at h0
  fin_cases i <;> fin_cases i' <;> simp [triangle, farTriangle] at h0 <;> linarith

/-! ### Polygons without a regular projection -/

/-- The pentagon with vertices `(0,0,0)`, `(2,0,0)`, `(2,2,0)`, `(1,0,1)`, `(0,2,0)`.  It is a
simple closed polygon, but its vertex `(1,0,1)` lies above the midpoint of the edge `0`. -/
def vertexOver : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 0], !₂[2, 0, 0], !₂[2, 2, 0], !₂[1, 0, 1], !₂[0, 2, 0]]

/-- The vertex `(1,0,1)` of `vertexOver` and the midpoint `(1,0,0)` of its edge `0`. -/
theorem vertexOver_passages (k : Fin 3) :
    polygonPath vertexOver (3, 0) k = (![1, 0, 1] : Fin 3 → ℝ) k ∧
    polygonPath vertexOver (0, 1 / 2) k = (![1, 0, 0] : Fin 3 → ℝ) k := by
  simp only [polygonPath_apply]
  fin_cases k <;> simp [vertexOver]

/-- The quadrilateral with vertices `(0,0,0)`, `(0,0,1)`, `(1,0,0)`, `(0,1,0)`: its edge `0` is
vertical. -/
def verticalEdge : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 0], !₂[0, 0, 1], !₂[1, 0, 0], !₂[0, 1, 0]]

/-- All points of the edge `0` of `verticalEdge` have the shadow `(0,0)`; their height is their
position on the edge. -/
theorem verticalEdge_edge_zero (s : ℝ) (k : Fin 3) :
    polygonPath verticalEdge (0, s) k = (![0, 0, s] : Fin 3 → ℝ) k := by
  rw [polygonPath_apply]
  fin_cases k <;> simp [verticalEdge]

/-- The quadrilateral with vertices `(0,0,0)`, `(2,2,0)`, `(2,0,0)`, `(0,2,0)`, all in the plane
`z = 0`: a bow tie, whose edges `0` and `2` meet at their midpoints. -/
def flatBowTie : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 0], !₂[2, 2, 0], !₂[2, 0, 0], !₂[0, 2, 0]]

/-- The midpoints of the edges `0` and `2` of `flatBowTie` are the same point of space. -/
theorem flatBowTie_midpoints :
    polygonPath flatBowTie (0, 1 / 2) = polygonPath flatBowTie (2, 1 / 2) := by
  ext k
  rw [polygonPath_apply, polygonPath_apply]
  fin_cases k <;> simp [flatBowTie]
  norm_num

/-! ### The mirror image of the skew quadrilateral -/

/-- The quadrilateral with vertices `A = (0,0,0)`, `B = (2,2,0)`, `C = (2,0,-1)`, `D = (0,2,-1)`:
the mirror image of `skewQuad` in the plane `z = 0`.  The shadows of the edges `AB` and `CD` cross
at `(1,1)`, the edge `AB` passing above the edge `CD`. -/
def mirrorQuad : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 0], !₂[2, 2, 0], !₂[2, 0, -1], !₂[0, 2, -1]]

/-- The vertices of `mirrorQuad` are those of `skewQuad` with the opposite height. -/
theorem mirrorQuad_eq (i : Fin 4) :
    mirrorQuad i 0 = skewQuad i 0 ∧ mirrorQuad i 1 = skewQuad i 1 ∧
      mirrorQuad i 2 = -skewQuad i 2 := by
  fin_cases i <;> simp [mirrorQuad, skewQuad]

/-- Two distinct points of `mirrorQuad` with the same shadow are the midpoints of the edges `AB`
and `CD`. -/
theorem mirrorQuad_shadow (i i' : Fin 4) (s s' : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ico (0 : ℝ) 1)
    (h0 : polygonPath mirrorQuad (i, s) 0 = polygonPath mirrorQuad (i', s') 0)
    (h1 : polygonPath mirrorQuad (i, s) 1 = polygonPath mirrorQuad (i', s') 1) :
    (i = i' ∧ s = s') ∨ (i = 0 ∧ s = 1 / 2 ∧ i' = 2 ∧ s' = 1 / 2) ∨
      (i = 2 ∧ s = 1 / 2 ∧ i' = 0 ∧ s' = 1 / 2) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  rw [polygonPath_apply, polygonPath_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp [mirrorQuad] at h0 h1 <;>
    first
    | exact Or.inl ⟨rfl, by linarith⟩
    | exact Or.inr (Or.inl ⟨rfl, by linarith, rfl, by linarith⟩)
    | exact Or.inr (Or.inr ⟨rfl, by linarith, rfl, by linarith⟩)
    | (exfalso; linarith)

/-- The midpoint of the edge `AB` of `mirrorQuad` is the point `(1,1,0)`. -/
theorem mirrorQuad_over (k : Fin 3) :
    polygonPath mirrorQuad (0, 1 / 2) k = (![1, 1, 0] : Fin 3 → ℝ) k := by
  rw [polygonPath_apply]
  fin_cases k <;> simp [mirrorQuad]

/-- The midpoint of the edge `CD` of `mirrorQuad` is the point `(1,1,-1)`, below the midpoint of
`AB`. -/
theorem mirrorQuad_under (k : Fin 3) :
    polygonPath mirrorQuad (2, 1 / 2) k = (![1, 1, -1] : Fin 3 → ℝ) k := by
  rw [polygonPath_apply]
  fin_cases k <;> simp [mirrorQuad] <;> norm_num

/-- The determinant of the shadows of the edges `AB` and `CD` of `skewQuad`, in this order: the
shadow of `CD` points to the left of that of `AB`. -/
theorem skewQuad_det :
    (skewQuad (0 + 1) 0 - skewQuad 0 0) * (skewQuad (2 + 1) 1 - skewQuad 2 1) -
      (skewQuad (0 + 1) 1 - skewQuad 0 1) * (skewQuad (2 + 1) 0 - skewQuad 2 0) = 8 := by
  have h1 : (0 + 1 : Fin 4) = 1 := rfl
  have h3 : (2 + 1 : Fin 4) = 3 := rfl
  simp [skewQuad, h1, h3]
  norm_num

/-- The determinant of the shadows of the edges `CD` and `AB` of `skewQuad`, in this order. -/
theorem skewQuad_det' :
    (skewQuad (2 + 1) 0 - skewQuad 2 0) * (skewQuad (0 + 1) 1 - skewQuad 0 1) -
      (skewQuad (2 + 1) 1 - skewQuad 2 1) * (skewQuad (0 + 1) 0 - skewQuad 0 0) = -8 := by
  have h1 : (0 + 1 : Fin 4) = 1 := rfl
  have h3 : (2 + 1 : Fin 4) = 3 := rfl
  simp [skewQuad, h1, h3]
  norm_num

/-- A parameter of a quadrilateral, in a family with one polygon, is determined by its edge and
its position on the edge. -/
theorem quadParam_ext (p q : (Σ _ : Fin 1, Fin (3 + 1)) × ℝ) (h1 : p.1.2 = q.1.2)
    (h2 : p.2 = q.2) : p = q := by
  obtain ⟨⟨ja, ia⟩, sa⟩ := p
  obtain ⟨⟨jb, ib⟩, sb⟩ := q
  obtain rfl : ja = jb := Subsingleton.elim _ _
  simp only at h1 h2
  rw [h1, h2]

end PolygonWitness

end Diagram
