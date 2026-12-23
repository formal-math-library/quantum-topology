/-
Ribbon graphs along the lines and points dual to a triangulation.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Ribbon graphs along the dual of a triangulation

The Poincaré dual of a triangulated bordism has a point for every tetrahedron and a line for every
triangle: two segments from the barycentre of the triangle to those of the tetrahedra at it.  A
ribbon graph lies along these points and lines when it is drawn in every tetrahedron as follows.
The tetrahedron `0 < 1 < 2 < 3` is seen in the cube `[-1, 1]³` that has its vertices at four
corners; its dual point is the centre and its dual lines run from there along the diagonals.  The
coupon is a small rectangle at the centre, seen upright, and the ribbons are the dual lines, bent
near the coupon so that they leave it upright.

## Main definitions

* `FurtherTheory.Orbifold.IsInFront i δ n`: the framing of a line by the normals of a disc.
* `DefectTQFT.inCube ε l`: the point with coordinates `l` of a tetrahedron in the cube.
* `DefectTQFT.legCurve r c`: the line along a diagonal, leaving a coupon upright.
* `DefectTQFT.IsAlongDual t G line point`: the ribbons and coupons of `G` lie along the lines and
  points dual to the triangles and tetrahedra of `t`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe v u

namespace FurtherTheory.Orbifold

/-- On the line dual to the face `a < b < c` without the vertex `i`, where it has the velocity
`δ`, the vector `n` points to the side of `c` of the disc dual to the edge `ac`: this disc contains
the line and the direction from `b` to the middle of `ac`. -/
def IsInFront (i : Fin 4) (δ n : Fin 4 → ℝ) : Prop :=
  let e (j : Fin 3) : Fin 4 → ℝ := Pi.single (i.succAbove j) 1
  ∃ x > (0 : ℝ), ∃ y z : ℝ, n = x • (e 2 - e 0) + y • (e 0 + e 2 - 2 • e 1) + z • δ

end FurtherTheory.Orbifold

namespace DefectTQFT

open FurtherTheory.Orbifold

/-- The point with barycentric coordinates `l` of the tetrahedron `0 < 1 < 2 < 3` of sign `ε`,
placed in the cube `[-1, 1]³` with its vertices at the corners `(-1, ε, -1)`, `(1, -ε, -1)`,
`(1, ε, 1)` and `(-1, -ε, 1)`.  The first direction is to the right, the second up and the third to
the front. -/
def inCube (ε : ℤˣ) (l : Fin 4 → ℝ) : ℝ × ℝ × ℝ :=
  (l 1 + l 2 - l 0 - l 3, ((ε : ℤ) : ℝ) * (l 0 + l 2 - l 1 - l 3), l 2 + l 3 - l 0 - l 1)

/-- A line from the side of a coupon of width `4 r` and height `2 r` at the centre of the cube to the
point `c / 3` on the diagonal to the corner `c`: it runs upright as far as `d = 3 r` and on the
diagonal from `d = 4 r` on, where `d` is the sum of the distances from the centre in the three
directions. -/
def legCurve (r : ℝ) (c : ℝ × ℝ × ℝ) (d : ℝ) : ℝ × ℝ × ℝ :=
  let μ := Real.smoothTransition (d / r - 3)
  (1 - μ) • (r * c.1, (d - r) * c.2.1, 0) + (μ * d / 3) • c

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}

open scoped Classical in
/-- The ribbons and coupons of the graph `G` lie along the lines and points of the Poincaré dual of
the triangulation `t`, that of the triangle `line ρ` and that of the tetrahedron `point c`, up to an
isotopy inside the tetrahedra: the coordinates are those of a triangulation `T` with the simplices
of `t` that agrees with `t` on all triangles.  At a coupon the lines are attached from left to right
as in `legFaces`, those without a ribbon left out, and run upwards; they are framed by the normals of
the disc dual to the longest edge of their triangle. -/
def IsAlongDual (t : BordismTriangulation W τ τ')
    (G : DGGPR.CobordismGraph (S := R) (S' := R') W)
    (line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2)
    (point : Fin G.diagram.graph.coupons → t.toTriangulation.Simplex 3) : Prop :=
  ∃ (φ : t.toTriangulation.complex.stdRealization ≃ₜ W.carrier) (r : ℝ),
    let T := TriangulationB.ofHomeomorph t.toTriangulation.complex φ
    let κ (h : G.nhd.Nonempty) (s : t.toTriangulation.Simplex 3) (p : ℝ × ℝ × ℝ) (j : Fin 4) : ℝ :=
      coordinates T (G.chart h p) (s.vertex j)
    T.IsOfClass (𝓡∂ (2 + 1)) 1 ∧
    (∀ (F : t.toTriangulation.Simplex 2) (y : t.toTriangulation.complex.stdRealization),
      (y : Fin t.toTriangulation.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace F.1 →
        φ y = t.toTriangulation.toHomeomorph y) ∧
    r ∈ Ioo 0 (1 / 4) ∧
    (∀ c top, (G.diagram.graph.legs c top).map (fun b => line b.1) =
        ((legFaces (t.sign (point c)) top).map (point c).face).filter
          (· ∈ range line) ∧
      ∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b (!top) = true) ∧
    (∀ h c, ∀ q ∈ unitSquare, G.chart h (G.diagram.plaque c q) ∈ T.simplex (point c).1 ∧
      inCube (t.sign (point c)) (κ h (point c) (G.diagram.plaque c q)) =
        (2 * r * (2 * q.1 - 1), r * (2 * q.2 - 1), 0)) ∧
    ∀ h ρ, ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube →
      let p := G.diagram.strand ρ u
      ∃ (s : t.toTriangulation.Simplex 3) (i : Fin 4), s.face i = line ρ ∧
        G.chart h p ∈ T.simplex s.1 ∧
        (∃ d ∈ Icc (2 * r) 1, inCube (t.sign s) (κ h s p) =
          legCurve r (-inCube (t.sign s) (Pi.single i 1)) d) ∧
        ((∀ j, 0 < κ h s p j) → IsInFront i (fderiv ℝ (κ h s) p (deriv (G.diagram.strand ρ) u))
          (fderiv ℝ (κ h s) p (G.diagram.framing ρ u)))

end DefectTQFT

end
