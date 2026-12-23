/-
Euclidean and spherical tetrahedra: edges, volumes and dihedral angles.
-/
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Hull

/-!
# Euclidean and spherical tetrahedra

A tetrahedron is given by its four vertices, numbered `0, 1, 2, 3`.  Its six edges are numbered
`0, …, 5` so that the edges `e` and `e + 3` are opposite and the four faces have the edge sets
`{0, 1, 2}`, `{0, 4, 5}`, `{3, 1, 5}` and `{3, 4, 2}`.

## Main definitions

* `Tetrahedron.edgeEnds`: the two end points of each edge.
* `Tetrahedron.dihedralAngle`: the angle between two half-spaces with a common boundary.
* `Tetrahedron.euclideanVolume`, `Tetrahedron.euclideanExteriorAngle`: volume and exterior
  dihedral angles of a tetrahedron in `ℝ³`.
* `Tetrahedron.IsSphericalWith`, `Tetrahedron.edgeGram`, `Tetrahedron.sphericalVolume`,
  `Tetrahedron.sphericalExteriorAngle`: spherical tetrahedra in `S³`.
-/

noncomputable section

open MeasureTheory InnerProductGeometry Real

namespace Tetrahedron

/-- The two end points of the edge `e` of a tetrahedron with vertices `0, 1, 2, 3`: the edges
`0, 1, 2` bound the face opposite to the vertex `3`, and the edge `e + 3` is opposite to `e`.  So
the four faces have the edge sets `{0, 1, 2}`, `{0, 4, 5}`, `{3, 1, 5}` and `{3, 4, 2}`, those of
the four triples of a `6j`-symbol.

See more: costantino-6j-hyperbolic-volume p.7
Convention: edges are counted from `0`; the names of the vertices and the order of the two ends of an edge are chosen, any other choice renumbers the vertices. -/
def edgeEnds : Fin 6 → Fin 4 × Fin 4 := ![(1, 2), (2, 0), (0, 1), (0, 3), (1, 3), (2, 3)]

/-- The dihedral angle at a finite-dimensional subspace `W` between the two half-spaces that it
bounds and that contain `x`, resp. `y`: the angle between the components of `x` and `y` orthogonal
to `W`, a number in `[0, π]`.

See more: standard notion (dihedral angle of two half-planes with a common edge)
Convention: if `x` or `y` lies in `W`, where there is no half-space, the value is the default `π / 2`. -/
def dihedralAngle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Submodule ℝ V)
    [FiniteDimensional ℝ W] (x y : V) : ℝ :=
  angle (Wᗮ.starProjection x) (Wᗮ.starProjection y)

/-- The volume of the tetrahedron in `ℝ³` with the vertices `p`: the Lebesgue measure of their
convex hull.

See more: roberts-classical-6j-symbols p.2
Convention: four coplanar points give the volume `0`; the source's tetrahedra are those of positive volume. -/
def euclideanVolume (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (volume (convexHull ℝ (Set.range p))).toReal

/-- The exterior dihedral angle at the edge `e` of the tetrahedron in `ℝ³` with the vertices `p`:
`π` minus the angle, seen along the line of the edge, between its two adjacent faces.

See more: roberts-classical-6j-symbols p.2
Convention: edges are numbered by `Tetrahedron.edgeEnds`; meant for tetrahedra of positive volume, the formula is kept for degenerate ones. -/
def euclideanExteriorAngle (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (e : Fin 6) : ℝ :=
  let a := p (edgeEnds e).1
  let b := p (edgeEnds e).2
  π - dihedralAngle (ℝ ∙ (b - a)) (p (edgeEnds (e + 3)).1 - a) (p (edgeEnds (e + 3)).2 - a)

/-- The four points `p` of the unit sphere `S³ ⊂ ℝ⁴` are the vertices of a non-degenerate
spherical tetrahedron with the edge lengths `l`: they are linearly independent in `ℝ⁴`, and for
each edge the angle between its end points, their spherical distance, is its length.

See more: costantino-6j-hyperbolic-volume p.8
Convention: non-degenerate means linearly independent vertices; edges are numbered by `Tetrahedron.edgeEnds`. -/
def IsSphericalWith (p : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (l : Fin 6 → ℝ) : Prop :=
  LinearIndependent ℝ (fun i => (p i : EuclideanSpace ℝ (Fin 4))) ∧
    ∀ e, angle (p (edgeEnds e).1 : EuclideanSpace ℝ (Fin 4)) (p (edgeEnds e).2) = l e

/-- The Gram matrix `G(l)` of a spherical tetrahedron with the edge lengths `l`: `1` on the
diagonal and, off it, the cosine of the length of the edge that joins the two vertices.

See more: standard notion (edge Gram matrix of a spherical simplex)
Convention: edges are numbered by `Tetrahedron.edgeEnds`; the matrix is formed for any real `l`. -/
def edgeGram (l : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, cos (l 2), cos (l 1), cos (l 3);
     cos (l 2), 1, cos (l 0), cos (l 4);
     cos (l 1), cos (l 0), 1, cos (l 5);
     cos (l 3), cos (l 4), cos (l 5), 1]

/-- The volume in `S³` of the spherical tetrahedron with the vertices `p`: the rotation invariant
measure of total mass `2π²` of the set of points of the sphere that are non-negative combinations
of the vertices.

See more: standard notion (volume of a spherical tetrahedron)
Convention: meant for linearly independent vertices, the same measure is kept for others. -/
def sphericalVolume (p : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere {x | ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧
    (x : EuclideanSpace ℝ (Fin 4)) = ∑ i, c i • (p i : EuclideanSpace ℝ (Fin 4))}).toReal

/-- The exterior dihedral angle at the edge `e` of the spherical tetrahedron with the vertices `p`:
`π` minus the angle, seen along the plane through the origin and the edge, between its two
adjacent faces.

See more: standard notion (exterior dihedral angle of a spherical tetrahedron)
Convention: edges are numbered by `Tetrahedron.edgeEnds`; meant for linearly independent vertices, the formula is kept for others. -/
def sphericalExteriorAngle (p : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (e : Fin 6) : ℝ :=
  π - dihedralAngle
    (Submodule.span ℝ {(p (edgeEnds e).1 : EuclideanSpace ℝ (Fin 4)),
      (p (edgeEnds e).2 : EuclideanSpace ℝ (Fin 4))})
    (p (edgeEnds (e + 3)).1 : EuclideanSpace ℝ (Fin 4)) (p (edgeEnds (e + 3)).2)

end Tetrahedron
