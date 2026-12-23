/-
The regular ideal tetrahedron of hyperbolic 3-space and its volume.
-/
import Canon.Hyperbolic.Basic
import Mathlib.Analysis.Convex.Hull

/-!
# The regular ideal tetrahedron and the constant `v₃`

An ideal tetrahedron of hyperbolic 3-space has its four vertices on the sphere at infinity.  It
is regular when all its dihedral angles are equal, hence equal to `π/3`.  The volume
`v₃ = 1.0149…` of the regular ideal tetrahedron is the constant by which the simplicial volume of
a hyperbolic manifold is multiplied to give its volume.

## Main definitions

* `Hyperbolic.v3.regularIdealTetrahedron`: the regular ideal tetrahedron with vertices `∞` and
  the three cube roots of unity, in the upper half-space model.
* `Hyperbolic.v3`: its hyperbolic volume `v₃`, a real number.
-/

noncomputable section

namespace Hyperbolic

/-- The regular ideal tetrahedron, in the upper half-space model: the ideal tetrahedron whose
vertices are the point at infinity and the three cube roots of unity in the boundary plane `ℂ`.
It is the set of the points `(z, t)` with `z` in the closed triangle spanned by the cube roots of
unity and `|z|² + t² ≥ 1`: three faces lie in the vertical planes over the sides of the triangle
and the fourth in the unit hemisphere, the plane through the three finite vertices.  The
triangle is equilateral, so the three dihedral angles at the vertical edges are `π/3`, and the
opposite dihedral angles of an ideal tetrahedron are equal. -/
def v3.regularIdealTetrahedron : Set UpperHalfSpace :=
  {p | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧ 1 ≤ Complex.normSq p.z + p.t ^ 2}

/-- The constant `v₃`: the hyperbolic volume of the regular ideal tetrahedron of hyperbolic
3-space, the ideal tetrahedron all of whose dihedral angles are `π/3`.  It is computed in the
upper half-space model as the volume, for the measure `dx dy dt / t³`, of the tetrahedron with
vertices `∞` and the three cube roots of unity.

See more: ohtsuki-problems-invariants p.22
See more: murakami-murakami-colored-jones-volume p.15
See more: purcell-hyperbolic-knot-theory p.275
Convention: the volume is taken of one regular ideal tetrahedron, `Hyperbolic.v3.regularIdealTetrahedron`, the one with vertices `∞` and the cube roots of unity; it is a measure, read as a real number, and it is finite, equal to `3 Λ(π/3) = 1.0149…` for the Lobachevsky function `Λ`. -/
def v3 : ℝ :=
  (UpperHalfSpace.hyperbolicVolume v3.regularIdealTetrahedron).toReal

end Hyperbolic
