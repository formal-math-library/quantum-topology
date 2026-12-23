/-
Ideal tetrahedra of hyperbolic 3-space.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Ideal hyperbolic tetrahedra

Hyperbolic 3-space is the upper half-space `Hyperbolic.UpperHalfSpace`, the points `(z, t)` of
`ℂ × ℝ` with `t > 0`.  Its points at infinity are the points of the boundary plane `ℂ` together
with one more point `∞`: they are the points of `OnePoint ℂ`.

A point `(z, t)` has the Hermitian matrix `t⁻¹ (|z|² + t², z; conj z, 1)`, of determinant one
(`Hyperbolic.HalfSpaceAux.herm`), which places the upper half-space on a sheet of the hyperboloid
`det = 1` in the real vector space of Hermitian matrices.  In these coordinates the totally
geodesic planes are the sections of the hyperboloid by linear hyperplanes, the points at infinity
are the rays of the light cone `det = 0`, and the hyperbolic convex hull of points at infinity is
the cone which they span.

## Main definitions

* `Hyperbolic.idealSimplex v`: the ideal simplex with the four vertices `v 0, …, v 3` at
  infinity, as a subset of the upper half-space.
* `Hyperbolic.IsIdealTetrahedron T`: the set `T` is an ideal hyperbolic tetrahedron.
* `Hyperbolic.idealTetrahedronOfAngles α β γ`: the ideal tetrahedron `Δ(α, β, γ)`.
-/

noncomputable section

namespace Hyperbolic

open ComplexConjugate

open scoped OnePoint

/-- The null Hermitian matrix of a point at infinity: `(|v|², v; conj v, 1)` for a point `v` of
the boundary plane `ℂ`, and `(1, 0; 0, 0)` for the point `∞`.  It spans the ray of the light cone
`det = 0` to which the Hermitian matrices of the points `(z, t)` of the upper half-space tend,
after rescaling, as `(z, t)` tends to the point at infinity. -/
def idealPointMatrix : OnePoint ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | ∞ => !![1, 0; 0, 0]
  | (v : ℂ) => !![(Complex.normSq v : ℂ), v; conj v, 1]

/-- The ideal simplex with vertices the four points at infinity `v 0, v 1, v 2, v 3`: the
hyperbolic convex hull of the four points, that is the set of the points of the upper half-space
whose Hermitian matrix is a combination, with nonnegative real coefficients, of the null
matrices of the four vertices.  It is bounded by the four totally geodesic planes through three
of the vertices. -/
def idealSimplex (v : Fin 4 → OnePoint ℂ) : Set UpperHalfSpace :=
  {p | ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧
    HalfSpaceAux.herm p.z p.t = ∑ i, c i • idealPointMatrix (v i)}

/-- A subset `T` of hyperbolic 3-space, in the upper half-space model, is an *ideal hyperbolic
tetrahedron*: it is the tetrahedron with totally geodesic faces whose four vertices are points at
infinity `v 0, v 1, v 2, v 3`, points of the boundary plane `ℂ` or the point `∞`, that is the
hyperbolic convex hull `Hyperbolic.idealSimplex v` of four points at infinity.  The four vertices
are required not to lie on one circle or line of `ℂ ∪ {∞}`, which is the linear independence over
`ℝ` of their null Hermitian matrices: when one vertex is `∞`, it says that the other three are not
on a line.

See more: murakami-intro-volume-conjecture p.21
Convention: an ideal tetrahedron is a subset of the upper half-space, with no labelling of its vertices, and is non-degenerate: four points at infinity on a common circle or line, which span a flat ideal quadrilateral or less, do not give one. -/
def IsIdealTetrahedron (T : Set UpperHalfSpace) : Prop :=
  ∃ v : Fin 4 → OnePoint ℂ,
    LinearIndependent ℝ (fun i => idealPointMatrix (v i)) ∧ T = idealSimplex v

/-- The third vertex `(sin β / sin γ) e^{iα}` of the triangle in `ℂ` with vertices `0`, `1` and
this point and with angles `α` at `0`, `β` at `1` and `γ` at the third vertex (law of sines), for
positive `α`, `β`, `γ` of sum `π`. -/
def angleVertex (α β γ : ℝ) : ℂ :=
  (Real.sin β / Real.sin γ : ℝ) * Complex.exp (α * Complex.I)

/-- The ideal hyperbolic tetrahedron `Δ(α, β, γ)`, for positive real numbers `α`, `β`, `γ` with
`α + β + γ = π`: the ideal tetrahedron with one vertex at `∞` whose other three vertices are the
vertices `0`, `1` and `(sin β / sin γ) e^{iα}` of a Euclidean triangle in the boundary plane `ℂ`
with angles `α`, `β`, `γ`.  It is the region above the hemisphere through the three vertices,
centred on the boundary plane, and between the three vertical planes over the sides of the
triangle, onto which it projects vertically.

See more: murakami-intro-volume-conjecture p.21
Convention: the tetrahedron, which is determined by the angles up to isometry only, is taken in the position with vertices `∞`, `0`, `1` and `(sin β / sin γ) e^{iα}`, where the triangle has the angle `α` at `0`, `β` at `1` and `γ` at the third vertex; the same formula is used for all real `α`, `β`, `γ`, and the value has no meaning unless they are positive of sum `π`. -/
def idealTetrahedronOfAngles (α β γ : ℝ) : Set UpperHalfSpace :=
  idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
    (angleVertex α β γ : OnePoint ℂ)]

end Hyperbolic
