import Mathlib.Analysis.SpecialFunctions.Arsinh
import Canon.Geometry.Hyperbolic.IdealTetrahedron

noncomputable section

namespace UpperHalfSpace

/-- The hyperbolic distance between two points of `H³` in the upper half-space model,
`d(p, q) = 2 arsinh (‖p - q‖ / (2 √(z_p z_q)))`, where `‖p - q‖` is the Euclidean distance in
`ℝ³` and `z_p, z_q > 0` are the heights; equivalently `cosh d(p, q) = 1 + ‖p - q‖² / (2 z_p z_q)`.
This is the distance of the metric `ds² = |dx|² / z²` (`UpperHalfSpace.riemannianMetric`), and on
the vertical half-plane `y = 0` it is Mathlib's `dist` on `UpperHalfPlane`.

See more: purcell-hyperbolic-knot-theory p.49
See more: thurston-gt3m-notes p.22
Convention: the hyperbolic metric of the upper half-space is given by its distance function in closed form, the geodesic distance of the Riemannian metric `(dx² + dy² + dz²) / z²`, and not by the metric tensor. -/
def hyperbolicDist (p q : UpperHalfSpace) : ℝ :=
  2 * Real.arsinh
    (‖(p : EuclideanSpace ℝ (Fin 3)) - q‖ / (2 * Real.sqrt (p.1 2 * q.1 2)))

/-- The straight (geodesic) simplex with vertices `v 0, …, v 3 ∈ H³`: the hyperbolic convex hull
of the `v i`, i.e. the points of `H³` whose Hermitian matrix (`UpperHalfSpace.hermitianMatrix`, the
hyperboloid model `det = 1`) is a nonnegative combination of the Hermitian matrices of the `v i`.
This is the central projection onto the hyperboloid of the affine simplex on the `v i` in
Minkowski space; the vertices need not be distinct, so degenerate simplices (segments, triangles)
are included.
See more: thurston-gt3m-notes, §6.3, unnumbered (p. 130).
Catalogue: qt-con-regular-hyperbolic-simplex-with-fixed-edge-length. -/
def geodesicSimplex (v : Fin 4 → UpperHalfSpace) : Set UpperHalfSpace :=
  {p | ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧
    hermitianMatrix p = ∑ i, c i • hermitianMatrix (v i)}

/-- `S ⊆ H³` is a regular simplex with edge length `E` (the source's `σ_E`): `E > 0` and `S` is
the geodesic simplex on four vertices any two of which (distinct indices) are at hyperbolic
distance `E`. Such an `S` is unique up to isometry of `H³`, and as `E → ∞` it converges to the
regular ideal simplex `σ_∞` (`idealTetrahedronOfAngles (π/3) (π/3) (π/3)`), whose volume is the
maximal volume `v₃` of a hyperbolic simplex.
See more: thurston-gt3m-notes, §6.3, unnumbered (p. 130).
Catalogue: qt-con-regular-hyperbolic-simplex-with-fixed-edge-length. -/
def IsRegularSimplex (E : ℝ) (S : Set UpperHalfSpace) : Prop :=
  0 < E ∧ ∃ v : Fin 4 → UpperHalfSpace,
    (∀ i j, i ≠ j → hyperbolicDist (v i) (v j) = E) ∧ S = geodesicSimplex v

end UpperHalfSpace
