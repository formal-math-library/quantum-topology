/-
The three model spaces of constant curvature: elliptic, Euclidean and hyperbolic space.
-/
import Canon.Geometry.Manifold.RiemannianManifold
import Canon.Lemmas.Geometry.SpaceForm.Metric

/-!
# The model spaces of constant curvature

In every dimension `n` there are three model spaces of constant curvature: elliptic `n`-space, the
unit sphere of `ℝⁿ⁺¹` with antipodal points identified, of curvature `1`; Euclidean `n`-space, of
curvature `0`; and hyperbolic `n`-space, the upper sheet of the hyperboloid
`x₁² + ⋯ + xₙ² − xₙ₊₁² = −1` with the restriction of the form `dx₁² + ⋯ + dxₙ² − dxₙ₊₁²`, of
curvature `-1`.

## Main definitions

* `SpaceForm.model κ n`: the model space of dimension `n` whose curvature has the sign `κ`, a
  Riemannian manifold.

The building blocks are in `Canon.Geometry.SpaceForm.Basic`: the Lorentz form
`SpaceForm.lorentzForm`, the upper sheet `SpaceForm.upperSheet` with its smooth structure, and
the two metrics `SpaceForm.ellipticMetric` and `SpaceForm.hyperbolicMetric`.
-/

open scoped Manifold ContDiff
open Riemannian

noncomputable section

namespace SpaceForm

/-- Elliptic `n`-space: real projective `n`-space, the space of the lines through the origin of
`ℝⁿ⁺¹`, which is the unit sphere with each point identified with its antipode, with the metric
inherited from the sphere. -/
def elliptic (n : ℕ) : RiemannianManifold n where
  carrier := FinRealProjectiveSpace n
  metric p := ellipticMetric p
  metric_symm p v w := ellipticMetric_symm p v w
  metric_pos p _ hv := ellipticMetric_pos p hv
  contMDiff_metric := ⟨⟨fun p => ellipticMetric p, contMDiff_ellipticMetric n⟩, fun _ => rfl⟩

/-- Euclidean `n`-space: the space `ℝⁿ` with its inner product on every tangent space. -/
def euclidean (n : ℕ) : RiemannianManifold n where
  carrier := EuclideanSpace ℝ (Fin n)
  metric _ := (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  metric_symm _ v w := real_inner_comm (F := EuclideanSpace ℝ (Fin n)) w v
  metric_pos _ _ hv := (real_inner_self_pos (F := EuclideanSpace ℝ (Fin n))).2 hv
  contMDiff_metric :=
    ⟨⟨fun _ => (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      contMDiff_innerSL n⟩, fun _ => rfl⟩

/-- Hyperbolic `n`-space: the upper sheet of the hyperboloid `x₁² + ⋯ + xₙ² − xₙ₊₁² = −1` of
`ℝⁿ⁺¹`, with the restriction of the Lorentz form `dx₁² + ⋯ + dxₙ² − dxₙ₊₁²` to its tangent
spaces. -/
def hyperbolic (n : ℕ) : RiemannianManifold n where
  carrier := upperSheet n
  metric p := hyperbolicMetric p
  metric_symm p v w := hyperbolicMetric_symm p v w
  metric_pos p _ hv := hyperbolicMetric_pos p hv
  contMDiff_metric := ⟨⟨fun p => hyperbolicMetric p, contMDiff_hyperbolicMetric n⟩, fun _ => rfl⟩

/-- The model space of dimension `n` of constant curvature of sign `κ`, as a Riemannian manifold:
for `κ = 1` elliptic `n`-space, the unit sphere of `ℝⁿ⁺¹` with each point identified with its
antipode, which is real projective `n`-space, with the metric inherited from the sphere; for
`κ = 0` Euclidean `n`-space `ℝⁿ` with its inner product; for `κ = -1` hyperbolic `n`-space, the
upper sheet `H = {x | x₁² + ⋯ + xₙ² − xₙ₊₁² = −1, xₙ₊₁ > 0}` of the hyperboloid, with the
restriction of the indefinite form `dx² = dx₁² + ⋯ + dxₙ² − dxₙ₊₁²` of `ℝⁿ⁺¹`, which is positive
definite on the tangent spaces of `H`. The sectional curvature of the three spaces is everywhere
`1`, `0` and `-1`.

See more: thurston-gt3m-notes p.18
See more: thurston-gt3m-notes p.25
See more: thurston-gt3m-notes p.26
See more: thurston-gt3m-notes p.18 ; thurston-gt3m-notes p.25 ; thurston-gt3m-notes p.26
Convention: elliptic space is the space of lines through 0 in ℝⁿ⁺¹, a line being a pair of antipodal points of the unit sphere, with the metric of the sphere pulled back by local lifts; n = 0 is allowed; the sign 1, 0, -1 of the curvature indexes the three spaces; the last coordinate has the negative sign. -/
def model : SignType → (n : ℕ) → RiemannianManifold n
  | .pos, n => elliptic n
  | .zero, n => euclidean n
  | .neg, n => hyperbolic n

end SpaceForm

end
