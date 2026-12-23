/-
The upper half-space model of hyperbolic space in every dimension.
-/
import Canon.Geometry.Manifold.RiemannianManifold
import Canon.Lemmas.Hyperbolic.OpenSubsetForms
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The upper half-space model of hyperbolic `n`-space

For every `n`, the upper half-space `Uⁿ⁺¹` of `ℝⁿ⁺¹` with the Riemannian metric
`ds² = (dx₀² + ⋯ + dxₙ²) / xₙ²` is a model of hyperbolic `(n + 1)`-space.

## Main definitions

* `Hyperbolic.upperHalfSpaceModel n`: the upper half-space model, a Riemannian manifold.
* `Hyperbolic.HalfSpaceModel n`: its points, those of `ℝⁿ⁺¹` whose last coordinate is positive.
* `Hyperbolic.HalfSpaceModel.metric`: its metric, at each point a bilinear form on the tangent
  space `ℝⁿ⁺¹`.
-/

open TopologicalSpace

noncomputable section

namespace Hyperbolic

/-- The upper half-space `Uⁿ⁺¹ = {x ∈ ℝⁿ⁺¹ | xₙ > 0}`, an open subset of `ℝⁿ⁺¹`. -/
def halfSpaceOpens (n : ℕ) : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨{x | 0 < x (Fin.last n)},
    isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous⟩

set_option backward.isDefEq.respectTransparency false in
/-- The **upper half-space model of hyperbolic space** of dimension `n + 1`: the open subset
`Uⁿ⁺¹ = {x ∈ ℝⁿ⁺¹ | xₙ > 0}` of `ℝⁿ⁺¹`, with the Riemannian metric
`ds² = (dx₀² + ⋯ + dxₙ²) / xₙ²`. At the point `x` the metric is the Euclidean inner product of the
tangent space `ℝⁿ⁺¹`, divided by the square of the last coordinate of `x`.

See more: thurston-gt3m-notes p.21
See more: thurston-gt3m-notes p.22
See more: thurston-gt3m-notes p.49
See more: thurston-gt3m-notes p.22 ; thurston-gt3m-notes p.21
Convention: the model of dimension `n + 1` has coordinates `x₀, …, xₙ`, the last one being the height, so every positive dimension occurs. -/
def upperHalfSpaceModel (n : ℕ) : RiemannianManifold (n + 1) where
  carrier := {x : EuclideanSpace ℝ (Fin (n + 1)) // 0 < x (Fin.last n)}
  chartedSpace := (halfSpaceOpens n).instChartedSpace
  isManifold := (inferInstance : IsManifold _ _ (halfSpaceOpens n))
  metric x := (x.1 (Fin.last n) ^ 2)⁻¹ •
    (innerSL ℝ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
  metric_symm x v w := congrArg ((x.1 (Fin.last n) ^ 2)⁻¹ * ·)
    (real_inner_comm (F := EuclideanSpace ℝ (Fin (n + 1))) w v)
  metric_pos x _ hv := mul_pos (inv_pos.2 (pow_pos x.2 2))
    ((real_inner_self_pos (F := EuclideanSpace ℝ (Fin (n + 1)))).2 hv)
  contMDiff_metric := exists_section_eq_smul (halfSpaceOpens n) (innerSL ℝ)
    (((contDiff_coordinate (Fin.last n)).pow 2).contDiffOn.inv fun _ hx => (pow_pos hx 2).ne')

/-- The upper half-space model of hyperbolic space of dimension `n + 1`, as the type of its points:
the points of `ℝⁿ⁺¹`, with coordinates `x₀, …, xₙ`, whose last coordinate `xₙ` is positive. Its
Riemannian metric is that of `upperHalfSpaceModel n`.

See more: thurston-gt3m-notes p.22
Convention: the underlying set of the model, indexed so that dimension `n + 1` has the coordinates `x₀, …, xₙ` with `xₙ` the height; its Riemannian metric is `metric`. -/
def HalfSpaceModel (n : ℕ) : Type :=
  (upperHalfSpaceModel n).carrier

namespace HalfSpaceModel

variable {n : ℕ}

/-- The height of a point of the upper half-space: its last coordinate. -/
def height (x : HalfSpaceModel n) : ℝ :=
  x.1 (Fin.last n)

/-- The Riemannian metric `ds² = (dx₀² + ⋯ + dxₙ²) / xₙ²` of the upper half-space model. At the
point `x` it is the bilinear form `(u, v) ↦ ⟨u, v⟩ / xₙ²` on the tangent space `ℝⁿ⁺¹`, the
Euclidean inner product divided by the square of the height of `x`.

See more: thurston-gt3m-notes p.21
See more: thurston-gt3m-notes p.22
See more: thurston-gt3m-notes p.49
See more: thurston-gt3m-notes p.22 ; thurston-gt3m-notes p.21
Convention: the model of dimension `n + 1` has coordinates `x₀, …, xₙ`, the last one being the height, so every positive dimension occurs; the Riemannian metric is given as the field of its bilinear forms on the tangent spaces `ℝⁿ⁺¹` of the open set. -/
def metric (x : HalfSpaceModel n) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  (upperHalfSpaceModel n).metric x

end HalfSpaceModel

end Hyperbolic

end
