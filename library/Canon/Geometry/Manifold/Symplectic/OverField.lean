/-
Symplectic 2-forms on manifolds over a nontrivially normed field, such as holomorphic ones.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Symplectic forms over a field

For a manifold over a field `𝕜` the same words define a symplectic form as over `ℝ`; over `ℂ`
they define a holomorphic symplectic form.  `SymplecticForm` is the bundled notion over `ℝ`.

## Main definitions

* `Manifold.chartTwoForm I σ x`: the expression of a field of 2-forms in the chart at `x`.
* `Manifold.IsSymplecticOver I σ`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The expression in the chart at `x` of a field `σ` of 2-forms over `𝕜` on the tangent spaces
of `M`: its pullback along the inverse of the extended chart. -/
def chartTwoForm (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[𝕜] 𝕜) (x : M) :
    E → E [⋀^Fin 2]→L[𝕜] 𝕜 := fun y =>
  (σ ((extChartAt I x).symm y)).compContinuousLinearMap
    (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) y)

/-- A field `σ` of alternating 2-forms with values in `𝕜` on a smooth manifold over `𝕜` is symplectic:
in every chart it is smooth and closed, and at every point only the zero vector pairs to zero
with all vectors.  Over `ℂ` this is a holomorphic symplectic form.

See more: goldman-invariant-functions p.15
Convention: in the chart at a point smoothness and closedness are asked at that point, within the range of the model; smooth means infinitely differentiable over `𝕜`. -/
structure IsSymplecticOver [IsManifold I ∞ M]
    (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[𝕜] 𝕜) : Prop where
  /-- The form is smooth over `𝕜` in charts. -/
  contDiffWithinAt : ∀ x, ContDiffWithinAt 𝕜 ∞ (chartTwoForm I σ x) (range I) (extChartAt I x x)
  /-- The form is closed. -/
  closed : ∀ x, extDerivWithin (chartTwoForm I σ x) (range I) (extChartAt I x x) = 0
  /-- The form is nondegenerate. -/
  nondegenerate : ∀ x (v : TangentSpace I x), (∀ w, σ x ![v, w] = 0) → v = 0

end Manifold
