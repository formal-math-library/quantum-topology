/-
The curvature of a connection on a tangent bundle and its first Pontryagin form.
-/
import Canon.Manifold.Dolbeault
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.LinearAlgebra.Trace

/-!
# The curvature of a connection on a tangent bundle

Let `∇` be a smooth connection on the tangent bundle of a smooth manifold, possibly with boundary.
Its curvature `R` is a two-form with values in the endomorphisms of the tangent spaces, and
`-tr (R ∧ R) / 8π²` is its first Pontryagin form.

## Main definitions

* `ComparisonTheorems.FramingNumber.IsCurvature ∇ R`: the form `R` is the curvature of `∇`.
* `ComparisonTheorems.FramingNumber.pontryaginForm R`: the four-form `-tr (R ∧ R) / 8π²`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The two-form `R` with values in the endomorphisms of the tangent spaces is the **curvature** of
the smooth connection `∇` on the tangent bundle:
`R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z` at every point where the vector fields `X`, `Y`
and `Z` are smooth.

See more: standard textbooks
Convention: a connection is a covariant derivative of Mathlib on the tangent bundle, smooth and otherwise arbitrary, such as the Levi-Civita connection of a Riemannian metric; the curvature of some authors is `-R`. -/
def IsCurvature [IsManifold I ∞ M] (cov : CovariantDerivative I E (fun x : M => TangentSpace I x))
    (R : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)) :
    Prop :=
  CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
  ∀ (x : M) (X Y Z : (y : M) → TangentSpace I y),
    CMDiffAt ∞ (T% X) x → CMDiffAt ∞ (T% Y) x → CMDiffAt ∞ (T% Z) x →
      R x ![X x, Y x] (Z x) =
        cov (fun y => cov Z y (Y y)) x (X x) - cov (fun y => cov Z y (X y)) x (Y x) -
          cov Z x (VectorField.mlieBracket I X Y x)

/-- The **first Pontryagin form** `-tr (R ∧ R) / 8π²` of the curvature `R` of a connection on the
tangent bundle.

See more: standard textbooks
Convention: `(R ∧ R)(v₁, v₂, v₃, v₄)` is the sum of `±R(vᵢ, vⱼ) R(vₖ, vₗ)` over the six shuffles, the product of endomorphisms being their composite; the summand `(tr R)² / 8π²` of the general formula is left out, which is zero for metric connections and exact for all others. -/
def pontryaginForm [FiniteDimensional ℝ E]
    (R : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    (x : M) : TangentSpace I x [⋀^Fin 4]→L[ℝ] ℝ :=
  -(1 / (8 * Real.pi ^ 2)) •
    (LinearMap.trace ℝ E ∘ₗ
      ContinuousLinearMap.coeLM ℝ).toContinuousLinearMap.compContinuousAlternatingMap
        (Manifold.wedgeForms (J := I) (A := E →L[ℝ] E) R R x)

end ComparisonTheorems.FramingNumber
