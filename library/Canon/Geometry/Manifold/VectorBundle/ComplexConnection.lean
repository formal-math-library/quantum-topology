/-
Connections on a smooth complex vector bundle.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Connections on a complex vector bundle

A connection on a smooth complex vector bundle `ζ` over a smooth manifold `M` is a complex linear
map `∇` from the smooth sections of `ζ` to the smooth one-forms with values in `ζ` which satisfies
the Leibniz rule `∇(f s) = df ⊗ s + f ∇ s` for complex-valued functions `f`.  A one-form with
values in `ζ`, a section of `τ_c^* ⊗ ζ` for the complexified cotangent bundle `τ_c^*`, is given at
each point `x` by a real linear map from the tangent space `T_x M` to the fibre `ζ_x`.

## Main definitions

* `ComplexVectorBundle.Connection I F V`: the connections on the complex vector bundle `V` with
  fibre `F`, built on Mathlib's `CovariantDerivative` for the underlying real vector bundle.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- A connection (Koszul connection) on a smooth complex vector bundle `V` over a smooth manifold
`M`.  The bundle `V`, with fibre the complex normed space `F`, is a complex vector bundle (its
trivialisations are complex linear) which is smooth as a real vector bundle.  A connection is a
covariant derivative `∇` of the underlying real vector bundle, in the sense of Mathlib: a map
from sections `s` of `V` to one-forms `∇ s` with values in `V`, additive and with
`∇(f s) = f ∇ s + df ⊗ s` for real functions `f`, at every point where `s` and `f` are
differentiable.  It is asked in addition that

* the Leibniz rule `∇(f s) = f ∇ s + df ⊗ s` holds for complex-valued functions `f`, at every
  point where `s` and `f` are differentiable, so that `∇` is complex linear;
* `∇` carries smooth sections of `V` to smooth one-forms with values in `V`.

The section `∇ s` is the covariant derivative of `s`, and `∇ s x v` is the derivative of `s` at
`x` in the direction of the tangent vector `v`.

See more: standard textbooks
Convention: a section of `τ_c^* ⊗ ζ` is given by real linear maps `T_x M → V x`; as for Mathlib's `CovariantDerivative`, `∇` acts on all sections and the rules are asked at the points where `s` and `f` are differentiable; the fibre `F` may be a Banach space. -/
structure ComplexVectorBundle.Connection [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V]
    [ContMDiffVectorBundle ∞ F V I] extends CovariantDerivative I F V where
  /-- The Leibniz rule for complex-valued functions. -/
  leibniz_complex {σ : Π x : M, V x} {f : M → ℂ} {x : M} (hσ : MDiffAt (T% σ) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) :
    toFun (f • σ) x = f x • toFun σ x + (mvfderiv I f x).smulRight (σ x)
  /-- Smooth sections go to smooth one-forms with values in the bundle. -/
  contMDiff : CovariantDerivative.ContMDiffCovariantDerivative toCovariantDerivative ∞
