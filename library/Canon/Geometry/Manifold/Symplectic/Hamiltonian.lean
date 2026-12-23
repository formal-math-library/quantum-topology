import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.LinearAlgebra.Dual.Defs


open Set
open scoped Manifold ContDiff

noncomputable section

section Symplectic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The expression in the chart at `x` of a field `σ` of 2-forms on the tangent spaces of `M`:
the pullback of `σ` along the inverse of the extended chart at `x`, a field of 2-forms on the
model vector space (of interest on the range of the model with corners). -/
def Manifold.localTwoForm (σ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) :
    E → E [⋀^Fin 2]→L[ℝ] ℝ := fun y =>
  (σ ((extChartAt I x).symm y)).compContinuousLinearMap
    (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) y)

/-- A symplectic structure on a smooth manifold `M`: a smooth field `ω` of alternating 2-forms
on the tangent spaces of `M` that is closed, `dω = 0`, and nondegenerate: a tangent vector `v` at
a point `x` with `ω_x(v, w) = 0` for every `w` is zero.

See more: goldman-invariant-functions p.15
See more: goldman-symplectic-nature p.1
See more: goldman-symplectic-nature p.2
Convention: smoothness and closedness are read in the charts. Near each point `x` the form is
pulled back along the inverse of the chart at `x` (`Manifold.localTwoForm`); this 2-form on the
model space is asked to be smooth at the image of `x` and to have exterior derivative zero
there. The manifold may have boundary or corners, and any dimension. -/
structure SymplecticForm [IsManifold I ∞ M] where
  toFun : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  contDiffWithinAt : ∀ x, ContDiffWithinAt ℝ ∞ (Manifold.localTwoForm I M toFun x) (range I)
    (extChartAt I x x)
  closed : ∀ x, extDerivWithin (Manifold.localTwoForm I M toFun x) (range I)
    (extChartAt I x x) = 0
  nondegenerate : ∀ x (v : TangentSpace I x), (∀ w, toFun x ![v, w] = 0) → v = 0

namespace SymplecticForm

variable {I M} [IsManifold I ∞ M]

open Classical in
/-- The Hamiltonian vector field `H_ψ` of a function `ψ` on a symplectic manifold `(M, ω)`: the
vector field with `ω(H_ψ, Y) = dψ(Y)` for every `Y`. It is `ω⁻¹(dψ)`, for the map `v ↦ ω(v, ·)`
from tangent vectors to covectors.

See more: goldman-invariant-functions p.16
See more: goldman-invariant-functions p.2
Convention: at a point `x` where no tangent vector `v` has `ω(v, w) = dψ(w)` for every `w`, the
value is `0`. This happens only over an infinite-dimensional model space. Where `ψ` is not
differentiable, `dψ` is `0` (the default of `mfderiv`) and so is `H_ψ`. -/
def hamiltonianVectorField (σ : SymplecticForm I M) (ψ : M → ℝ) (x : M) : TangentSpace I x :=
  if h : ∃ v : TangentSpace I x, ∀ w, σ.toFun x ![v, w] = mfderiv I 𝓘(ℝ, ℝ) ψ x w then h.choose
  else 0

/-- The Poisson bracket `{ψ₁, ψ₂} = ω(H_ψ₁, H_ψ₂)` of two functions on a symplectic manifold
`(M, ω)`: the symplectic pairing of their Hamiltonian vector fields.

See more: goldman-invariant-functions p.3
Convention: as `ω(H_ψ, Y) = dψ(Y)`, the bracket is `{ψ₁, ψ₂} = dψ₁(H_ψ₂) = -dψ₂(H_ψ₁)`; on the
plane with `dx ∧ dy` it is `∂ₓψ₁ ∂ᵧψ₂ - ∂ᵧψ₁ ∂ₓψ₂`, and `{x, y} = 1`. The bracket is taken for
all functions on any symplectic manifold; at a point where a Hamiltonian vector field has its
default value `0`, the bracket is `0`. -/
def poissonBracket (σ : SymplecticForm I M) (ψ₁ ψ₂ : M → ℝ) : M → ℝ := fun x =>
  σ.toFun x ![σ.hamiltonianVectorField ψ₁ x, σ.hamiltonianVectorField ψ₂ x]

end SymplecticForm

end Symplectic
