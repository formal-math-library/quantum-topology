import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.LinearAlgebra.Trace

open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Orientation

section Surface

variable [Fact (Module.finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))

/-- The Dolbeault operator `∂` on an oriented two-dimensional inner product space: the
complex-linear part `∂A(Y) = ½ (A Y − i A (i Y))` of a real-linear endomorphism `A`, where `i` is
the counter-clockwise rotation by a right angle (`Orientation.rightAngleRotation`). Applied to
`A = ∇X_x` this is `∂X` at `x`. The result does not change when the orientation is reversed.
See more: Thurston, The geometry and topology of three-manifolds, p. 293, prose.
Catalogue: qt-def-dolbeault-operators. -/
noncomputable def del (A : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  (2 : ℝ)⁻¹ • (A - (o.rightAngleRotation.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ A ∘ₗ
    (o.rightAngleRotation.toLinearEquiv : V →ₗ[ℝ] V))

/-- The Dolbeault operator `∂̄` on an oriented two-dimensional inner product space: the
conjugate-linear part `∂̄A(Y) = ½ (A Y + i A (i Y))` of a real-linear endomorphism `A`, where `i`
is the counter-clockwise rotation by a right angle. Applied to `A = ∇X_x` this is `∂̄X` at `x`.
See more: Thurston, The geometry and topology of three-manifolds, p. 293, prose.
Catalogue: qt-def-dolbeault-operators. -/
noncomputable def delBar (A : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  (2 : ℝ)⁻¹ • (A + (o.rightAngleRotation.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ A ∘ₗ
    (o.rightAngleRotation.toLinearEquiv : V →ₗ[ℝ] V))

end Surface

section ThreeDim

variable [Fact (Module.finrank ℝ V = 3)] (o : Orientation ℝ V (Fin 3))

/-- The curl of a real-linear endomorphism `A` (the covariant derivative `∇X_x` of a vector field)
of an oriented three-dimensional inner product space:
`curl A = ∑_{i ∈ ℤ/3} (⟪A eᵢ, eᵢ₊₁⟫ − ⟪A eᵢ₊₁, eᵢ⟫) eᵢ₊₂`, computed in the positively oriented
orthonormal frame `o.finOrthonormalBasis`. It is the vector `c` with `∇ᵃ_Y X = ½ c × Y`.
See more: Thurston, The geometry and topology of three-manifolds, p. 291, prose.
Catalogue: qt-def-curl. -/
noncomputable def curl (A : V →ₗ[ℝ] V) : V :=
  let e := o.finOrthonormalBasis three_pos (Fact.out : Module.finrank ℝ V = 3)
  ∑ i : Fin 3, (⟪A (e i), e (i + 1)⟫_ℝ - ⟪A (e (i + 1)), e i⟫_ℝ) • e (i + 2)

end ThreeDim

end Orientation

namespace LinearMap

variable [FiniteDimensional ℝ V]

/-- The trace-free part `∇ˢ₀X = ∇ˢX − (1/n) tr(∇ˢX) I` of the symmetric part
`∇ˢX = ½ (A + A*)` (Mathlib's `selfAdjointPart ℝ A`) of an endomorphism `A = ∇X_x` of an
`n`-dimensional real inner product space. The source's `1/3` is the case `n = 3`; in dimension
zero every endomorphism is zero and so is this one.
See more: Thurston, The geometry and topology of three-manifolds, pp. 292-293, prose.
Catalogue: qt-def-trace-free-part-of-the-symmetric-covariant-derivative. -/
noncomputable def traceFreeSymmPart (A : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  (selfAdjointPart ℝ A : V →ₗ[ℝ] V) -
    (LinearMap.trace ℝ V (selfAdjointPart ℝ A) / Module.finrank ℝ V) • LinearMap.id

/-- The decomposition `∇X = ∇ᵃX + (1/n)(tr ∇X) I + ∇ˢ₀X` of an endomorphism `A = ∇X_x` of an
`n`-dimensional real inner product space. The three components are the rotation (the
antisymmetric part, Mathlib's `skewAdjointPart ℝ A`), the dilation rate `(1/n) tr A`, and the
shear (the trace-free symmetric part). On a surface `n = 2`, which gives the source's
`½ (trace ∇X) I`.
See more: Thurston, The geometry and topology of three-manifolds, p. 293, prose.
Catalogue: qt-def-decomposition-of-the-covariant-derivative-on-a-surface. -/
noncomputable def rotationDilationShear (A : V →ₗ[ℝ] V) :
    skewAdjoint (V →ₗ[ℝ] V) × ℝ × (V →ₗ[ℝ] V) :=
  (skewAdjointPart ℝ A, LinearMap.trace ℝ V A / Module.finrank ℝ V, A.traceFreeSymmPart)

end LinearMap

namespace Complex

/-- The Wirtinger derivative `f_z = ½ (f_x − i f_y)` of `f : ℂ → ℂ` at `z`, where
`f_x = df(1)` and `f_y = df(i)` are the derivatives along `x` and `y`, read off the real derivative
`df = fderiv ℝ f z`. It is zero where `f` is not real-differentiable.
See more: Thurston, The geometry and topology of three-manifolds, p. 293, prose (Notational remark).
Catalogue: qt-not-wirtinger-derivatives. -/
noncomputable def wirtingerDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)

/-- The conjugate Wirtinger derivative `f_z̄ = ½ (f_x + i f_y)` of `f : ℂ → ℂ` at `z`.
See more: Thurston, The geometry and topology of three-manifolds, p. 293, prose (Notational remark).
Catalogue: qt-not-wirtinger-derivatives. -/
noncomputable def wirtingerDerivConj (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

/-- The form `∂f = f_z dz` at `z`, the real-linear map `v ↦ f_z v`. It is the complex-linear part
of `df`.
See more: Thurston, The geometry and topology of three-manifolds, p. 293, prose (Notational remark).
Catalogue: qt-not-wirtinger-derivatives. -/
noncomputable def del (f : ℂ → ℂ) (z : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.mulLeft ℝ (wirtingerDeriv f z)

/-- The form `∂̄f = f_z̄ dz̄` at `z`, the real-linear map `v ↦ f_z̄ v̄`. It is the conjugate-linear
part of `df`.
See more: Thurston, The geometry and topology of three-manifolds, p. 293, prose (Notational remark).
Catalogue: qt-not-wirtinger-derivatives. -/
noncomputable def delBar (f : ℂ → ℂ) (z : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.mulLeft ℝ (wirtingerDerivConj f z) ∘ₗ conjAe.toLinearMap

end Complex
