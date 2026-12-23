/-
The Wilson loop observable of a gauge field: the trace, in a representation of the Lie algebra, of
the holonomy once around a closed contour.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Canon.Manifold.ConnectionHolonomy

/-!
# The Wilson loop observable

Let `M` be a smooth manifold of finite dimension, `𝔤` a real Lie algebra and `A` a gauge field on
`M`: a one-form on `M` with values in `𝔤`.  Let `ρ` be a representation of `𝔤` by complex
matrices, and `Γ : [a, b] → M` a closed contour, a smooth path with `Γ a = Γ b`.  Applying `ρ` to
the values of `A` gives the one-form `A_ρ = ρ ∘ A` with values in matrices; in a basis `T_a` of
`𝔤`, if `A = ∑ A^a T_a` then `A_ρ = ∑ A^a ρ (T_a)`.  The Wilson loop observable is the complex
number

`W_ρ (Γ) = Tr (P exp ∮_Γ A_ρ)`,

the trace of the path-ordered exponential of `A_ρ` once around `Γ`: the value at `b` of the
solution `k` of `k' t = k t * A_ρ (Γ' t)` with `k a = 1`.  With this order of the product, the
trace does not change when `A_ρ` is replaced by `g⁻¹ A_ρ g + g⁻¹ dg`, for a map `g` from `M` to
the invertible matrices.  The solution `k` is the holonomy of `A_ρ` along `Γ`
(`Manifold.IsHolonomy`) taken in the opposite of the algebra of matrices, in which the product of
`X` and `Y` is `Y * X`: this is how `Gauge.representationForm` gives `A_ρ`.

## Main definitions

* `Gauge.representationForm I ρ A`: the matrix-valued one-form `A_ρ = ρ ∘ A`, with its values in
  the opposite algebra.
* `Gauge.IsWilsonLoop I A ρ a b Γ w`: the complex number `w` is the Wilson loop observable of the
  gauge field `A` along the closed contour `Γ : [a, b] → M` in the representation `ρ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Gauge

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The one-form `A_ρ = ρ ∘ A` with values in complex matrices, for a one-form `A` on the
manifold `M` with values in the real Lie algebra `𝔤` and a representation `ρ` of `𝔤` by
matrices: at the point `x` it sends the tangent vector `v` to the matrix `ρ (A v)`.  The matrix
is taken in the opposite of the algebra of matrices, in which the product of `X` and `Y` is
`Y * X`.  The form is continuous on each tangent space, these being of finite dimension. -/
def representationForm (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ) (A : (x : M) → TangentSpace I x →ₗ[ℝ] 𝔤)
    (x : M) : TangentSpace I x →L[ℝ] (Matrix ι ι ℂ)ᵐᵒᵖ :=
  (LinearMap.toContinuousLinearMap
    (show E →ₗ[ℝ] (Matrix ι ι ℂ)ᵐᵒᵖ from
      (MulOpposite.opLinearEquiv ℝ : Matrix ι ι ℂ ≃ₗ[ℝ] (Matrix ι ι ℂ)ᵐᵒᵖ).toLinearMap ∘ₗ
        (ρ : 𝔤 →ₗ[ℝ] Matrix ι ι ℂ) ∘ₗ A x) : E →L[ℝ] (Matrix ι ι ℂ)ᵐᵒᵖ)

/-- The complex number `w` is the Wilson loop observable `W_ρ (Γ) = Tr (P exp ∮_Γ A_ρ)` of the
gauge field `A` along the closed contour `Γ` in the representation `ρ`.  Here `A` is a one-form
on the manifold `M` with values in the real Lie algebra `𝔤`, the representation `ρ` is a
homomorphism of Lie algebras from `𝔤` to the complex matrices with rows and columns indexed by
`ι`, and the contour is the path `Γ : [a, b] → M`, with `Γ a = Γ b`.  The matrix-valued one-form
`A_ρ = ρ ∘ A` has a path-ordered exponential `k` along `Γ`, the solution of
`k' t = k t * A_ρ (Γ' t)` on `[a, b]` with `k a = 1`; and `w` is the trace of the matrix `k b`,
the path-ordered exponential once around the contour.  The map `k` is given as the holonomy `h`
of `A_ρ` along `Γ` in the sense of `Manifold.IsHolonomy`, for which `a < b` and `Γ` is smooth on
`[a, b]`, with values in the opposite of the algebra of matrices: there the equation
`h' t = A_ρ (Γ' t) * h t` of the holonomy is the equation of `k`.

See more: alekseev-grosse-schomerus-i p.4
See more: alekseev-grosse-schomerus-i p.5
See more: gukov-a-polynomial p.3; alekseev-grosse-schomerus-i p.4
Convention: the contour is a path `Γ` on `a ≤ t ≤ b` with `Γ a = Γ b`; path ordering puts later times to the right, `k' = k A_ρ`, so the source's gauge transformations `g⁻¹ A g + g⁻¹ dg` keep `w`; no number is the Wilson loop when no such `k` exists; `A` need not be smooth; `M` has any dimension. -/
def IsWilsonLoop [IsManifold I ∞ M] (A : (x : M) → TangentSpace I x →ₗ[ℝ] 𝔤)
    (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ) (a b : ℝ) (Γ : ℝ → M) (w : ℂ) : Prop :=
  Γ a = Γ b ∧ ∃ h : ℝ → (Matrix ι ι ℂ)ᵐᵒᵖ,
    Manifold.IsHolonomy I (representationForm I ρ A) a b Γ h ∧
      w = Matrix.trace (MulOpposite.unop (h b))

end Gauge
