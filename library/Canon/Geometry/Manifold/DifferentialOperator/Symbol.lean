/-
Principal symbols of differential operators, ellipticity, and families of symbols.
-/
import Canon.Geometry.Manifold.DifferentialOperator
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.VectorBundle.Hom

/-!
# Principal symbols and ellipticity

A symbol of degree `m` from `V` to `W` gives, at each point `x` and for each cotangent vector `ξ`
at `x`, a linear map `σ x ξ : V x → W x`.

* `Manifold.IsPrincipalSymbol m D σ`: `σ` is the principal symbol of the operator `D` of order
  `m`, read from the values of `D` on `fᵐ • s` at the zeros of `f`.
* `Manifold.IsEllipticSymbol σ`: every `σ x ξ` with `ξ ≠ 0` is bijective.
* `Manifold.IsEllipticOperator m D`: `D` is a differential operator of order `m` with elliptic
  principal symbol.
* `Manifold.IsContinuousSymbolFamily m σ`: a family of principal symbols of degree `m`, homogeneous
  polynomials in the cotangent vector, that depends continuously on the parameter and the point.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]

section Operators

variable [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- `σ` is the principal symbol of degree `m` of the operator `D`: at a point `x`, for a smooth
real function `f` vanishing at `x` and a smooth section `s`, one has
`D (fᵐ • s) (x) = m! • σ x (df_x) (s x)`. For an operator of order at most `m` this fixes `σ` and
in coordinates it is `σ x ξ = ∑_{|α| = m} ξ^α A_α(x)`.

See more: bohn-intro-sw-3-manifolds p.121
Original citation: Lawson, Michelsohn, Spin geometry.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, §10.1, Proposition 10.1.7 and Definition
10.1.12; Bär and Ballmann, Guide to boundary value problems for Dirac-type operators,
arXiv:1307.3021, Section 1.2; Wikipedia, Differential operator
Convention: the symbol carries no power of the imaginary unit, as in Bohn's appendix (Lawson–Michelsohn's differs by the constant factor iᵐ), and it is defined over the real and the complex numbers alike. -/
def IsPrincipalSymbol (m : ℕ) (D : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W)
    (σ : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)) : Prop :=
  ∀ (x : M) (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯), f x = 0 → ∀ s : contMDiffSections I 𝕜 F V,
    (D (contMDiffSections.smulFun (f ^ m) s)).1 x =
      (m.factorial : 𝕜) • σ x (mvfderiv I f x) (s.1 x)

/-- The symbol `σ` is elliptic: for every point `x` and every non-zero cotangent vector `ξ` at
`x`, the linear map `σ x ξ` is bijective.

See more: bohn-intro-sw-3-manifolds p.122
Original citation: Lawson, Michelsohn, Spin geometry.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 10.1.13; Bär and Ballmann, Guide
to boundary value problems for Dirac-type operators, arXiv:1307.3021, Section 1.3; Schnell, Complex
Manifolds -/
def IsEllipticSymbol (σ : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)) : Prop :=
  ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ), ξ ≠ 0 → Function.Bijective (σ x ξ)

/-- `D` is an elliptic differential operator of order `m`: it is a differential operator of order
at most `m` whose principal symbol of degree `m` is elliptic.

See more: bohn-intro-sw-3-manifolds p.122
Original citation: Lawson, Michelsohn, Spin geometry.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 10.1.13; Bär and Ballmann, Guide
to boundary value problems for Dirac-type operators, arXiv:1307.3021, Section 1.3; Schnell, Complex
Manifolds -/
def IsEllipticOperator (m : ℕ)
    (D : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W) : Prop :=
  IsDifferentialOperator m D ∧ ∃ σ, IsPrincipalSymbol m D σ ∧ IsEllipticSymbol σ

end Operators

end Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)]

/-- A continuous family, over the space `P`, of principal symbols of degree `m` from `V` to `W`:
each `σ p x ξ` is a homogeneous polynomial of degree `m` in the cotangent vector `ξ`, as the
principal symbols `∑_{|α| = m} ξ^α A_α(x)` of differential operators are, and `σ p x ξ v` is
continuous in `p`, `x`, `ξ` and the vector `v` of `V x` together. Homogeneous polynomials are the
restrictions of multilinear maps to the diagonal.

See more: bohn-intro-sw-3-manifolds p.121
Original citation: Lawson, Michelsohn, Spin geometry.
See more: Wikipedia, Differential operator; Wernli, Lecture Notes on Spin Geometry, arXiv:1911.09766,
Definition 3.1.10
See more: standard textbooks
Convention: a family is continuous in the parameter and the point together; smoothness in the point is not asked. -/
@[nolint unusedArguments]
def IsContinuousSymbolFamily [IsManifold I ∞ M] [FiberBundle F V] [VectorBundle 𝕜 F V]
    [FiberBundle F' W] [VectorBundle 𝕜 F' W] {P : Type*} [TopologicalSpace P] (m : ℕ)
    (σ : P → ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)) : Prop :=
  (∀ p x, ∃ T : MultilinearMap ℝ (fun _ : Fin m => TangentSpace I x →L[ℝ] ℝ) (V x →ₗ[𝕜] W x),
      ∀ ξ, σ p x ξ = T fun _ => ξ) ∧
    Continuous fun q : P × TotalSpace ((E →L[ℝ] ℝ) × F)
        ((fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x) ×ᵇ V) =>
      TotalSpace.mk' F' q.2.1 (σ q.1 q.2.1 q.2.2.1 q.2.2.2)

end Manifold
