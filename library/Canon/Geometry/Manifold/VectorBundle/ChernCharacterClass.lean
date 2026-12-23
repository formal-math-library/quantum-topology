/-
The Chern character and the Todd class of a complex vector bundle with a connection.
-/
import Canon.Geometry.Manifold.VectorBundle.ChernWeilForm
import Canon.Manifold.DeRham
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.Bernoulli

/-!
# The Chern character and the Todd class

For a smooth complex vector bundle with a connection `∇` of curvature `R`, put `Ω = iR/2π`.  The
two forms `Tr exp Ω` and `det (Ω / (1 - exp (-Ω)))` are Chern-Weil forms, of invariant power series
cut off above the degree that survives on the manifold.  Their classes in the complex de Rham
cohomology `ℂ ⊗ H*(M; ℝ)` are the Chern character and the Todd class of the bundle.

## Main definitions

* `Matrix.chernCharacterPolynomial ι d`, `Matrix.toddPolynomial ι d`: helpers, the two power
  series up to the power `d` of the matrix.
* `ExteriorAlgebra.formValue q v`: helper, the value on `v` of the component of degree `q`.
* `ComplexVectorBundle.Connection.IsComplexChernWeilClass`: helper, the complex class of a form.
* `ComplexVectorBundle.Connection.IsChernCharacter`: the Chern character.
* `ComplexVectorBundle.Connection.IsToddClass`: the Todd class.
-/

open Bundle
open scoped Manifold ContDiff TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Matrix

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- `Tr exp (iX/2π)` up to the power `d` of the generic matrix `X`:
`∑_{k ≤ d} (i/2π)^k / k! · Tr X^k`. -/
def chernCharacterPolynomial (d : ℕ) : MvPolynomial (ι × ι) ℂ :=
  ∑ k ∈ Finset.range (d + 1),
    ((Complex.I / (2 * Real.pi)) ^ k / k.factorial) • (mvPolynomialX ι ι ℂ ^ k).trace

/-- `det ((iX/2π) / (1 - exp (-iX/2π)))` with the series `x / (1 - e⁻ˣ) = ∑ B'ₖ xᵏ / k!`,
`B'₁ = 1/2`, cut off above the power `d` of the generic matrix `X`. -/
def toddPolynomial (d : ℕ) : MvPolynomial (ι × ι) ℂ :=
  (∑ k ∈ Finset.range (d + 1),
    ((bernoulli' k : ℂ) * (Complex.I / (2 * Real.pi)) ^ k / k.factorial) •
      mvPolynomialX ι ι ℂ ^ k).det

end Matrix

/-- The value on the vectors `v` of the component of degree `q` of an element of the exterior
algebra of the complex-valued one-forms on `T`: the product `φ_1 ⋯ φ_q` takes the value
`det (φ_j (v_i))`, and the products of another length the value zero. -/
def ExteriorAlgebra.formValue {T : Type*} [AddCommGroup T] [Module ℝ T] {q : ℕ} (v : Fin q → T) :
    ExteriorAlgebra ℂ (T →ₗ[ℝ] ℂ) →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.liftAlternating (Function.update 0 q
    (Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun i => LinearMap.applyₗ' ℂ (v i))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} [Fintype ι]

namespace ComplexVectorBundle.Connection

/-- The family `c`, one element of `ℂ ⊗ H^q(M; ℝ)` in each degree, is the class of the Chern-Weil
form `P(K)`: in each degree the form is `α + i β` with closed real forms `α`, `β`, and `c q` is
`1 ⊗ [α] + i ⊗ [β]`. -/
def IsComplexChernWeilClass (cov : ComplexVectorBundle.Connection I F V)
    (P : MvPolynomial (ι × ι) ℂ) (c : (q : ℕ) → ℂ ⊗[ℝ] Manifold.deRhamCohomology I M q) : Prop :=
  ∃ θ, cov.IsChernWeilForm P θ ∧
    ∃ α β : (q : ℕ) → LinearMap.ker (Manifold.extDerivLinear I M q),
      (∀ (q : ℕ) (x : M) (v : Fin q → TangentSpace I x),
        ExteriorAlgebra.formValue v (θ x) = (α q).1.1 x v + Complex.I * (β q).1.1 x v) ∧
      ∀ q, c q = (1 : ℂ) ⊗ₜ[ℝ] (Submodule.Quotient.mk (α q) : Manifold.deRhamCohomology I M q) +
        Complex.I ⊗ₜ[ℝ] (Submodule.Quotient.mk (β q) : Manifold.deRhamCohomology I M q)

variable (ι) [DecidableEq ι]

/-- The **Chern character** `ch(V) ∈ H^ev(M; ℂ)` of a complex vector bundle `V` whose fibres have
bases indexed by `ι`, computed with the connection `∇` of curvature `R`: the class of the closed
form `Tr exp (iR/2π)`, a finite sum since forms of positive degree are nilpotent.

See more: teleman-five-lectures-tft p.8
See more: teleman-five-lectures-tft p.8
Convention: `Ω = iR/2π` (the page's sign); smooth bundles, any complex connection, the page's holomorphic bundle with a hermitian one being a case; that the class is the same for all connections is not asserted; `H^q(M; ℂ)` is `ℂ ⊗ H^q(M; ℝ)`, one class in each degree. -/
def IsChernCharacter (cov : ComplexVectorBundle.Connection I F V)
    (c : (q : ℕ) → ℂ ⊗[ℝ] Manifold.deRhamCohomology I M q) : Prop :=
  cov.IsComplexChernWeilClass (Matrix.chernCharacterPolynomial ι (Module.finrank ℝ E)) c

/-- The **Todd class** of a complex vector bundle `V` whose fibres have bases indexed by `ι`,
computed with the connection `∇` of curvature `R`: the class of `det (Ω / (1 - exp (-Ω)))` for
`Ω = iR/2π`.  The Todd class of a complex manifold `M` is that of its tangent bundle.

See more: teleman-five-lectures-tft p.8
See more: teleman-five-lectures-tft p.8
Convention: the class `Td` of any smooth complex bundle, which the page uses with `V = TX`; `Ω = iR/2π`; any complex connection, a hermitian one being a case; that the class is the same for all connections is not asserted; `H^q(M; ℂ)` is `ℂ ⊗ H^q(M; ℝ)`. -/
def IsToddClass (cov : ComplexVectorBundle.Connection I F V)
    (c : (q : ℕ) → ℂ ⊗[ℝ] Manifold.deRhamCohomology I M q) : Prop :=
  cov.IsComplexChernWeilClass (Matrix.toddPolynomial ι (Module.finrank ℝ E)) c

end ComplexVectorBundle.Connection
