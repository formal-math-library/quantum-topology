import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Matrix

section Esymm
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- `σ_k(A)`, the `k`-th elementary symmetric function of the eigenvalues of a square matrix `A`
over a commutative ring: the coefficient of `t^k` in `det(I + tA) = Σ_k t^k σ_k(A)`, which is
Mathlib's reversed characteristic polynomial `charpolyRev (-A) = det(I - t(-A))`. Thus `σ_0 = 1`,
`σ_1 = tr`, `σ_n = det` on `n × n` matrices and `σ_k = 0` for `k > n`; on `0 × 0` matrices
`σ_0 = 1` and every other `σ_k` is `0`. When the characteristic polynomial of `A` splits,
`σ_k(A) = e_k(λ_1, …, λ_n)`, the eigenvalues counted with multiplicity.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Bauer, Characteristic classes in topology, geometry, and algebra (lecture notes), §6.5,
before Lemma 6.5.1; Cohen, Bundles, Manifolds, and Homotopy; Cohen, Bundles, Homotopy, and
Manifolds.
Catalogue: ht-def-elementary-symmetric-polynomial-of-eigenvalues. -/
def esymmEigenvalues (k : ℕ) (A : Matrix ι ι R) : R :=
  (-A).charpolyRev.coeff k

end Esymm

/-- The total Chern class invariant polynomial `c(A) = det(I + A/2πi)` on `M_n(K)`, `K` a
`ℂ`-algebra, as a polynomial in the entries: the determinant of `I + (2πi)⁻¹ X` for the generic
matrix `X = [X_ij]` (`Matrix.mvPolynomialX`). Expanding, `c = Σ_k (2πi)^{-k} σ_k(X)`; evaluated on
the curvature matrix of a connection on a complex `n`-plane bundle it represents the total Chern
class `1 + c_1 + ⋯ + c_n`. For `n = 0` it is `1`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Bauer, Characteristic classes in topology, geometry, and algebra (lecture notes), proof of
Theorem 6.5.2; Nicolaescu, Notes on Seiberg-Witten Theory.
Catalogue: ht-def-chern-weil-total-chern-class-polynomial. -/
def totalChernPolynomial (ι K : Type*) [Fintype ι] [DecidableEq ι] [CommRing K] [Algebra ℂ K] :
    MvPolynomial (ι × ι) K :=
  (1 + algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • mvPolynomialX ι ι K).det

end Matrix

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂]

/-- The Whitney sum connection `∇₁ ⊕ ∇₂` on `ζ₁ ⊕ ζ₂ = ζ₁ ×ᵇ ζ₂`, given connections `∇₁` on `ζ₁`
and `∇₂` on `ζ₂`: `∇(s₁, s₂) = (∇₁ s₁, ∇₂ s₂)`. In a frame of `ζ₁ ⊕ ζ₂` made of local frames of the
summands its connection and curvature matrices are block diagonal, the blocks those of `∇₁` and
`∇₂`; for `ζ = ζ_1 ⊕ ⋯ ⊕ ζ_n` a sum of line bundles (the iterated binary sum) and local sections
`s_j` of `ζ_j`, the curvature matrix in the frame `s_1, …, s_n` is diagonal with `j`-th entry the
curvature of `∇_j`. The summands may have any rank.
Catalogue: ht-con-whitney-sum-connection. -/
def prod (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂) :
    CovariantDerivative I (F₁ × F₂) (V₁ ×ᵇ V₂) where
  toFun σ x := (cov₁ (fun y => (σ y).1) x).prod (cov₂ (fun y => (σ y).2) x)
  isCovariantDerivativeOnUniv := by
    have h₁ {σ : Π x : M, V₁ x × V₂ x} {x : M}
        (hσ : MDiffAt (fun y => TotalSpace.mk' (F₁ × F₂) (E := V₁ ×ᵇ V₂) y (σ y)) x) :
        MDiffAt (fun y => TotalSpace.mk' F₁ (E := V₁) y (σ y).1) x :=
      (mdifferentiableAt_section I (fun y => (σ y).1)).mpr
        ((ContinuousLinearMap.fst ℝ F₁ F₂).differentiable.comp_mdifferentiableAt
          ((mdifferentiableAt_section I σ).mp hσ))
    have h₂ {σ : Π x : M, V₁ x × V₂ x} {x : M}
        (hσ : MDiffAt (fun y => TotalSpace.mk' (F₁ × F₂) (E := V₁ ×ᵇ V₂) y (σ y)) x) :
        MDiffAt (fun y => TotalSpace.mk' F₂ (E := V₂) y (σ y).2) x :=
      (mdifferentiableAt_section I (fun y => (σ y).2)).mpr
        ((ContinuousLinearMap.snd ℝ F₁ F₂).differentiable.comp_mdifferentiableAt
          ((mdifferentiableAt_section I σ).mp hσ))
    exact
      { add := fun {σ σ' x} hσ hσ' _ => by
          change (cov₁ ((fun y => (σ y).1) + fun y => (σ' y).1) x).prod
              (cov₂ ((fun y => (σ y).2) + fun y => (σ' y).2) x) =
            (cov₁ (fun y => (σ y).1) x).prod (cov₂ (fun y => (σ y).2) x) +
              (cov₁ (fun y => (σ' y).1) x).prod (cov₂ (fun y => (σ' y).2) x)
          rw [cov₁.isCovariantDerivativeOnUniv.add (h₁ hσ) (h₁ hσ'),
            cov₂.isCovariantDerivativeOnUniv.add (h₂ hσ) (h₂ hσ')]
          refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_ <;>
            simp only [ContinuousLinearMap.prod_apply, add_apply, Prod.mk_add_mk]
        leibniz := fun {σ g x} hσ hg _ => by
          change (cov₁ (g • fun y => (σ y).1) x).prod (cov₂ (g • fun y => (σ y).2) x) =
            g x • (cov₁ (fun y => (σ y).1) x).prod (cov₂ (fun y => (σ y).2) x) + _
          rw [cov₁.isCovariantDerivativeOnUniv.leibniz (h₁ hσ) hg,
            cov₂.isCovariantDerivativeOnUniv.leibniz (h₂ hσ) hg]
          refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_ <;>
            simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
              ContinuousLinearMap.smulRight_apply, Prod.smul_mk, Prod.fst_add, Prod.smul_fst,
              Prod.snd_add, Prod.smul_snd] }

end CovariantDerivative

namespace ComplexCovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁]
  [∀ x, Module ℂ (V₁ x)] [∀ x, IsScalarTower ℝ ℂ (V₁ x)] [∀ x, ContinuousSMul ℂ (V₁ x)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂]
  [∀ x, Module ℂ (V₂ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)] [∀ x, ContinuousSMul ℂ (V₂ x)]

/-- The Whitney sum connection `∇₁ ⊕ ∇₂` on `ζ₁ ⊕ ζ₂ = ζ₁ ×ᵇ ζ₂` for connections `∇₁`, `∇₂` on
complex vector bundles `ζ₁`, `ζ₂`: the real sum connection `CovariantDerivative.prod`,
`∇(s₁, s₂) = (∇₁ s₁, ∇₂ s₂)`, which satisfies the Leibniz rule for complex-valued functions
because each summand does. This is the source's setting: for `ζ = ζ_1 ⊕ ⋯ ⊕ ζ_n` a sum of complex
line bundles (the iterated binary sum) and local sections `s_j` of `ζ_j`, the curvature matrix in
the frame `s_1, …, s_n` is diagonal with `j`-th entry the curvature of `∇_j`. The summands may have
any rank.
Catalogue: ht-con-whitney-sum-connection. -/
def prod (cov₁ : ComplexCovariantDerivative I F₁ V₁) (cov₂ : ComplexCovariantDerivative I F₂ V₂) :
    ComplexCovariantDerivative I (F₁ × F₂) (V₁ ×ᵇ V₂) where
  toCovariantDerivative := cov₁.toCovariantDerivative.prod cov₂.toCovariantDerivative
  leibniz_complex {σ f x} hσ hf := by
    have h₁ : MDiffAt (fun y => TotalSpace.mk' F₁ (E := V₁) y (σ y).1) x :=
      (mdifferentiableAt_section I (fun y => (σ y).1)).mpr
        ((ContinuousLinearMap.fst ℝ F₁ F₂).differentiable.comp_mdifferentiableAt
          ((mdifferentiableAt_section I σ).mp hσ))
    have h₂ : MDiffAt (fun y => TotalSpace.mk' F₂ (E := V₂) y (σ y).2) x :=
      (mdifferentiableAt_section I (fun y => (σ y).2)).mpr
        ((ContinuousLinearMap.snd ℝ F₁ F₂).differentiable.comp_mdifferentiableAt
          ((mdifferentiableAt_section I σ).mp hσ))
    change (cov₁.toFun (f • fun y => (σ y).1) x).prod (cov₂.toFun (f • fun y => (σ y).2) x) =
      f x • (cov₁.toFun (fun y => (σ y).1) x).prod (cov₂.toFun (fun y => (σ y).2) x) + _
    rw [cov₁.leibniz_complex h₁ hf, cov₂.leibniz_complex h₂ hf]
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_ <;>
      simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Prod.smul_mk, Prod.fst_add, Prod.smul_fst,
        Prod.snd_add, Prod.smul_snd]

end ComplexCovariantDerivative
