import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.ChernClass
import Mathlib.RingTheory.Polynomial.Vieta

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace ChernWeilChernClassSanity

section Esymm
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- `σ_1(A) = tr A`: the first elementary symmetric function of the eigenvalues is the trace
(characterisation, easiest instance).
Catalogue: ht-def-elementary-symmetric-polynomial-of-eigenvalues. -/
theorem esymmEigenvalues_one (A : Matrix ι ι R) : Matrix.esymmEigenvalues 1 A = A.trace := by
  simp [Matrix.esymmEigenvalues]

/-- `σ_n(A) = det A` for an `n × n` matrix: the top elementary symmetric function of the
eigenvalues is their product (characterisation).
Catalogue: ht-def-elementary-symmetric-polynomial-of-eigenvalues. -/
theorem esymmEigenvalues_card (A : Matrix ι ι R) :
    Matrix.esymmEigenvalues (Fintype.card ι) A = A.det := by
  nontriviality R
  rw [Matrix.esymmEigenvalues, ← Matrix.reverse_charpoly, Polynomial.coeff_reverse,
    Matrix.charpoly_natDegree_eq_dim, Polynomial.revAt_le le_rfl, Nat.sub_self]
  have h := Matrix.det_eq_sign_charpoly_coeff (-A)
  rw [Matrix.det_neg] at h
  exact ((isUnit_one.neg.pow _).mul_left_cancel h).symm

/-- On a diagonal matrix `diag(d_1, …, d_n)`, whose eigenvalues are the `d_i`, `σ_k` is the
elementary symmetric function `e_k(d_1, …, d_n)` for every `k ≤ n` (agreement with
`Multiset.esymm`).
Catalogue: ht-def-elementary-symmetric-polynomial-of-eigenvalues. -/
theorem esymmEigenvalues_diagonal (d : ι → R) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Matrix.esymmEigenvalues k (Matrix.diagonal d) = (Finset.univ.val.map d).esymm k := by
  nontriviality R
  rw [Matrix.esymmEigenvalues, ← Matrix.reverse_charpoly, Polynomial.coeff_reverse,
    Matrix.charpoly_natDegree_eq_dim, Polynomial.revAt_le hk, Matrix.diagonal_neg,
    Matrix.charpoly_diagonal]
  simp only [map_neg, sub_neg_eq_add]
  rw [Finset.prod_eq_multiset_prod, Multiset.prod_X_add_C_coeff' _ d
    (by rw [Finset.card_val, Finset.card_univ]; exact Nat.sub_le _ _),
    Finset.card_val, Finset.card_univ, Nat.sub_sub_self hk]

end Esymm

section TotalChern

/-- Evaluating `I + c X` at the matrix `A` gives `I + c A`. -/
theorem mapMatrix_eval_one_add_smul {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (A : Matrix ι ι K) (c : K) :
    (MvPolynomial.eval fun ij : ι × ι => A ij.1 ij.2).mapMatrix
      (1 + c • Matrix.mvPolynomialX ι ι K) = 1 + c • A := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [MvPolynomial.smul_eval]
  · simp [Matrix.one_apply_ne h, MvPolynomial.smul_eval]

/-- For a `1 × 1` matrix `[a]` (the curvature of a complex line bundle), `c([a]) = 1 + a/2πi`,
matching `c_1 = a_1(Ω)/2πi`.
Catalogue: ht-def-chern-weil-total-chern-class-polynomial. -/
theorem eval_totalChernPolynomial_fin_one (a : ℂ) :
    MvPolynomial.eval (fun ij : Fin 1 × Fin 1 => !![a] ij.1 ij.2)
      (Matrix.totalChernPolynomial (Fin 1) ℂ) = 1 + a / (2 * Real.pi * Complex.I) := by
  rw [Matrix.totalChernPolynomial, RingHom.map_det, mapMatrix_eval_one_add_smul,
    Matrix.det_fin_one, div_eq_inv_mul]
  simp

/-- `c` is an invariant polynomial, `c(XY) = c(YX)`, so it is a legitimate input of the Chern–Weil
construction (characterisation).
Catalogue: ht-def-chern-weil-total-chern-class-polynomial. -/
theorem isInvariantPolynomial_totalChernPolynomial {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] [Algebra ℂ K] :
    Matrix.IsInvariantPolynomial (Matrix.totalChernPolynomial ι K) := by
  intro X Y
  rw [Matrix.totalChernPolynomial, RingHom.map_det, RingHom.map_det, mapMatrix_eval_one_add_smul,
    mapMatrix_eval_one_add_smul, ← smul_mul_assoc, ← mul_smul_comm]
  exact Matrix.det_one_add_mul_comm _ _

/-- On a diagonal matrix `diag(a_1, …, a_n)` (the curvature of a Whitney sum of line bundles with
the sum connection), `c = Π_j (1 + a_j/2πi)`: the total Chern class is multiplicative
(characterisation, the Whitney product formula at the level of forms).
Catalogue: ht-def-chern-weil-total-chern-class-polynomial. -/
theorem eval_totalChernPolynomial_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    MvPolynomial.eval (fun ij : ι × ι => Matrix.diagonal d ij.1 ij.2)
      (Matrix.totalChernPolynomial ι ℂ) = ∏ i, (1 + d i / (2 * Real.pi * Complex.I)) := by
  rw [Matrix.totalChernPolynomial, RingHom.map_det, mapMatrix_eval_one_add_smul,
    ← Matrix.det_diagonal]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [div_eq_inv_mul]
  · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]

end TotalChern

section Whitney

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
  (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂)

/-- On a section `(s, 0)` of the first summand, the curvature of `∇₁ ⊕ ∇₂` is `(K_{∇₁} s, 0)`: the
first summand is preserved and the curvature is block diagonal with first block that of `∇₁`
(characterisation; for line bundles, the diagonal curvature matrix of the source).
Catalogue: ht-con-whitney-sum-connection. -/
theorem curvature_prod_fst [VectorBundle ℝ F₁ V₁] [VectorBundle ℝ F₂ V₂]
    (X Y : Π x : M, TangentSpace I x) (σ₁ : Π x : M, V₁ x) :
    (cov₁.prod cov₂).extDerivOneForm
        ((cov₁.prod cov₂) (fun y => ((σ₁ y, 0) : V₁ y × V₂ y))) X Y =
      fun x => ((cov₁.extDerivOneForm (cov₁ σ₁) X Y x, 0) : V₁ x × V₂ x) := by
  have hp (σ : Π y : M, V₁ y × V₂ y) (y : M) : (cov₁.prod cov₂) σ y =
      (cov₁ (fun z => (σ z).1) y).prod (cov₂ (fun z => (σ z).2) y) := rfl
  have h0 : cov₂ (fun _ => 0) = 0 := cov₂.zero
  funext x
  simp [CovariantDerivative.extDerivOneForm, hp, h0]

/-- On a section `(0, s)` of the second summand, the curvature of `∇₁ ⊕ ∇₂` is `(0, K_{∇₂} s)`
(characterisation: the second diagonal block is the curvature of `∇₂`).
Catalogue: ht-con-whitney-sum-connection. -/
theorem curvature_prod_snd [VectorBundle ℝ F₁ V₁] [VectorBundle ℝ F₂ V₂]
    (X Y : Π x : M, TangentSpace I x) (σ₂ : Π x : M, V₂ x) :
    (cov₁.prod cov₂).extDerivOneForm
        ((cov₁.prod cov₂) (fun y => ((0, σ₂ y) : V₁ y × V₂ y))) X Y =
      fun x => ((0, cov₂.extDerivOneForm (cov₂ σ₂) X Y x) : V₁ x × V₂ x) := by
  have hp (σ : Π y : M, V₁ y × V₂ y) (y : M) : (cov₁.prod cov₂) σ y =
      (cov₁ (fun z => (σ z).1) y).prod (cov₂ (fun z => (σ z).2) y) := rfl
  have h0 : cov₁ (fun _ => 0) = 0 := cov₁.zero
  funext x
  simp [CovariantDerivative.extDerivOneForm, hp, h0]

end Whitney

section ComplexWhitney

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
  (cov₁ : ComplexCovariantDerivative I F₁ V₁) (cov₂ : ComplexCovariantDerivative I F₂ V₂)

/-- For complex connections `∇₁`, `∇₂` on `ζ₁`, `ζ₂` and, at a point `x`, frames `s₁` of `ζ₁` and
`s₂` of `ζ₂` of one vector each (line bundles), the curvature matrix of the complex Whitney sum
`∇₁ ⊕ ∇₂` in the frame `(s₁, 0), (0, s₂)` is diagonal, with `j`-th entry the `1 × 1` curvature
matrix of `∇_j` in the frame `s_j` (characterisation: the source's statement).
Catalogue: ht-con-whitney-sum-connection. -/
theorem curvatureMatrix_complex_prod [VectorBundle ℝ F₁ V₁] [VectorBundle ℝ F₂ V₂]
    (s₁ : Π x : M, V₁ x) (s₂ : Π x : M, V₂ x) {x : M}
    (hli₁ : LinearIndependent ℂ fun _ : Fin 1 => s₁ x)
    (hsp₁ : ⊤ ≤ Submodule.span ℂ (Set.range fun _ : Fin 1 => s₁ x))
    (hli₂ : LinearIndependent ℂ fun _ : Fin 1 => s₂ x)
    (hsp₂ : ⊤ ≤ Submodule.span ℂ (Set.range fun _ : Fin 1 => s₂ x))
    (hli : LinearIndependent ℂ fun i : Fin 2 =>
      ![fun y => ((s₁ y, 0) : V₁ y × V₂ y), fun y => ((0, s₂ y) : V₁ y × V₂ y)] i x)
    (hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun i : Fin 2 =>
      ![fun y => ((s₁ y, 0) : V₁ y × V₂ y), fun y => ((0, s₂ y) : V₁ y × V₂ y)] i x))
    (X Y : Π x : M, TangentSpace I x) :
    (Matrix.of fun i j => (Module.Basis.mk hli hsp).repr
        ((cov₁.prod cov₂).toCovariantDerivative.extDerivOneForm
          ((cov₁.prod cov₂).toCovariantDerivative
            (![fun y => ((s₁ y, 0) : V₁ y × V₂ y), fun y => ((0, s₂ y) : V₁ y × V₂ y)] i))
          X Y x) j) =
      Matrix.diagonal
        ![(Module.Basis.mk hli₁ hsp₁).repr (cov₁.toCovariantDerivative.extDerivOneForm
            (cov₁.toCovariantDerivative s₁) X Y x) 0,
          (Module.Basis.mk hli₂ hsp₂).repr (cov₂.toCovariantDerivative.extDerivOneForm
            (cov₂.toCovariantDerivative s₂) X Y x) 0] := by
  set b := Module.Basis.mk hli hsp
  set b₁ := Module.Basis.mk hli₁ hsp₁
  set b₂ := Module.Basis.mk hli₂ hsp₂
  have e₁ : cov₁.toCovariantDerivative.extDerivOneForm
        (cov₁.toCovariantDerivative s₁) X Y x =
      b₁.repr (cov₁.toCovariantDerivative.extDerivOneForm
        (cov₁.toCovariantDerivative s₁) X Y x) 0 • s₁ x := by
    conv_lhs => rw [← b₁.sum_repr (cov₁.toCovariantDerivative.extDerivOneForm
        (cov₁.toCovariantDerivative s₁) X Y x)]
    simp [b₁]
  have e₂ : cov₂.toCovariantDerivative.extDerivOneForm
        (cov₂.toCovariantDerivative s₂) X Y x =
      b₂.repr (cov₂.toCovariantDerivative.extDerivOneForm
        (cov₂.toCovariantDerivative s₂) X Y x) 0 • s₂ x := by
    conv_lhs => rw [← b₂.sum_repr (cov₂.toCovariantDerivative.extDerivOneForm
        (cov₂.toCovariantDerivative s₂) X Y x)]
    simp [b₂]
  have k₁ : (cov₁.prod cov₂).toCovariantDerivative.extDerivOneForm
      ((cov₁.prod cov₂).toCovariantDerivative (fun y => ((s₁ y, 0) : V₁ y × V₂ y))) X Y x =
      b₁.repr (cov₁.toCovariantDerivative.extDerivOneForm
        (cov₁.toCovariantDerivative s₁) X Y x) 0 • b 0 := by
    rw [show (cov₁.prod cov₂).toCovariantDerivative =
      cov₁.toCovariantDerivative.prod cov₂.toCovariantDerivative from rfl,
      curvature_prod_fst, Module.Basis.mk_apply]
    dsimp only
    conv_lhs => rw [e₁]
    simp
  have k₂ : (cov₁.prod cov₂).toCovariantDerivative.extDerivOneForm
      ((cov₁.prod cov₂).toCovariantDerivative (fun y => ((0, s₂ y) : V₁ y × V₂ y))) X Y x =
      b₂.repr (cov₂.toCovariantDerivative.extDerivOneForm
        (cov₂.toCovariantDerivative s₂) X Y x) 0 • b 1 := by
    rw [show (cov₁.prod cov₂).toCovariantDerivative =
      cov₁.toCovariantDerivative.prod cov₂.toCovariantDerivative from rfl,
      curvature_prod_snd, Module.Basis.mk_apply]
    dsimp only
    conv_lhs => rw [e₂]
    simp
  have r₁ : b.repr ((cov₁.prod cov₂).toCovariantDerivative.extDerivOneForm
      ((cov₁.prod cov₂).toCovariantDerivative (fun y => ((s₁ y, 0) : V₁ y × V₂ y))) X Y x) =
      Finsupp.single 0 (b₁.repr (cov₁.toCovariantDerivative.extDerivOneForm
        (cov₁.toCovariantDerivative s₁) X Y x) 0) := by
    rw [k₁, map_smul, b.repr_self, Finsupp.smul_single_one]
  have r₂ : b.repr ((cov₁.prod cov₂).toCovariantDerivative.extDerivOneForm
      ((cov₁.prod cov₂).toCovariantDerivative (fun y => ((0, s₂ y) : V₁ y × V₂ y))) X Y x) =
      Finsupp.single 1 (b₂.repr (cov₂.toCovariantDerivative.extDerivOneForm
        (cov₂.toCovariantDerivative s₂) X Y x) 0) := by
    rw [k₂, map_smul, b.repr_self, Finsupp.smul_single_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · erw [r₁, Finsupp.single_eq_same, Matrix.diagonal_apply_eq]; rfl
  · erw [r₁]; simp
  · erw [r₂]; simp
  · erw [r₂, Finsupp.single_eq_same, Matrix.diagonal_apply_eq]; rfl

end ComplexWhitney

end ChernWeilChernClassSanity
