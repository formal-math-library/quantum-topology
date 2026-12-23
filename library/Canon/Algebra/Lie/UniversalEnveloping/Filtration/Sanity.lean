import Canon.Algebra.Lie.UniversalEnveloping.Filtration
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Polynomial.Derivation

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

open Polynomial UniversalEnvelopingAlgebra
open scoped TensorProduct Matrix

namespace Module.End

section General

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- Characterisation: the multiplication `b ↦ a b` is an `A`-linear endomorphism, so
`Algebra.lmul R A` embeds `A` into `End_A(A)`.
Catalogue: rt-con-endomorphism-lie-algebra-end-k-linear-endomorphisms-end. -/
theorem lmul_mem_selfLinearSubalgebra (a : A) :
    Algebra.lmul R A a ∈ selfLinearSubalgebra R A := by
  intro b c
  simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
  exact mul_left_comm a b c

/-- Characterisation: every `T ∈ End_A(A)` is multiplication by `T 1` (`End_A(A) ≅ A`).
Catalogue: rt-con-endomorphism-lie-algebra-end-k-linear-endomorphisms-end. -/
theorem eq_lmul_apply_one {T : Module.End R A} (hT : T ∈ selfLinearSubalgebra R A) :
    T = Algebra.lmul R A (T 1) := by
  refine LinearMap.ext fun b => ?_
  have h : T (b * 1) = b * T 1 := hT b 1
  rw [mul_one] at h
  rw [h, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_comm]

/-- Degenerate case `A = R`: every `R`-linear endomorphism of `R` is `R`-linear, so
`End_A(A) = End_k(A)`.
Catalogue: rt-con-endomorphism-lie-algebra-end-k-linear-endomorphisms-end. -/
theorem selfLinearSubalgebra_self_eq_top : selfLinearSubalgebra R R = ⊤ :=
  eq_top_iff.2 fun T _ => by
    intro a b
    rw [← smul_eq_mul, map_smul, smul_eq_mul]

end General

section Polynomial

variable (R : Type u) [CommRing R]

/-- For `A = R[X]`, the endomorphism `b ↦ X b` lies in `End_A(A)` and corresponds to
`X ∈ A`: it is `Algebra.lmul R R[X] X`, and its value on `1` is `X`.
Catalogue: rt-con-endomorphism-lie-algebra-end-k-linear-endomorphisms-end. -/
theorem lmul_X_test :
    Algebra.lmul R R[X] X ∈ selfLinearSubalgebra R R[X] ∧
      (∀ b : R[X], Algebra.lmul R R[X] X b = X * b) ∧ Algebra.lmul R R[X] X 1 = X := by
  refine ⟨lmul_mem_selfLinearSubalgebra R R[X] X, fun b => ?_, ?_⟩
  · rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
  · rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one]

/-- Non-instance: `d/dX` is `R`-linear but not `R[X]`-linear (`R ≠ 0`), so `End_A(A) ≠ End_k(A)`.
Catalogue: rt-con-endomorphism-lie-algebra-end-k-linear-endomorphisms-end. -/
theorem derivative_not_mem [Nontrivial R] :
    (derivative : R[X] →ₗ[R] R[X]) ∉ selfLinearSubalgebra R R[X] := by
  intro h
  have h1 : derivative (X * 1 : R[X]) = X * derivative 1 := h X 1
  rw [mul_one, derivative_X, derivative_one, mul_zero] at h1
  exact one_ne_zero h1

/-- Test for the bracket of `End_k(A)` (commutator `ST - TS`, this sign): in `End_R(R[X])`,
`[X ·, d/dX] = -1`.
Catalogue: rt-con-endomorphism-lie-algebra-end-k-linear-endomorphisms-end. -/
theorem lie_lmul_X_derivative :
    ⁅Algebra.lmul R R[X] X, (derivative : R[X] →ₗ[R] R[X])⁆ = -1 := by
  refine LinearMap.ext fun f => ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', LinearMap.mul_apply',
    derivative_mul, derivative_X, one_mul, LinearMap.neg_apply, Module.End.one_apply]
  abel

end Polynomial

end Module.End

namespace UniversalEnvelopingAlgebra

section General

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Degenerate case: `F_0 U(g) = R · 1`.
Catalogue: rt-con-pbw-filtration. -/
theorem standardFiltration_zero : standardFiltration R L 0 = 1 := by
  rw [standardFiltration, pow_zero]

/-- Characterisation: `F_1 U(g) ⊇ R · 1 + ι(g)`: it contains `1` and every `ι x`.
Catalogue: rt-con-pbw-filtration. -/
theorem one_mem_and_ι_mem_standardFiltration_one :
    (1 : UniversalEnvelopingAlgebra R L) ∈ standardFiltration R L 1 ∧
      ∀ x : L, ι R x ∈ standardFiltration R L 1 := by
  rw [standardFiltration, pow_one]
  exact ⟨Submodule.mem_sup_left (Submodule.mem_one.2 ⟨1, map_one _⟩),
    fun x => Submodule.mem_sup_right (LinearMap.mem_range_self _ x)⟩

/-- Characterisation: the filtration is multiplicative, `F_p · F_q ⊆ F_{p+q}`.
Catalogue: rt-con-pbw-filtration. -/
theorem standardFiltration_mul_le (p q : ℕ) :
    standardFiltration R L p * standardFiltration R L q ≤ standardFiltration R L (p + q) := by
  rw [standardFiltration, standardFiltration, standardFiltration, pow_add]

variable (A : Type w) [CommRing A] [Algebra R A]

/-- Characterisation (`F_0 U° = O_X`): `A ⊗ F_0 U(g)` is the `A`-span of `1 ⊗ 1`.
Catalogue: rt-con-pbw-filtration. -/
theorem standardFiltrationBaseChange_zero :
    standardFiltrationBaseChange R L A 0 = Submodule.span A {(1 : A) ⊗ₜ[R] 1} := by
  rw [standardFiltrationBaseChange, standardFiltration, pow_zero, Submodule.one_eq_span,
    Submodule.baseChange_span, Set.image_singleton]
  rfl

/-- Characterisation (`F_1 U° ⊇ O_X ⊗ g`): `a ⊗ ι x ∈ A ⊗ F_1 U(g)`.
Catalogue: rt-con-pbw-filtration. -/
theorem tmul_ι_mem_standardFiltrationBaseChange_one (a : A) (x : L) :
    a ⊗ₜ[R] ι R x ∈ standardFiltrationBaseChange R L A 1 :=
  Submodule.tmul_mem_baseChange_of_mem a ((one_mem_and_ι_mem_standardFiltration_one R L).2 x)

end General

section Line

variable (R : Type u) [CommRing R]

/-- The Lie homomorphism `R → R[X]`, `r ↦ r X`, from the one-dimensional abelian Lie
algebra `R` into the commutative algebra `R[X]`. -/
noncomputable def lineToPoly : R →ₗ⁅R⁆ R[X] :=
  { LinearMap.toSpanSingleton R R[X] X with
    map_lie' := by
      intro a b
      simp only [LieRing.of_associative_ring_bracket]
      rw [mul_comm a b, sub_self, mul_comm, sub_self]
      exact map_zero (LinearMap.toSpanSingleton R R[X] X) }

/-- Non-instance: `ι 1 ∉ F_0 U(g)` for the line `g = R` (`R ≠ 0`): the filtration is not shifted.
Catalogue: rt-con-pbw-filtration. -/
theorem ι_one_not_mem_standardFiltration_zero [Nontrivial R] :
    ι R (1 : R) ∉ standardFiltration R R 0 := by
  intro h
  rw [standardFiltration, pow_zero] at h
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 h
  have h1 := congrArg (fun u => (lift R (lineToPoly R) u).coeff 1) hr
  have hι : lift R (lineToPoly R) (ι R (1 : R)) = (1 : R) • X := by rw [lift_ι_apply]; rfl
  simp only [AlgHom.commutes, hι, one_smul, algebraMap_eq, coeff_C, coeff_X_one] at h1
  exact zero_ne_one h1

/-- The line `R` acting on `R[X]` by `r ↦ r d/dX`. -/
noncomputable def lineDerivative : R →ₗ⁅R⁆ Derivation R R[X] R[X] :=
  { LinearMap.toSpanSingleton R (Derivation R R[X] R[X]) derivative' with
    map_lie' := by
      intro a b
      show ⁅a, b⁆ • (derivative' : Derivation R R[X] R[X]) = ⁅a • derivative', b • derivative'⁆
      have hab : ⁅a, b⁆ = (0 : R) := by
        rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
      rw [hab, zero_smul]
      ext f
      simp only [Derivation.coe_zero, Pi.zero_apply, coeff_zero, smul_lie, Derivation.coe_smul,
        Pi.smul_apply, Derivation.commutator_apply, derivative'_apply, derivative_X,
        Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero, sub_self] }

end Line

section Differentiation

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
  (A : Type w) [CommRing A] [Algebra R A]

/-- Characterisation: `τ(ι x)` is the vector field `α(x)` of `x`, acting on `A`.
Catalogue: rt-con-differentiation-homomorphism-u. -/
theorem differentiation_ι (α : L →ₗ⁅R⁆ Derivation R A A) (x : L) (a : A) :
    differentiation R L A α (ι R x) a = α x a := by
  rw [differentiation, lift_ι_apply]; rfl

/-- Degenerate case: for the zero action, `τ(ι x) = 0` (so `τ` factors through the counit).
Catalogue: rt-con-differentiation-homomorphism-u. -/
theorem differentiation_zero_ι (x : L) : differentiation R L A 0 (ι R x) = 0 := by
  refine LinearMap.ext fun a => ?_
  rw [differentiation_ι]; rfl

end Differentiation

section DifferentiationLine

variable (R : Type u) [CommRing R]

/-- Computation: for the line acting on `R[X]` by `d/dX`, `τ(ι 1)(X) = 1` and
`τ((ι 1)²)(X²) = 2` (`τ` is multiplicative: `(d/dX)²(X²) = 2`).
Catalogue: rt-con-differentiation-homomorphism-u. -/
theorem differentiation_lineDerivative :
    differentiation R R R[X] (lineDerivative R) (ι R 1) X = 1 ∧
      differentiation R R R[X] (lineDerivative R) (ι R 1 * ι R 1) (X ^ 2) = C 2 := by
  have hD : lineDerivative R 1 = (derivative' : Derivation R R[X] R[X]) := one_smul R _
  constructor
  · rw [differentiation_ι, hD]
    exact derivative_X
  · rw [map_mul, Module.End.mul_apply, differentiation_ι, differentiation_ι, hD]
    show derivative (derivative (X ^ 2 : R[X])) = C 2
    rw [derivative_X_sq, derivative_C_mul_X]

end DifferentiationLine

end UniversalEnvelopingAlgebra

namespace LieAlgebra

section General

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Degenerate case: the fixed subalgebra of the identity is all of `g`.
Catalogue: rt-def-symmetric-subalgebra. -/
theorem fixedSubalgebra_refl : fixedSubalgebra (LieEquiv.refl : L ≃ₗ⁅R⁆ L) = ⊤ :=
  LieSubalgebra.ext _ _ fun x => iff_of_true (LieEquiv.refl_apply x) trivial

/-- Degenerate case decided: `g` itself is a symmetric subalgebra (the trivial involution counts).
Catalogue: rt-def-symmetric-subalgebra. -/
theorem isSymmetric_top : (⊤ : LieSubalgebra R L).IsSymmetric :=
  ⟨LieEquiv.refl, fun _ => rfl, (fixedSubalgebra_refl R L).symm⟩

end General

section Matrix

variable (n : Type v) [Fintype n] [DecidableEq n] (R : Type u) [CommRing R]

/-- The involution `X ↦ -Xᵀ` of `gl_n = Matrix n n R`. -/
def negTranspose : Matrix n n R ≃ₗ⁅R⁆ Matrix n n R where
  toFun A := -Aᵀ
  invFun A := -Aᵀ
  map_add' A B := by rw [Matrix.transpose_add, neg_add]
  map_smul' c A := by rw [Matrix.transpose_smul, smul_neg]; rfl
  map_lie' {A B} := by
    show -(⁅A, B⁆ᵀ) = ⁅-Aᵀ, -Bᵀ⁆
    rw [Matrix.lie_transpose, neg_lie, lie_neg, neg_neg, lie_skew]
  left_inv A := by simp only [Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]
  right_inv A := by simp only [Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]

/-- Test (in `gl_n`): the fixed subalgebra of `X ↦ -Xᵀ` is `so_n = {X | Xᵀ = -X}`.
Catalogue: rt-def-symmetric-subalgebra. -/
theorem fixedSubalgebra_negTranspose :
    fixedSubalgebra (negTranspose n R) = LieAlgebra.Orthogonal.so n R := by
  refine LieSubalgebra.ext _ _ fun A => ?_
  rw [LieAlgebra.Orthogonal.mem_so]
  exact neg_eq_iff_eq_neg

/-- `so_n` is a symmetric subalgebra of `gl_n`, for the involution `X ↦ -Xᵀ`.
Catalogue: rt-def-symmetric-subalgebra. -/
theorem isSymmetric_so : (LieAlgebra.Orthogonal.so n R).IsSymmetric :=
  ⟨negTranspose n R,
    fun A => by
      show -(-Aᵀ)ᵀ = A
      rw [Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg],
    (fixedSubalgebra_negTranspose n R).symm⟩

/-- Non-instance: the root vector `e = E₀₁` of `sl₂` is not fixed by `X ↦ -Xᵀ` (`R ≠ 0`).
Catalogue: rt-def-symmetric-subalgebra. -/
theorem e_not_mem_fixedSubalgebra_negTranspose [Nontrivial R] :
    Matrix.of ![![0, 1], ![0, 0]] ∉ fixedSubalgebra (negTranspose (Fin 2) R) := by
  intro h
  have h' : -(Matrix.of ![![(0 : R), 1], ![0, 0]])ᵀ = Matrix.of ![![0, 1], ![0, 0]] := h
  have h01 := congrFun (congrFun h' 0) 1
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.neg_apply,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, neg_zero, zero_ne_one] at h01

end Matrix

end LieAlgebra

