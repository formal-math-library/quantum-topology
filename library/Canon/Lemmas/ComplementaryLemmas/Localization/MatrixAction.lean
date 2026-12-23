import Canon.Lemmas.ComplementaryLemmas.Localization.GradedDerivation
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Matrices as derivations of a polynomial ring

A square matrix acts on the span of the variables of a polynomial ring, and so on the polynomial
ring by a derivation of degree zero.  This is a map of Lie algebras.  For matrices of size two the
Casimir element of `sl₂` kills the fractions of degree zero.

## Main results

* `ComplementaryLemmas.Localization.matrixHom`: the map of Lie algebras.
* `ComplementaryLemmas.Localization.casimir_val`: the action of the Casimir element.
-/

universe u

noncomputable section

open HomogeneousLocalization MvPolynomial

namespace ComplementaryLemmas.Localization

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

section Matrix

variable {k : Type u} {n : Type} [CommRing k] [Fintype n]

/-- The derivation of the polynomial ring by which a matrix acts on the variables. -/
def matrixDerivation (A : Matrix n n k) : Derivation k (MvPolynomial n k) (MvPolynomial n k) :=
  mkDerivation k fun j ↦ ∑ i, C (A i j) * X i

/-- The action of a matrix on a variable. -/
@[simp] theorem matrixDerivation_X (A : Matrix n n k) (j : n) :
    matrixDerivation A (X j) = ∑ i, C (A i j) * X i := mkDerivation_X ..

/-- A matrix takes homogeneous polynomials to homogeneous polynomials of the same degree. -/
theorem isHomogeneous_matrixDerivation (A : Matrix n n k) {d : ℕ} {p : MvPolynomial n k}
    (hp : p.IsHomogeneous d) : (matrixDerivation A p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hd : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.1 hs)
  rw [matrixDerivation, mkDerivation_monomial]
  refine (homogeneousSubmodule n k d).smul_mem _ (IsHomogeneous.sum _ _ _ fun i hi ↦ ?_)
  have hi : 1 ≤ s i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  have h : s - Finsupp.single i 1 + Finsupp.single i 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi)
  have hd' : (s - Finsupp.single i 1).degree + 1 = d := by
    rw [← hd, ← congrArg Finsupp.degree h, map_add, Finsupp.degree_single]
  rw [← hd']
  refine (isHomogeneous_monomial _ rfl).mul (IsHomogeneous.sum _ _ _ fun j _ ↦ ?_)
  simpa using (isHomogeneous_C n (A j i)).mul (isHomogeneous_X k j)

/-- The composition of the actions of two matrices on the variables. -/
theorem matrixDerivation_matrixDerivation_X (A B : Matrix n n k) (j : n) :
    matrixDerivation A (matrixDerivation B (X j)) = ∑ i, C ((A * B) i j) * X i := by
  simp only [matrixDerivation_X, map_sum, Derivation.leibniz, derivation_C, mul_zero, add_zero,
    smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, C_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable [DecidableEq n]

variable (k n) in
/-- The action of matrices on the variables of the polynomial ring, as a map of Lie algebras. -/
def matrixHom : Matrix n n k →ₗ⁅k⁆ degreeZero (homogeneousSubmodule n k) where
  toFun A := ⟨matrixDerivation A, fun _ _ ↦ isHomogeneous_matrixDerivation A⟩
  map_add' A B := Subtype.ext <| derivation_ext fun j ↦ by
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c A := Subtype.ext <| derivation_ext fun j ↦ by
    simp [Finset.smul_sum, smul_eq_C_mul, mul_assoc]
  map_lie' {A B} := Subtype.ext <| derivation_ext fun j ↦ by
    change _ = ⁅matrixDerivation A, matrixDerivation B⁆ (X j)
    rw [Derivation.commutator_apply, matrixDerivation_matrixDerivation_X,
      matrixDerivation_matrixDerivation_X, ← Finset.sum_sub_distrib]
    simp [LieRing.of_associative_ring_bracket, sub_mul]

/-- The matrix with one entry in row `i` and column `j` acts as `xᵢ ∂ⱼ`. -/
theorem matrixDerivation_single (i j : n) :
    matrixDerivation (.single i j (1 : k)) = (X i : MvPolynomial n k) • pderiv j :=
  derivation_ext fun l ↦ by
    obtain rfl | h := eq_or_ne j l
    · simp [Matrix.single_apply, apply_ite]
    · simp [h, pderiv_X_of_ne h.symm]

omit [DecidableEq n] in
/-- The action of a difference of matrices. -/
theorem matrixDerivation_sub (A B : Matrix n n k) :
    matrixDerivation (A - B) = matrixDerivation A - matrixDerivation B :=
  derivation_ext fun l ↦ by simp [sub_mul]

end Matrix

variable {k : Type u} [CommRing k]

/-- The extension of a multiple of a derivation. -/
theorem localDerivation_mul_left {A : Type u} [CommRing A] [Algebra k A] (S : Submonoid A) (a : A)
    (D : Derivation k A A) (y : Localization S) :
    localDerivation S (a • D) y = algebraMap A _ a * localDerivation S D y := by
  have h : localDerivation S (a • D) = algebraMap A (Localization S) a • localDerivation S D :=
    derivation_localization_ext S fun b ↦ by
      simp [localDerivation_algebraMap, Algebra.smul_def]
  rw [h]
  rfl

/-- Euler's identity: the Euler field kills fractions of degree zero. -/
theorem euler_val {S : Submonoid (MvPolynomial (Fin 2) k)}
    (y : HomogeneousLocalization (homogeneousSubmodule (Fin 2) k) S) :
    algebraMap (MvPolynomial (Fin 2) k) _ (X 0) * localDerivation S (pderiv 0) y.val +
      algebraMap (MvPolynomial (Fin 2) k) _ (X 1) * localDerivation S (pderiv 1) y.val = 0 := by
  let D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
    (X 0 : MvPolynomial (Fin 2) k) • pderiv 0 + (X 1 : MvPolynomial (Fin 2) k) • pderiv 1
  have hD {d : ℕ} {p : MvPolynomial (Fin 2) k} (hp : p.IsHomogeneous d) : D p = d • p := by
    rw [← hp.sum_X_mul_pderiv, Fin.sum_univ_two]
    rfl
  have h : localDerivation S D y.val = 0 := by
    obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective y
    rw [HomogeneousLocalization.val_mk, localDerivation_mk, hD c.num.2, hD c.den.2, smul_mul_assoc,
      mul_smul_comm, sub_self, Localization.mk_zero]
  rw [← h, localDerivation_add, Derivation.add_apply, localDerivation_mul_left,
    localDerivation_mul_left]

/-- The Casimir element of `sl₂` kills fractions of degree zero. -/
theorem casimir_val {S : Submonoid (MvPolynomial (Fin 2) k)}
    (y : HomogeneousLocalization (homogeneousSubmodule (Fin 2) k) S) :
    localDerivation S (matrixDerivation (.single 0 0 1 - .single 1 1 1))
        (localDerivation S (matrixDerivation (.single 0 0 1 - .single 1 1 1)) y.val) +
      2 * (localDerivation S (matrixDerivation (.single 0 1 1))
          (localDerivation S (matrixDerivation (.single 1 0 1)) y.val) +
        localDerivation S (matrixDerivation (.single 1 0 1))
          (localDerivation S (matrixDerivation (.single 0 1 1)) y.val)) = 0 := by
  have hE := euler_val y
  have h₀ := congrArg (localDerivation S (pderiv 0)) hE
  have h₁ := congrArg (localDerivation S (pderiv 1)) hE
  have hX (i j : Fin 2) : localDerivation S (pderiv i)
      (algebraMap (MvPolynomial (Fin 2) k) _ (X j)) = if i = j then 1 else 0 := by
    rw [localDerivation_algebraMap, pderiv_X, Pi.single_apply]
    split_ifs <;> simp_all
  have hsub (D D' : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
      (z : Localization S) : localDerivation S (D - D') z =
        localDerivation S D z - localDerivation S D' z := by
    have h : localDerivation S (D - D') = localDerivation S D - localDerivation S D' :=
      derivation_localization_ext S fun a ↦ by simp [localDerivation_algebraMap]
    exact DFunLike.congr_fun h z
  rw [matrixDerivation_sub, matrixDerivation_single, matrixDerivation_single,
    matrixDerivation_single, matrixDerivation_single]
  simp only [hsub, localDerivation_mul_left, map_sub, map_add, Derivation.leibniz, hX,
    smul_eq_mul, map_zero] at h₀ h₁ ⊢
  simp only [Fin.isValue, if_true, zero_ne_one, one_ne_zero, if_false, mul_one, mul_zero,
    add_zero] at h₀ h₁ ⊢
  linear_combination algebraMap (MvPolynomial (Fin 2) k) _ (X 0) * h₀ +
    algebraMap (MvPolynomial (Fin 2) k) _ (X 1) * h₁ + 2 * hE

end ComplementaryLemmas.Localization
