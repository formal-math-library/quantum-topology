import Canon.Algebra.Algebra.HomToBase
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Tests for `AlgHomToBase`
-/

namespace AlgHomToBase

open Polynomial

/-- `Hom_{k-Alg}(k[X], k)` is in bijection with `k`: a homomorphism is evaluation at the image
of `X`. -/
noncomputable def polynomialEquiv (k : Type*) [CommRing k] : AlgHomToBase k k[X] ≃ k where
  toFun φ := φ X
  invFun a := Polynomial.aeval a
  left_inv φ := Polynomial.algHom_ext (by simp)
  right_inv a := by simp

/-- Evaluation at `2` is the element of `Hom_{ℚ-Alg}(ℚ[X], ℚ)` sending `X² + 1` to `5`. -/
theorem polynomialEquiv_symm_two_apply :
    (polynomialEquiv ℚ).symm 2 (X ^ 2 + 1 : ℚ[X]) = 5 := by
  simp [polynomialEquiv]
  norm_num

/-- Distinct points of `k` give distinct elements of `Hom_{k-Alg}(k[X], k)`. -/
theorem polynomialEquiv_symm_injective (k : Type*) [CommRing k] :
    Function.Injective (polynomialEquiv k).symm :=
  (polynomialEquiv k).symm.injective

/-- The only element of `Hom_{k-Alg}(k, k)` is the identity. -/
theorem apply_self {k : Type*} [CommRing k] (φ : AlgHomToBase k k) (a : k) : φ a = a := by
  simpa using φ.commutes a

/-- Complex conjugation is a ring homomorphism of `ℂ`, yet no element of `Hom_{ℂ-Alg}(ℂ, ℂ)` is
complex conjugation: elements are linear over the ground ring. -/
theorem ne_conj_complex (φ : AlgHomToBase ℂ ℂ) : φ Complex.I ≠ (starRingEnd ℂ) Complex.I := by
  rw [apply_self, Complex.conj_I]
  intro h
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h
  simp at h2

/-- `Hom_{ℝ-Alg}(ℂ, ℝ)` is empty: the image of `i` would be a real square root of `-1`. -/
theorem isEmpty_real_complex : IsEmpty (AlgHomToBase ℝ ℂ) := by
  refine ⟨fun φ => ?_⟩
  have h : φ Complex.I * φ Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (φ Complex.I)]

/-- `Hom_{ℚ-Alg}(M₂(ℚ), ℚ)` is empty: a homomorphism to a commutative ring kills the
commutator `E₁₂E₂₁ - E₂₁E₁₂`, whose square is the identity. -/
theorem isEmpty_matrix : IsEmpty (AlgHomToBase ℚ (Matrix (Fin 2) (Fin 2) ℚ)) := by
  refine ⟨fun φ => ?_⟩
  have hc : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) =
      !![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hs : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) * !![1, 0; 0, -1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h0 : φ !![1, 0; 0, -1] = 0 := by
    rw [hc, map_sub, map_mul, map_mul, mul_comm, sub_self]
  have h1 : φ !![1, 0; 0, -1] * φ !![1, 0; 0, -1] = 1 := by
    rw [← map_mul, hs, map_one]
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-- Every element of `Hom_{k-Alg}(R, k)` is onto `k`: it sends `a • 1` to `a`. -/
theorem surjective {k R : Type*} [CommRing k] [Ring R] [Algebra k R] (φ : AlgHomToBase k R) :
    Function.Surjective φ :=
  fun a => ⟨algebraMap k R a, by simp⟩

/-- Over a field, the kernel of an element of `Hom_{k-Alg}(R, k)` is a maximal ideal of a
commutative algebra `R`. -/
theorem ker_isMaximal {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (φ : AlgHomToBase k R) : (RingHom.ker (φ : R →+* k)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (φ : R →+* k) (surjective φ)

/-- Two elements of `Hom_{k-Alg}(k[X], k)` with the same value on `X` are equal. -/
theorem ext_polynomial {k : Type*} [CommRing k] (φ ψ : AlgHomToBase k k[X]) (h : φ X = ψ X) :
    φ = ψ :=
  Polynomial.algHom_ext h

end AlgHomToBase
