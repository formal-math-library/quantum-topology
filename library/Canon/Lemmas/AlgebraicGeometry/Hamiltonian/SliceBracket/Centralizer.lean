/-
Polynomial families of matrices that commute with the matrices of the slice of `SL₃`.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.ComputeDegree

/-!
# The centraliser of the slice of `SL₃`

The matrices `(0 1 0; a 0 1; b a 0)` have the eigenvalues `x` with `b = x³ - 2 a x`, so a polynomial
family of invertible matrices that commute with them gives a polynomial in `a` and `x` without
zeros, which is constant.

## Main definitions

* `HamiltonianSlice.sliceMatrix`: the matrices of the slice.

## Main results

* `HamiltonianSlice.exists_eq_smul_one_of_commute`: such a family of determinant one is a constant
  multiple of the unit matrix.
-/

noncomputable section

open Matrix

namespace HamiltonianSlice

section
open Polynomial

/-- The powers `1`, `X`, `X²` are independent over the polynomials in a cubic. -/
theorem eq_zero_of_comp_cubic {K : Type*} [Field K] {q A B C : K[X]} (hq : q.natDegree = 3)
    (h : A.comp q * X ^ 2 + B.comp q * X + C.comp q = 0) : A = 0 ∧ B = 0 := by
  have hd : ∀ P : K[X], (P.comp q).natDegree = P.natDegree * 3 := fun P ↦ by
    rw [natDegree_comp, hq]
  have hne : ∀ P : K[X], P ≠ 0 → P.comp q ≠ 0 := fun P hP h0 ↦ by
    rcases comp_eq_zero_iff.1 h0 with h1 | ⟨-, h1⟩
    · exact hP h1
    · rw [h1, natDegree_C] at hq
      omega
  have h1 : B ≠ 0 → (B.comp q * X).natDegree = B.natDegree * 3 + 1 := fun hB ↦ by
    rw [natDegree_mul_X (hne B hB), hd]
  have hA : A = 0 := by
    by_contra hA
    have h2 : (A.comp q * X ^ 2).natDegree = A.natDegree * 3 + 2 := by
      rw [natDegree_mul_X_pow _ (hne A hA), hd]
    rw [add_assoc, add_eq_zero_iff_eq_neg] at h
    rw [h, natDegree_neg] at h2
    by_cases hB : B = 0
    · rw [hB, zero_comp, zero_mul, zero_add, hd] at h2
      omega
    · rcases lt_or_gt_of_ne (show (B.comp q * X).natDegree ≠ (C.comp q).natDegree by
        rw [h1 hB, hd]; omega) with h3 | h3
      · rw [natDegree_add_eq_right_of_natDegree_lt h3, hd] at h2
        omega
      · rw [natDegree_add_eq_left_of_natDegree_lt h3, h1 hB] at h2
        omega
  refine ⟨hA, ?_⟩
  by_contra hB
  rw [hA, zero_comp, zero_mul, zero_add, add_eq_zero_iff_eq_neg] at h
  have h2 := h1 hB
  rw [h, natDegree_neg, hd] at h2
  omega

end

section Commute

variable {A : Type*} [CommRing A]

/-- The matrix of the slice of `SL₃` with given parameters. -/
def sliceMatrix (p : Fin 2 → A) : Matrix (Fin 3) (Fin 3) A :=
  !![0, 1, 0; p 0, 0, 1; p 1, p 0, 0]

/-- A matrix that commutes with one of the slice is determined by its first row. -/
theorem eq_of_commute {p : Fin 2 → A} {H : Matrix (Fin 3) (Fin 3) A}
    (hc : sliceMatrix p * H = H * sliceMatrix p) :
    H = !![H 0 0, H 0 1, H 0 2; H 0 1 * p 0 + H 0 2 * p 1, H 0 0 + H 0 2 * p 0, H 0 1;
      H 0 1 * p 1 + H 0 2 * p 0 ^ 2, H 0 1 * p 0 + H 0 2 * p 1, H 0 0] := by
  have e := fun i j ↦ congrFun (congrFun hc i) j
  simp only [sliceMatrix, Matrix.mul_apply, Fin.sum_univ_three] at e
  have h10 := e 0 0
  have h11 := e 0 1
  have h12 := e 0 2
  have h20 := e 1 0
  have h21 := e 1 1
  have h22 := e 1 2
  simp at h10 h11 h12 h20 h21 h22
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h11, h12]
  · linear_combination h20 + p 0 * h11 + p 1 * h12
  · linear_combination h21 + h10 + p 0 * h12
  · linear_combination h22 + h11

/-- A row vector with eigenvalue `x` stays one. -/
theorem vecMul_of_commute {x a : A} {H : Matrix (Fin 3) (Fin 3) A}
    (hc : sliceMatrix ![a, x ^ 3 - 2 * a * x] * H = H * sliceMatrix ![a, x ^ 3 - 2 * a * x]) :
    ![x ^ 2 - a, x, 1] ᵥ* H =
      ((x ^ 2 - a) * H 0 2 + x * H 0 1 + H 0 0) • ![x ^ 2 - a, x, 1] := by
  rw [eq_of_commute hc]
  ext j
  fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_three] <;> ring

end Commute

open MvPolynomial

/-- A polynomial family of matrices of determinant one that commute with the matrices of the slice
is a constant multiple of the unit matrix. -/
theorem exists_eq_smul_one_of_commute {H : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) ℂ)}
    (hc : sliceMatrix X * H = H * sliceMatrix X) (hd : H.det = 1) :
    ∃ u : ℂ, H = (C u : MvPolynomial (Fin 2) ℂ) • 1 := by
  let r : ℂ → MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ := fun a ↦
    aeval ![Polynomial.C a, Polynomial.X]
  have hz : ∀ a : ℂ, r a (H 0 2) = 0 ∧ r a (H 0 1) = 0 := fun a ↦ by
    let x : Polynomial ℂ := Polynomial.X
    let q : Polynomial ℂ := x ^ 3 - 2 * Polynomial.C a * x
    let f : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ := aeval ![Polynomial.C a, q]
    have hq : q.natDegree = 3 := by
      rw [show q = Polynomial.X ^ 3 - Polynomial.C (2 * a) * Polynomial.X by
        rw [map_mul, map_ofNat]]
      compute_degree!
    have hf : ∀ s, f s = (r a s).comp q := fun s ↦ by
      have h : f = (Polynomial.aeval q).comp (r a) :=
        algHom_ext fun i ↦ by fin_cases i <;> simp [f, r]
      exact DFunLike.congr_fun h s
    have hs : (sliceMatrix X).map f = sliceMatrix ![Polynomial.C a, q] := by
      ext1 i j
      fin_cases i <;> fin_cases j <;> simp [sliceMatrix, f]
    have hv := vecMul_of_commute (x := x) (a := Polynomial.C a) (H := H.map f) (by
      rw [← hs, ← Matrix.map_mul, hc, Matrix.map_mul])
    have hU : IsUnit ((x ^ 2 - Polynomial.C a) * f (H 0 2) + x * f (H 0 1) + f (H 0 0)) := by
      have h2 := congrArg (· ᵥ* H.adjugate.map f) hv
      simp only [vecMul_vecMul, smul_vecMul, ← Matrix.map_mul, mul_adjugate, hd, one_smul] at h2
      rw [Matrix.map_one _ (map_zero _) (map_one _), vecMul_one] at h2
      exact IsUnit.of_mul_eq_one _ (congrFun h2 2).symm
    obtain ⟨u, -, hu⟩ := Polynomial.isUnit_iff.1 hU
    refine eq_zero_of_comp_cubic (C := r a (H 0 0) - Polynomial.C a * r a (H 0 2) - Polynomial.C u)
      hq ?_
    rw [Polynomial.sub_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.C_comp, ← hf, ← hf, ← hf, hu]
    ring
  have h0 : ∀ s, (∀ a, r a s = 0) → s = 0 := fun s hs ↦ MvPolynomial.funext fun y ↦ by
    have h : aeval y = (Polynomial.aeval (y 1)).comp (r (y 0)) :=
      algHom_ext fun i ↦ by fin_cases i <;> simp [r]
    rw [map_zero, ← MvPolynomial.aeval_eq_eval, h, AlgHom.comp_apply, hs, map_zero]
  have hH : H = H 0 0 • 1 := by
    rw [eq_of_commute hc, h0 _ fun a ↦ (hz a).1, h0 _ fun a ↦ (hz a).2]
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hH, det_smul, det_one, mul_one] at hd
  obtain ⟨u, -, hu⟩ := isUnit_iff_eq_C_of_isReduced.1
    (IsUnit.of_mul_eq_one _ ((pow_succ' _ _).symm.trans hd))
  exact ⟨u, by rw [← hu, ← hH]⟩

end HamiltonianSlice

end
