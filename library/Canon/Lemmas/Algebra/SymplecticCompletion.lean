/-
A metaboliser completed to a symplectic frame.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Symplectic completion of a metaboliser

If an integer form `S` vanishes on the first half of a frame `P` on which `S - Sᵀ` is unimodular,
that half is the second half of a frame on which `S - Sᵀ` is standard symplectic.

## Main results

* `Matrix.exists_symplectic_of_isotropic`: the frame.
* `Matrix.exists_symplectic_even_diag`: such a frame with even squares on the first half.
-/

open scoped Matrix

noncomputable section

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- A skew matrix with zero diagonal is `X - Xᵀ` for its strictly upper triangular part `X`. -/
theorem exists_sub_transpose_eq [LinearOrder κ] {K : Matrix κ κ ℤ} (h : Kᵀ = -K) :
    ∃ X : Matrix κ κ ℤ, X - Xᵀ = K := by
  refine ⟨of fun i j => if i < j then K i j else 0, ?_⟩
  ext i j
  have hK : K j i = -K i j := congrFun (congrFun h i) j
  rw [sub_apply, transpose_apply, of_apply, of_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [if_pos hlt, if_neg hlt.not_gt, sub_zero]
  · rw [if_neg (lt_irrefl i), sub_self]
    omega
  · rw [if_neg hgt.not_gt, if_pos hgt, hK, zero_sub, neg_neg]

/-- **Completion of a metaboliser.**  If `Pᵀ S P` vanishes in the first diagonal block and the
skew part is unimodular, the first half of `P` is the second half of a frame `R` on which
`S - Sᵀ` is standard symplectic; the lower left block of `Rᵀ S R` is then minus the product of
the upper right block of `Pᵀ S P` with the inverse of the skew part of that block. -/
theorem exists_symplectic_of_isotropic [DecidableEq ι] [LinearOrder κ] (S : Matrix ι ι ℤ)
    (P : Matrix ι (κ ⊕ κ) ℤ) (hP : IsUnit (Pᵀ * (S - Sᵀ) * P).det)
    (h₀ : (Pᵀ * S * P).toBlocks₁₁ = 0) :
    ∃ R : Matrix ι (κ ⊕ κ) ℤ, Rᵀ * (S - Sᵀ) * R = fromBlocks 0 1 (-1) 0 ∧
      (∀ i k, R i (.inr k) = P i (.inl k)) ∧ (Rᵀ * S * R).toBlocks₂₂ = 0 ∧
      (Rᵀ * S * R).toBlocks₂₁ = -((Pᵀ * S * P).toBlocks₁₂ *
        ((Pᵀ * S * P).toBlocks₁₂ - (Pᵀ * S * P).toBlocks₂₁ᵀ)⁻¹) := by
  classical
  set W := Pᵀ * S * P with hW
  set A := W.toBlocks₁₂ with hA
  set B := W.toBlocks₂₁ᵀ with hB
  set D := W.toBlocks₂₂ with hD
  have hWb : W = fromBlocks 0 A Bᵀ D := by
    rw [hB, transpose_transpose, ← h₀, hA, hD, fromBlocks_toBlocks]
  have hskew : ∀ (Q : Matrix ι (κ ⊕ κ) ℤ),
      Qᵀ * (S - Sᵀ) * Q = Qᵀ * S * Q - (Qᵀ * S * Q)ᵀ := fun Q => by
    simp [transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  -- the skew part of the frame is `(0, A - B; Bᵀ - Aᵀ, D - Dᵀ)`
  have hdet : IsUnit (A - B).det := by
    have e : W - Wᵀ = fromBlocks 0 (A - B) (Bᵀ - Aᵀ) (D - Dᵀ) := by
      rw [hWb]
      ext (i | i) (j | j) <;> simp
    rw [hskew, ← hW, e] at hP
    obtain ⟨U, hU⟩ := ((isUnit_iff_isUnit_det _).2 hP).exists_right_inv
    rw [← fromBlocks_toBlocks U, fromBlocks_multiply, ← fromBlocks_one] at hU
    have h11 : (A - B) * U.toBlocks₂₁ = 1 := by simpa using (fromBlocks_inj.1 hU).1
    exact (isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ h11)
  set N := (A - B)⁻¹ with hN
  set K := Nᵀ * (D - Dᵀ) * N with hK
  obtain ⟨X, hX⟩ := exists_sub_transpose_eq (K := K) (by
    simp [hK, transpose_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul])
  let E : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ := fromBlocks (-X) 1 (-N) 0
  set G := Xᵀ * (A * N) + (Nᵀ * Bᵀ * X + Nᵀ * (D * N)) with hG
  have hform : (P * E)ᵀ * S * (P * E) = fromBlocks G (-(Nᵀ * Bᵀ)) (-(A * N)) 0 := by
    rw [show (P * E)ᵀ * S * (P * E) = Eᵀ * (W * E) by simp [hW, transpose_mul, Matrix.mul_assoc],
      hWb, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    refine ⟨?_, by simp, by simp, by simp⟩
    simp [hG, Matrix.mul_assoc, Matrix.mul_add, add_comm]
  have h1 : A * N - B * N = 1 := by rw [← Matrix.sub_mul, hN, mul_nonsing_inv _ hdet]
  have h1' : Nᵀ * Aᵀ - Nᵀ * Bᵀ = 1 := by
    have := congrArg transpose h1
    rwa [transpose_sub, transpose_mul, transpose_mul, transpose_one] at this
  refine ⟨P * E, ?_, fun i k => ?_, ?_, ?_⟩
  · rw [hskew, hform, fromBlocks_transpose, sub_eq_iff_eq_add, fromBlocks_add, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, by simp⟩
    · have e : Xᵀ * (A * N) - Xᵀ * (B * N) = Xᵀ := by rw [← Matrix.mul_sub, h1, Matrix.mul_one]
      have e' : Nᵀ * (Aᵀ * X) - Nᵀ * (Bᵀ * X) = X := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul, h1', Matrix.one_mul]
      rw [zero_add, ← sub_eq_zero, hG]
      simp only [transpose_add, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      calc _ = (Xᵀ * (A * N) - Xᵀ * (B * N)) - (Nᵀ * (Aᵀ * X) - Nᵀ * (Bᵀ * X)) +
            Nᵀ * ((D - Dᵀ) * N) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub]
            abel
        _ = Xᵀ - X + (X - Xᵀ) := by rw [e, e', hX, hK, Matrix.mul_assoc]
        _ = 0 := by abel
    · rw [transpose_neg, transpose_mul, ← h1']
      abel
    · rw [transpose_neg, transpose_mul, transpose_transpose, transpose_transpose, ← h1]
      abel
  · rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [E, one_apply]
  · rw [hform, toBlocks_fromBlocks₂₂]
  · rw [hform, toBlocks_fromBlocks₂₁]

/-- In a symplectic frame in which `S` vanishes on the second half, multiples of the second half
added to the first make the values `S (x, x)` on the first half even. -/
theorem exists_symplectic_even_diag (S : Matrix ι ι ℤ) (R : Matrix ι (κ ⊕ κ) ℤ)
    (hR : Rᵀ * (S - Sᵀ) * R = fromBlocks 0 1 (-1) 0) (h22 : (Rᵀ * S * R).toBlocks₂₂ = 0) :
    ∃ R' : Matrix ι (κ ⊕ κ) ℤ, R'ᵀ * (S - Sᵀ) * R' = fromBlocks 0 1 (-1) 0 ∧
      (R'ᵀ * S * R').toBlocks₂₂ = 0 ∧
      (R'ᵀ * S * R').toBlocks₂₁ = (Rᵀ * S * R).toBlocks₂₁ ∧
      ∀ i, Even ((R'ᵀ * S * R') (.inl i) (.inl i)) := by
  set W := Rᵀ * S * R with hW
  let C : Matrix κ κ ℤ := diagonal fun i => W (.inl i) (.inl i)
  let U : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ := fromBlocks 1 0 C 1
  have hRU : ∀ M : Matrix ι ι ℤ, (R * U)ᵀ * M * (R * U) = Uᵀ * (Rᵀ * M * R) * U := fun M => by
    simp [transpose_mul, Matrix.mul_assoc]
  have hform : (R * U)ᵀ * S * (R * U) = fromBlocks
      (W.toBlocks₁₁ + C * W.toBlocks₂₁ + W.toBlocks₁₂ * C) W.toBlocks₁₂ W.toBlocks₂₁ 0 := by
    conv_lhs => rw [hRU, ← hW, ← fromBlocks_toBlocks W, h22]
    simp [U, C, fromBlocks_transpose, fromBlocks_multiply]
  refine ⟨R * U, ?_, ?_, ?_, fun i => ?_⟩
  · rw [hRU, hR]
    simp [U, C, fromBlocks_transpose, fromBlocks_multiply]
  · rw [hform, toBlocks_fromBlocks₂₂]
  · rw [hform, toBlocks_fromBlocks₂₁]
  · have hsk : W (.inl i) (.inr i) - W (.inr i) (.inl i) = 1 := by
      have e : W - Wᵀ = fromBlocks 0 1 (-1) 0 := by
        rw [← hR, hW]
        simp [transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      simpa using congrFun (congrFun e (.inl i)) (.inr i)
    rw [hform, fromBlocks_apply₁₁]
    simp only [C, add_apply, diagonal_mul, mul_diagonal, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁,
      of_apply]
    refine ⟨W (.inl i) (.inl i) * (1 + W (.inr i) (.inl i)), ?_⟩
    linear_combination W (.inl i) (.inl i) * hsk

end Matrix
