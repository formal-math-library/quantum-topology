import Canon.Casson.Heegaard
import Canon.Lemmas.LinearAlgebra.SymplecticPairs
import Canon.Lemmas.Matrix.PairSum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The pair sum of an invertible skew matrix

An invertible skew real matrix is congruent to the matrix of consecutive pairs, so the square of
its pair sum is a fixed multiple of its determinant, and the pair sum of the matrix of consecutive
pairs is positive.

## Main results

* `Casson.HeegaardSign.exists_transpose_mul_symplecticMatrix_mul`
* `Casson.HeegaardSign.pairSum_sq_mul_det`
* `Casson.HeegaardSign.pairSum_symplecticMatrix_pos`
-/

noncomputable section

open Matrix Casson.IsCassonOrientation

namespace Casson.HeegaardSign

/-- The places of the first pair followed by the remaining places. -/
def pairFirst (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))

/-- The matrix of consecutive pairs splits off its first pair. -/
theorem symplecticMatrix_pairFirst (n : ℕ) :
    (symplecticMatrix (n + 2)).submatrix (pairFirst n) (pairFirst n) =
      fromBlocks (symplecticMatrix 2) 0 0 (symplecticMatrix n) := by
  have hl : ∀ i : Fin 2, (pairFirst n (Sum.inl i) : ℕ) = i := fun i => by simp [pairFirst]
  have hr : ∀ i : Fin n, (pairFirst n (Sum.inr i) : ℕ) = 2 + i := fun i => by
    simp [pairFirst, Nat.add_comm]
  ext (i | i) (j | j) <;>
    simp only [symplecticMatrix, submatrix_apply, of_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, hl, hr,
      Matrix.zero_apply] <;>
    split_ifs <;> first | rfl | omega

/-- A skew matrix whose entry at the first pair is not zero splits off this pair by a
congruence. -/
theorem exists_split_pair {n : ℕ} (B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (hB : Bᵀ = -B)
    (h01 : B 0 1 ≠ 0) (hdet : B.det ≠ 0) :
    ∃ (P : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ),
      Sᵀ = -S ∧ S.det ≠ 0 ∧ B.submatrix (pairFirst n) (pairFirst n) =
        Pᵀ * fromBlocks (symplecticMatrix 2) 0 0 S * P := by
  set C := B.submatrix (pairFirst n) (pairFirst n) with hC
  have hskew : Cᵀ = -C := by rw [hC, transpose_submatrix, hB]; rfl
  set a := B 0 1 with ha
  set X := C.toBlocks₁₂
  set W := C.toBlocks₂₂
  have h11 : C.toBlocks₁₁ = !![0, a; -a, 0] := by
    have e : ∀ i : Fin 2, pairFirst n (Sum.inl i) = ![0, 1] i := by
      intro i
      fin_cases i <;> rfl
    ext i j
    have h := fun p q => congrFun (congrFun hB p) q
    simp only [transpose_apply, Matrix.neg_apply] at h
    fin_cases i <;> fin_cases j <;>
      simp [toBlocks₁₁, hC, e, ha] <;> linarith [h 0 0, h 1 1, h 0 1]
  have h21 : C.toBlocks₂₁ = -Xᵀ := by
    ext i j
    have h := congrFun (congrFun hskew (Sum.inr i)) (Sum.inl j)
    simp only [transpose_apply, Matrix.neg_apply] at h
    simp [toBlocks₂₁, toBlocks₁₂, X, h]
  have h22 : Wᵀ = -W := by
    ext i j
    exact congrFun (congrFun hskew (Sum.inr i)) (Sum.inr j)
  set I' : Matrix (Fin 2) (Fin 2) ℝ := !![0, -(1 / a); 1 / a, 0]
  set D : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; 0, 1]
  have e1 : Dᵀ * symplecticMatrix 2 * D = !![0, a; -a, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, symplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : !![0, a; -a, 0] * I' = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [I', Matrix.mul_apply, Fin.sum_univ_two, h01]
  have e3 : I'ᵀ = -I' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [I']
  have e4 : I' * !![0, a; -a, 0] = 1 := mul_eq_one_comm.1 e2
  have e5 : Dᵀ * (symplecticMatrix 2 * D) = !![0, a; -a, 0] := by rw [← Matrix.mul_assoc, e1]
  have e1'' : ∀ M : Matrix (Fin 2) (Fin n) ℝ,
      Dᵀ * (symplecticMatrix 2 * (D * M)) = !![0, a; -a, 0] * M := fun M => by
    rw [← e1, Matrix.mul_assoc, Matrix.mul_assoc]
  refine ⟨fromBlocks D (D * I' * X) 0 1, W + Xᵀ * I' * X, ?_, ?_, ?_⟩
  · rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, h22, e3]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, neg_add]
  rotate_left
  · rw [← fromBlocks_toBlocks C, h11, h21, fromBlocks_transpose, fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [transpose_zero, transpose_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add]
    congr 1
    · exact e1.symm
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, e2, Matrix.one_mul]
    · simp only [transpose_mul, Matrix.mul_assoc, e5, e3, Matrix.neg_mul, Matrix.mul_neg,
        e4, Matrix.mul_one]
    · simp only [transpose_mul, Matrix.mul_assoc, e1'', e3, Matrix.neg_mul, Matrix.mul_neg]
      rw [← Matrix.mul_assoc !![0, a; -a, 0], e2, Matrix.one_mul]
      abel
  · intro h
    apply hdet
    have e : B.det = C.det := (det_submatrix_equiv_self _ B).symm
    rw [e, ← fromBlocks_toBlocks C, h11, h21]
    let : Invertible !![0, a; -a, 0] := invertibleOfRightInverse _ _ e2
    rw [det_fromBlocks₁₁, show ⅟!![0, a; -a, 0] = I' from rfl]
    simp [Matrix.neg_mul]
    exact Or.inr h

/-- An invertible skew matrix is congruent to the matrix of consecutive pairs. -/
theorem exists_transpose_mul_symplecticMatrix_mul :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Aᵀ = -A → A.det ≠ 0 →
      ∃ P : Matrix (Fin n) (Fin n) ℝ, A = Pᵀ * symplecticMatrix n * P := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact fun A _ _ => ⟨1, Subsingleton.elim _ _⟩
  | one =>
    intro A hA hdet
    have h := congrFun (congrFun hA 0) 0
    simp only [transpose_apply, Matrix.neg_apply] at h
    exact absurd (by rw [det_fin_one]; linarith) hdet
  | more n ih _ =>
    intro A hA hdet
    obtain ⟨j, hj⟩ : ∃ j, A 0 j ≠ 0 := by
      by_contra h
      push Not at h
      exact hdet (det_eq_zero_of_row_eq_zero 0 h)
    have hj0 : j ≠ 0 := by
      rintro rfl
      have h := congrFun (congrFun hA 0) 0
      simp only [transpose_apply, Matrix.neg_apply] at h
      exact hj (by linarith)
    set σ := Equiv.swap 1 j
    have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp) hj0.symm
    obtain ⟨P, S, hS, hSdet, e⟩ := exists_split_pair (A.submatrix σ σ)
      (by rw [transpose_submatrix, hA]; rfl)
      (by simpa [hσ0, σ] using hj) (by rwa [det_submatrix_equiv_self])
    obtain ⟨Q, hQ⟩ := ih S hS hSdet
    set f := (pairFirst n).symm
    refine ⟨((fromBlocks 1 0 0 Q * P).submatrix f f).submatrix id σ, ?_⟩
    have e' : A = ((Pᵀ * fromBlocks (symplecticMatrix 2) 0 0 S * P).submatrix f f).submatrix
        σ σ := by
      rw [← e]
      ext p q
      simp [f, σ]
    have hJ : (Pᵀ * fromBlocks (symplecticMatrix 2) 0 0 S * P) =
        (fromBlocks 1 0 0 Q * P)ᵀ *
          (symplecticMatrix (n + 2)).submatrix (pairFirst n) (pairFirst n) *
          (fromBlocks 1 0 0 Q * P) := by
      rw [symplecticMatrix_pairFirst]
      have hb : fromBlocks (symplecticMatrix 2) 0 0 S =
          (fromBlocks 1 0 0 Q)ᵀ * fromBlocks (symplecticMatrix 2) 0 0 (symplecticMatrix n) *
            fromBlocks 1 0 0 Q := by
        rw [hQ, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
        simp
      rw [hb, transpose_mul]
      simp only [Matrix.mul_assoc]
    have hf : pairFirst n ∘ f = id := funext fun p => by simp [f]
    rw [e', hJ, ← submatrix_mul_equiv _ _ f f f, ← submatrix_mul_equiv _ _ f f f,
      ← transpose_submatrix, submatrix_submatrix, hf, submatrix_id_id,
      Matrix.submatrix_mul _ _ σ id σ Function.bijective_id,
      Matrix.submatrix_mul _ _ σ id id Function.bijective_id, submatrix_id_id,
      ← transpose_submatrix]

/-- The squares of the pair sums of two invertible skew matrices are in the ratio of their
determinants. -/
theorem pairSum_sq_mul_det {n : ℕ} (hn : Even n) {A B : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A)
    (hB : Bᵀ = -B) (hAd : A.det ≠ 0) (hBd : B.det ≠ 0) :
    A.pairSum ^ 2 * B.det = B.pairSum ^ 2 * A.det := by
  obtain ⟨P, rfl⟩ := exists_transpose_mul_symplecticMatrix_mul n A hA hAd
  obtain ⟨Q, rfl⟩ := exists_transpose_mul_symplecticMatrix_mul n B hB hBd
  simp only [pairSum_transpose_mul_mul hn, det_mul, det_transpose]
  ring

/-- The matrix of consecutive pairs is skew. -/
theorem transpose_symplecticMatrix (n : ℕ) : (symplecticMatrix n)ᵀ = -symplecticMatrix n := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, symplecticMatrix, of_apply]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- A term of the pair sum of the matrix of consecutive pairs is one, unless it is zero. -/
theorem sign_mul_prod_symplecticMatrix {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (h : ∀ i : Fin m,
      symplecticMatrix (2 * m) (σ ⟨2 * i, by omega⟩) (σ ⟨2 * i + 1, by omega⟩) ≠ 0) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m,
      symplecticMatrix (2 * m) (σ ⟨2 * i, by omega⟩) (σ ⟨2 * i + 1, by omega⟩) = 1 := by
  set J := symplecticMatrix (2 * m) with hJ
  have hne : ∀ x y, J x y ≠ 0 → (x : ℕ) / 2 = (y : ℕ) / 2 ∧ (x : ℕ) ≠ y ∧ J x y * J x y = 1 := by
    intro x y hxy
    simp only [hJ, symplecticMatrix, of_apply] at hxy ⊢
    split_ifs at hxy ⊢ <;> first | exact absurd rfl hxy | exact ⟨by omega, by omega, by norm_num⟩
  set d : Fin (2 * m) → ℝ := fun a =>
    if ha : (a : ℕ) % 2 = 0 then J (σ a) (σ ⟨a + 1, by omega⟩) else 1 with hd
  have hskew : ∀ x y, J x y = -J y x := fun x y =>
    congrFun (congrFun (transpose_symplecticMatrix (2 * m)) y) x
  have key : diagonal d * J.submatrix σ σ * diagonal d = J := by
    ext a b
    rw [mul_diagonal, diagonal_mul, submatrix_apply]
    have hdiag : ∀ x, J x x = 0 := fun x => by linarith [hskew x x]
    by_cases hab : (a : ℕ) / 2 = (b : ℕ) / 2
    · rcases eq_or_ne a b with rfl | hne'
      · rw [hdiag, hdiag, mul_zero, zero_mul]
      have hne'' : (a : ℕ) ≠ b := fun e => hne' (Fin.ext e)
      have hi : (a : ℕ) / 2 < m := by omega
      obtain ⟨-, -, hsq⟩ := hne _ _ (h ⟨a / 2, hi⟩)
      by_cases ha : (a : ℕ) % 2 = 0
      · have e0 : (⟨2 * (a / 2), by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp; omega)
        have e1 : (⟨2 * (a / 2) + 1, by omega⟩ : Fin (2 * m)) = b := Fin.ext (by simp; omega)
        have e2 : (⟨a + 1, by omega⟩ : Fin (2 * m)) = b := Fin.ext (by simp; omega)
        rw [e0, e1] at hsq
        simp only [hd, dif_pos ha, dif_neg (show ¬ (b : ℕ) % 2 = 0 by omega), e2, hsq]
        simp only [hJ, symplecticMatrix, of_apply]
        rw [if_pos ⟨ha, by omega⟩, mul_one]
      · have e0 : (⟨2 * (a / 2), by omega⟩ : Fin (2 * m)) = b := Fin.ext (by simp; omega)
        have e1 : (⟨2 * (a / 2) + 1, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp; omega)
        have e2 : (⟨b + 1, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp; omega)
        rw [e0, e1] at hsq
        simp only [hd, dif_neg ha, dif_pos (show (b : ℕ) % 2 = 0 by omega), e2]
        rw [hskew (σ a), one_mul, neg_mul, hsq]
        simp only [hJ, symplecticMatrix, of_apply]
        rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    · have h0 : J a b = 0 := by
        by_contra h0
        exact hab (hne a b h0).1
      have h1 : J (σ a) (σ b) = 0 := by
        by_contra h1
        obtain ⟨q1, q2, -⟩ := hne _ _ h1
        obtain ⟨p1, p2, -⟩ := hne _ _ (h ⟨a / 2, by omega⟩)
        have hb0 : (σ ⟨2 * (a / 2), by omega⟩ : ℕ) ≠ σ b := fun e => by
          have := congrArg Fin.val (σ.injective (Fin.ext e))
          simp at this
          omega
        have hb1 : (σ ⟨2 * (a / 2) + 1, by omega⟩ : ℕ) ≠ σ b := fun e => by
          have := congrArg Fin.val (σ.injective (Fin.ext e))
          simp at this
          omega
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha
        · have e : (⟨2 * (a / 2), by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp; omega)
          simp only [e] at p1 p2 hb0 hb1
          omega
        · have e : (⟨2 * (a / 2) + 1, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp; omega)
          simp only [e] at p1 p2 hb0 hb1
          omega
      rw [h0, h1, mul_zero, zero_mul]
  set S := (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).submatrix id σ * diagonal d with hS
  have hperm : ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).submatrix id σ)ᵀ * J *
      (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).submatrix id σ = J.submatrix σ σ := by
    clear_value J
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hdet : S.det = 1 := by
    refine det_eq_one_of_transpose_mul_pairs_mul S ?_
    change Sᵀ * J * S = J
    refine Eq.trans ?_ key
    rw [← hperm, hS, transpose_mul, diagonal_transpose]
    simp only [Matrix.mul_assoc]
  rw [hS, det_mul, det_permute', det_one, mul_one, det_diagonal] at hdet
  refine Eq.trans ?_ hdet
  congr 1
  rw [← Fintype.prod_equiv (Equiv.ofBijective _ (bijective_sumElim_even_odd m))
    (fun p => d ((Equiv.ofBijective _ (bijective_sumElim_even_odd m)) p)) d fun p => rfl,
    Fintype.prod_sum_type]
  simp [hd, hJ]

/-- The pair sum of the matrix of consecutive pairs is positive. -/
theorem pairSum_symplecticMatrix_pos {n : ℕ} (hn : Even n) :
    0 < (symplecticMatrix n).pairSum := by
  obtain ⟨m, rfl⟩ := hn.two_dvd
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * m)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (2 * m / 2),
        symplecticMatrix (2 * m) (σ ⟨2 * i, by omega⟩) (σ ⟨2 * i + 1, by omega⟩) = 0 ∨
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (2 * m / 2),
        symplecticMatrix (2 * m) (σ ⟨2 * i, by omega⟩) (σ ⟨2 * i + 1, by omega⟩) = 1 := by
    intro σ
    by_cases h : ∀ i : Fin m,
        symplecticMatrix (2 * m) (σ ⟨2 * i, by omega⟩) (σ ⟨2 * i + 1, by omega⟩) ≠ 0
    · right
      refine Eq.trans ?_ (sign_mul_prod_symplecticMatrix σ h)
      congr 1
      exact Fintype.prod_equiv (finCongr (by omega)) _ _ fun i => rfl
    · left
      push Not at h
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨i, by omega⟩ : Fin (2 * m / 2))) hi, mul_zero]
  refine Finset.sum_pos' (fun σ _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩
  · rcases hterm σ with h | h <;> rw [h]
    exact zero_le_one
  · simp [symplecticMatrix]

end Casson.HeegaardSign

end
