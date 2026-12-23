import Canon.ColoredJones.Braid
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.YangBaxter.OneTangle
import Canon.Lemmas.ColoredJones.Invariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The skein relation of the Jones polynomial for the colour 2

For the two-dimensional representation the braiding operator satisfies the quadratic relation
`v^{-1/2} B₊ - v^{1/2} B₋ = (v⁻¹ - v) id`.  Hence the coloured Jones polynomials of the colour
`2` of three braid words that differ in one letter, a generator, its inverse, or no letter,
satisfy the skein relation of the Jones polynomial in the variable `t = T⁴`,
`t⁻¹ J(L₊) - t J(L₋) = (t^{-1/2} - t^{1/2}) J(L₀)`, with the sign of the quantum invariant of
`sl₂`: it is the relation of `(-1)^c V`, where `c` is the number of components and `V` is the
Jones polynomial.

## Main results

* `ColoredJones.rPlus_two_skein`: the quadratic relation of the braiding operator.
* `ColoredJones.letterMatrix_two_skein`: the same relation for a generator on `m` strands.
* `ColoredJones.braidMatrix_two_skein`: the relation for the operators of three words.
* `ColoredJones.normalized_two_skein`, `ColoredJones.unnormalized_two_skein`: the skein
  relation of the polynomials.
-/

open LaurentPolynomial

namespace ColoredJones

/-- The quadratic relation of the braiding operator of the two-dimensional representation,
`v^{-1/2} B₊ - v^{1/2} B₋ = (v⁻¹ - v) id`, entry by entry. -/
theorem rPlus_two_skein (c d a b : Fin 2) :
    (T (-1) : LaurentPolynomial ℤ) * rPlus 2 (c, d) (a, b) - T 1 * rMinus 2 (c, d) (a, b) =
      (T (-2) - T 2) * if c = a ∧ d = b then 1 else 0 := by
  have hp : rPlus 2 (c, d) (a, b) =
      ![![![![T (-1), 0], ![0, 0]], ![![0, 0], ![T 1, 0]]],
        ![![![0, T 1], ![T (-1) - T 3, 0]], ![![0, 0], ![0, T (-1)]]]] c d a b := by
    fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
      simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
    all_goals
      simp only [sub_mul, ← T_add]
      norm_num
  have hm : rMinus 2 (c, d) (a, b) =
      ![![![![T 1, 0], ![0, 0]], ![![0, T 1 - T (-3)], ![T (-1), 0]]],
        ![![![0, T (-1)], ![0, 0]], ![![0, 0], ![0, T 1]]]] c d a b := by
    fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
      simp [rMinus, bMinus, fMinus, braceFactorial, brace, QuantumGroup.qBinomial_self]
    all_goals
      simp only [sub_mul, ← T_add]
      norm_num
  rw [hp, hm]
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, mul_zero, mul_sub, sub_mul, ← T_add, sub_zero, zero_sub,
      and_self, and_true, and_false, false_and, true_and, if_true, if_false, mul_one,
      Fin.zero_ne_one, sub_self] <;>
    norm_num

/-- The quadratic relation for the operators of a generator and of its inverse on `m` strands
of colour `2`. -/
theorem letterMatrix_two_skein (m : ℕ) (i : Fin (m - 1)) :
    (T (-1) : LaurentPolynomial ℤ) • YangBaxter.letterMatrix (rPlus 2) (rMinus 2) m (i, true) -
        (T 1 : LaurentPolynomial ℤ) •
          YangBaxter.letterMatrix (rPlus 2) (rMinus 2) m (i, false) =
      ((T (-2) : LaurentPolynomial ℤ) - T 2) •
        (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) (LaurentPolynomial ℤ)) := by
  ext b a
  have key := rPlus_two_skein (b ⟨i.val, by omega⟩) (b ⟨i.val + 1, by omega⟩)
    (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩)
  simp only [YangBaxter.letterMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, cond_true, cond_false]
  by_cases h : ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → b j = a j
  · rw [if_pos h, if_pos h, key]
    congr 1
    by_cases hba : b = a
    · rw [if_pos hba, if_pos (by rw [hba]; exact ⟨rfl, rfl⟩)]
    · rw [if_neg hba, if_neg]
      intro hp
      apply hba
      funext j
      by_cases h0 : j.val = i.val
      · have : j = ⟨i.val, by omega⟩ := Fin.ext h0
        rw [this]
        exact hp.1
      · by_cases h1 : j.val = i.val + 1
        · have : j = ⟨i.val + 1, by omega⟩ := Fin.ext h1
          rw [this]
          exact hp.2
        · exact h j h0 h1
  · have hba : b ≠ a := fun hba => h fun j _ _ => by rw [hba]
    rw [if_neg h, if_neg h, if_neg hba]
    simp

/-- The quadratic relation for the operators of three words on `m` strands of colour `2` that
differ in one letter: a generator, its inverse, or no letter. -/
theorem braidMatrix_two_skein (m : ℕ) (u w : List (Fin (m - 1) × Bool)) (i : Fin (m - 1)) :
    (T (-1) : LaurentPolynomial ℤ) • braidMatrix 2 m (u ++ (i, true) :: w) -
        (T 1 : LaurentPolynomial ℤ) • braidMatrix 2 m (u ++ (i, false) :: w) =
      ((T (-2) : LaurentPolynomial ℤ) - T 2) • braidMatrix 2 m (u ++ w) := by
  simp only [braidMatrix, YangBaxter.wordMatrix_append, YangBaxter.wordMatrix_cons]
  have h := letterMatrix_two_skein m i
  calc (T (-1) : LaurentPolynomial ℤ) • (YangBaxter.wordMatrix (rPlus 2) (rMinus 2) m u *
          (YangBaxter.letterMatrix (rPlus 2) (rMinus 2) m (i, true) *
            YangBaxter.wordMatrix (rPlus 2) (rMinus 2) m w)) -
        (T 1 : LaurentPolynomial ℤ) • (YangBaxter.wordMatrix (rPlus 2) (rMinus 2) m u *
          (YangBaxter.letterMatrix (rPlus 2) (rMinus 2) m (i, false) *
            YangBaxter.wordMatrix (rPlus 2) (rMinus 2) m w))
      = YangBaxter.wordMatrix (rPlus 2) (rMinus 2) m u *
          (((T (-1) : LaurentPolynomial ℤ) •
              YangBaxter.letterMatrix (rPlus 2) (rMinus 2) m (i, true) -
            (T 1 : LaurentPolynomial ℤ) •
              YangBaxter.letterMatrix (rPlus 2) (rMinus 2) m (i, false)) *
            YangBaxter.wordMatrix (rPlus 2) (rMinus 2) m w) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [h, Matrix.smul_mul, Matrix.mul_smul, one_mul]

/-- The skein relation of the Jones polynomial for the unframed polynomial of the colour `2`:
for three words on `m` strands that differ in one letter, a generator `σ_i` (closure `L₊`), its
inverse (`L₋`), or no letter (`L₀`), `t⁻¹ J(L₊) - t J(L₋) = (t^{-1/2} - t^{1/2}) J(L₀)` with
`t = T⁴`. -/
theorem unnormalized_two_skein (m : ℕ) (u w : List (Fin (m - 1) × Bool)) (i : Fin (m - 1)) :
    T (-4) * unnormalized 2 m (u ++ (i, true) :: w) -
        T 4 * unnormalized 2 m (u ++ (i, false) :: w) =
      (T (-2) - T 2) * unnormalized 2 m (u ++ w) := by
  have hM : ∀ a : Fin m → Fin 2,
      T (-1) * braidMatrix 2 m (u ++ (i, true) :: w) a a -
          T 1 * braidMatrix 2 m (u ++ (i, false) :: w) a a =
        (T (-2) - T 2) * braidMatrix 2 m (u ++ w) a a := fun a => by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
      congrFun (congrFun (braidMatrix_two_skein m u w i) a) a
  have hep : wordExponent (u ++ (i, true) :: w) = wordExponent (u ++ w) + 1 := by
    simp [wordExponent]; ring
  have hem : wordExponent (u ++ (i, false) :: w) = wordExponent (u ++ w) - 1 := by
    simp [wordExponent]; ring
  simp only [unnormalized, framed, hep, hem]
  have h1 : (T (-4) : LaurentPolynomial ℤ) * T ((((2 : ℕ) : ℤ) ^ 2 - 1) *
      (wordExponent (u ++ w) + 1)) =
      T ((((2 : ℕ) : ℤ) ^ 2 - 1) * wordExponent (u ++ w)) * T (-1) := by
    rw [← T_add, ← T_add]; congr 1; push_cast; ring
  have h2 : (T 4 : LaurentPolynomial ℤ) * T ((((2 : ℕ) : ℤ) ^ 2 - 1) *
      (wordExponent (u ++ w) - 1)) =
      T ((((2 : ℕ) : ℤ) ^ 2 - 1) * wordExponent (u ++ w)) * T 1 := by
    rw [← T_add, ← T_add]; congr 1; push_cast; ring
  rw [← mul_assoc, ← mul_assoc, h1, h2, mul_assoc, mul_assoc, ← mul_sub, mul_left_comm]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← sub_mul, hM a]

/-- The skein relation of the Jones polynomial for the colour `2`: for three words on `m`
strands that differ in one letter, a generator `σ_i` (closure `L₊`), its inverse (`L₋`), or no
letter (`L₀`), `t⁻¹ J(L₊) - t J(L₋) = (t^{-1/2} - t^{1/2}) J(L₀)` with `t = T⁴`. -/
theorem normalized_two_skein (m : ℕ) (u w : List (Fin (m - 1) × Bool)) (i : Fin (m - 1)) :
    T (-4) * normalized 2 m (u ++ (i, true) :: w) -
        T 4 * normalized 2 m (u ++ (i, false) :: w) =
      (T (-2) - T 2) * normalized 2 m (u ++ w) := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact i.elim0
  have h2 : QuantumGroup.qInt v ((2 : ℕ) : ℤ) ≠ 0 := by
    have h := qInt_v_succ_ne_zero 1
    norm_num at h ⊢
    exact h
  apply mul_left_cancel₀ h2
  have h := unnormalized_two_skein m u w i
  rw [unnormalized_of_ne_zero 2 hm, unnormalized_of_ne_zero 2 hm, unnormalized_of_ne_zero 2 hm]
    at h
  rw [mul_sub, mul_left_comm, mul_left_comm _ (T 4), h, mul_left_comm]

end ColoredJones
