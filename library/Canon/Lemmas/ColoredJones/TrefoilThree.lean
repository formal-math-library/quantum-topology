import Canon.ColoredJones.Braid
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.YangBaxter.OneTangle
import Canon.Lemmas.ColoredJones.Invariance
import Mathlib.Tactic

/-!
# The coloured Jones polynomial of the trefoil for the three-dimensional representation

The braiding operator `B₊(3, 3)` has fourteen non-zero entries.  This file lists all its
entries and computes from them the polynomial `ColoredJones.normalized 3 2 w` of the word
`w = σ₀³`, whose closure is the right-handed trefoil:
`J₃ = q² + q⁵ - q⁷ + q⁸ - q⁹ - q¹⁰ + q¹¹` with `q = T⁴`.
-/

namespace ColoredJones

open LaurentPolynomial

/-- The 81 entries of the braiding operator `B₊` for `N = 3`: the entry with indices
`c d a b` of the table is the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`. -/
theorem rPlus_three_apply (c d a b : Fin 3) :
    rPlus 3 (c, d) (a, b) =
      ![![![![T (-4), 0, 0], ![0, 0, 0], ![0, 0, 0]],
          ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]],
          ![![0, 0, 0], ![0, 0, 0], ![T 4, 0, 0]]],
        ![![![0, 1, 0], ![T (-4) - T 4, 0, 0], ![0, 0, 0]],
          ![![0, 0, 0], ![0, 1, 0], ![T 2 - T 6, 0, 0]],
          ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]],
        ![![![0, 0, T 4], ![0, T (-6) + T (-2) - T 2 - T 6, 0], ![T (-4) - 1 - T 4 + T 8, 0, 0]],
          ![![0, 0, 0], ![0, 0, 1], ![0, T (-4) - T 4, 0]],
          ![![0, 0, 0], ![0, 0, 0], ![0, 0, T (-4)]]]] c d a b := by
  have hv : ((v : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T 2 := rfl
  have hv' : ((v⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-2) := rfl
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self,
      QuantumGroup.qBinomial_one_right, QuantumGroup.qInt_two, hv, hv',
      Finset.prod_range_succ]
  all_goals simp only [neg_mul, sub_mul, mul_sub, add_mul, ← T_add, Int.reduceAdd,
    Int.reduceNeg, T_zero]
  all_goals abel

/-- A diagonal entry of the cube of a matrix indexed by pairs, as a double sum over pairs. -/
theorem mul_mul_apply_pair {N : ℕ}
    (A : Matrix (Fin N × Fin N) (Fin N × Fin N) (LaurentPolynomial ℤ)) (p : Fin N × Fin N) :
    (A * (A * A)) p p = ∑ x, ∑ y, A p x * (A x y * A y p) := by
  simp only [Matrix.mul_apply, Finset.mul_sum]

/-- Three diagonal entries of the cube of the braiding operator for `N = 3`. -/
theorem rPlus_three_cube_apply :
    (rPlus 3 * (rPlus 3 * rPlus 3)) (0, 0) (0, 0) = T (-12) ∧
      (rPlus 3 * (rPlus 3 * rPlus 3)) (0, 1) (0, 1) = T (-4) - T 4 ∧
      (rPlus 3 * (rPlus 3 * rPlus 3)) (0, 2) (0, 2) = T 4 - T 8 - T 12 + T 16 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [mul_mul_apply_pair] <;>
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, rPlus_three_apply, Matrix.cons_val,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, mul_sub, sub_mul, mul_add,
      add_mul, ← T_add, Int.reduceAdd, Int.reduceNeg, T_zero]
  abel

/-- The coloured Jones polynomial of the right-handed trefoil, the closure of `σ₀³`, for the
three-dimensional representation: `q² + q⁵ - q⁷ + q⁸ - q⁹ - q¹⁰ + q¹¹`, with `q = T⁴`. -/
theorem normalized_three_trefoil :
    normalized 3 2 [(0, true), (0, true), (0, true)] =
      T 8 + T 20 - T 28 + T 32 - T 36 - T 40 + T 44 := by
  have hB : ∀ a : Fin 2 → Fin 3, braidMatrix 3 2 [(0, true), (0, true), (0, true)] a a =
      (rPlus 3 * (rPlus 3 * rPlus 3)) (a 0, a 1) (a 0, a 1) := by
    intro a
    rw [braidMatrix, YangBaxter.wordMatrix_two]
    simp [Matrix.submatrix_apply]
  have he : wordExponent ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) = 3 :=
    rfl
  obtain ⟨h0, h1, h2⟩ := rPlus_three_cube_apply
  rw [normalized_eq_brokenTrace 3 two_ne_zero, brokenTrace, he]
  simp only [hB]
  rw [← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, Fintype.sum_prod_type,
    Fin.forall_fin_two, Fin.val_zero, Fin.val_one, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [h0, h1, h2, true_imp_iff, implies_true, and_true, and_self, if_true,
    Nat.one_ne_zero, false_and, if_false, Fin.val_two, OfNat.ofNat_ne_zero, add_zero,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.reduceAdd, Int.reduceSub, Int.reduceMul,
    Int.reducePow, Int.reduceNeg, sub_mul, mul_add, add_mul, ← T_add]
  simp only [imp_self, and_self, if_true, mul_sub, mul_add, ← T_add, Int.reduceAdd]
  abel

end ColoredJones
