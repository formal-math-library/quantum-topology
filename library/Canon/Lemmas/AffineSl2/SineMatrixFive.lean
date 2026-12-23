import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-!
# The sine matrix of size five

The orthogonal matrix with entries `√(2/6) · sin (π (a + 1) (b + 1) / 6)` is tabulated, and two
integral matrices that commute with it are recorded.
-/

open scoped Matrix Real

noncomputable section

namespace AffineSl2

/-- The sine at an integer multiple of `π / d` depends only on the integer modulo `2d`. -/
theorem sin_pi_mul_div_mod {d : ℕ} (hd : 0 < d) (m : ℕ) :
    Real.sin (π * m / d) = Real.sin (π * (m % (2 * d) : ℕ) / d) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  conv_lhs => rw [← Nat.mod_add_div m (2 * d)]
  rw [show π * ((m % (2 * d) + 2 * d * (m / (2 * d)) : ℕ) : ℝ) / d =
      π * (m % (2 * d) : ℕ) / d + ((m / (2 * d) : ℕ) : ℝ) * (2 * π) by
    push_cast; field_simp, Real.sin_add_nat_mul_two_pi]

/-- The values of `sin (π m / 6)` for the residues of products of two labels. -/
theorem sin_pi_mul_div_six :
    Real.sin (π * 1 / 6) = 1 / 2 ∧ Real.sin (π * 2 / 6) = Real.sqrt 3 / 2 ∧
      Real.sin (π * 3 / 6) = 1 ∧ Real.sin (π * 4 / 6) = Real.sqrt 3 / 2 ∧
      Real.sin (π * 5 / 6) = 1 / 2 ∧ Real.sin (π * 6 / 6) = 0 ∧
      Real.sin (π * 8 / 6) = -(Real.sqrt 3 / 2) ∧ Real.sin (π * 9 / 6) = -1 ∧
      Real.sin (π * 10 / 6) = -(Real.sqrt 3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_one, Real.sin_pi_div_six]
  · rw [show π * 2 / 6 = π / 3 by ring, Real.sin_pi_div_three]
  · rw [show π * 3 / 6 = π / 2 by ring, Real.sin_pi_div_two]
  · rw [show π * 4 / 6 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  · rw [show π * 5 / 6 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  · rw [show π * 6 / 6 = π by ring, Real.sin_pi]
  · rw [show π * 8 / 6 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  · rw [show π * 9 / 6 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  · rw [show π * 10 / 6 = 2 * π - π / 3 by ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]

/-- The entry `√(2/6) · sin (π (a + 1) (b + 1) / 6)`. -/
def sineEntry (a b : Fin 5) : ℂ :=
  ((Real.sqrt (2 / (4 + 2)) *
    Real.sin (π * (((a : ℕ) + 1) * ((b : ℕ) + 1)) / (4 + 2)) : ℝ) : ℂ)

/-- The sine matrix is `(√3)⁻¹` times a matrix with entries `±1/2`, `±√3/2`, `±1` and `0`. -/
theorem of_sineEntry : Matrix.of sineEntry = ((Real.sqrt 3)⁻¹ : ℂ) •
    !![1 / 2, (Real.sqrt 3 : ℂ) / 2, 1, (Real.sqrt 3 : ℂ) / 2, 1 / 2;
      (Real.sqrt 3 : ℂ) / 2, (Real.sqrt 3 : ℂ) / 2, 0, -((Real.sqrt 3 : ℂ) / 2),
        -((Real.sqrt 3 : ℂ) / 2);
      1, 0, -1, 0, 1;
      (Real.sqrt 3 : ℂ) / 2, -((Real.sqrt 3 : ℂ) / 2), 0, (Real.sqrt 3 : ℂ) / 2,
        -((Real.sqrt 3 : ℂ) / 2);
      1 / 2, -((Real.sqrt 3 : ℂ) / 2), 1, -((Real.sqrt 3 : ℂ) / 2), 1 / 2] := by
  have hs : Real.sqrt (2 / (4 + 2)) = (Real.sqrt 3)⁻¹ := by
    rw [← Real.sqrt_inv]
    norm_num
  have e : ∀ a b : Fin 5, Matrix.of sineEntry a b = (((Real.sqrt 3)⁻¹ *
      Real.sin (π * ((((a : ℕ) + 1) * ((b : ℕ) + 1)) % 12 : ℕ) / 6) : ℝ) : ℂ) := fun a b => by
    have hm := sin_pi_mul_div_mod (d := 6) (by norm_num) (((a : ℕ) + 1) * ((b : ℕ) + 1))
    push_cast at hm
    simp only [sineEntry, Matrix.of_apply, hs]
    rw [show (4 : ℝ) + 2 = 6 by norm_num, hm]
  obtain ⟨t1, t2, t3, t4, t5, t6, t8, t9, t10⟩ := sin_pi_mul_div_six
  ext a b
  fin_cases a <;> fin_cases b <;> rw [e] <;> norm_num [-Complex.ofReal_sin] at t1 t2 t3 t4 t5 t6 t8 t9 t10 ⊢ <;>
    simp [t2, t3, t4, t5, t8, t9, t10, -Complex.ofReal_sin]

/-- The matrix with the blocks `{0, 4}` and twice `{2}`. -/
def doubleBlock : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 2, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 1]

/-- The matrix with the block `{0, 4}` and its products with `{2}`. -/
def crossBlock : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1, 0, 1, 0, 1; 0, 0, 0, 0, 0; 1, 0, 0, 0, 1; 0, 0, 0, 0, 0; 1, 0, 1, 0, 1]

/-- The sine matrix commutes with `doubleBlock`. -/
theorem doubleBlock_mul_sineEntry :
    doubleBlock * Matrix.of sineEntry = Matrix.of sineEntry * doubleBlock := by
  rw [of_sineEntry, doubleBlock]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> ring

/-- The sine matrix commutes with `crossBlock`. -/
theorem crossBlock_mul_sineEntry :
    crossBlock * Matrix.of sineEntry = Matrix.of sineEntry * crossBlock := by
  rw [of_sineEntry, crossBlock]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> ring

/-- The entries of `crossBlock` are `0` or `1`. -/
theorem crossBlock_apply (a b : Fin 5) : crossBlock a b = 0 ∨ crossBlock a b = 1 := by
  fin_cases a <;> fin_cases b <;> simp [crossBlock]

end AffineSl2
