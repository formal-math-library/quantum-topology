import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Field.Rat

/-!
# No additive functor from `M₂(ℚ)` to `ℚ`

An additive functor between the one-object categories of two rings is a ring homomorphism. There
is none from the ring of rational `2 × 2` matrices to `ℚ`.
-/

namespace CategoryTheory.SingleObj

/-- There is no additive functor from the one-object category of the ring `M₂(ℚ)` to that of
`ℚ`: the idempotents `E₁₁ = E₁₂ E₂₁` and `E₂₂ = E₂₁ E₁₂` would have the same image `e` in the
commutative ring `ℚ`, with `e * e = 0` and `e + e = 1`. -/
theorem not_additive_functor_matrix_two_rat
    (G : SingleObj (Matrix (Fin 2) (Fin 2) ℚ) ⥤ SingleObj ℚ) [G.Additive] : False := by
  let s : SingleObj (Matrix (Fin 2) (Fin 2) ℚ) := SingleObj.star _
  let φ : Matrix (Fin 2) (Fin 2) ℚ → ℚ := fun x => G.map (X := s) (Y := s) x
  have hmul : ∀ x y, φ (x * y) = φ x * φ y := fun x y =>
    G.map_comp (X := s) (Y := s) (Z := s) y x
  have hadd : ∀ x y, φ (x + y) = φ x + φ y := fun x y => G.map_add
  have hone : φ 1 = 1 := G.map_id s
  have hzero : φ 0 = 0 := G.map_zero s s
  have h11 : φ (Matrix.single 0 0 1) = φ (Matrix.single 1 1 1) := by
    have a : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) =
        Matrix.single 0 1 1 * Matrix.single 1 0 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    have b : (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) =
        Matrix.single 1 0 1 * Matrix.single 0 1 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    rw [a, b, hmul, hmul, mul_comm]
  have hprod : φ (Matrix.single 0 0 1) * φ (Matrix.single 1 1 1) = 0 := by
    rw [← hmul, Matrix.single_mul_single_of_ne _ _ _ _ (by decide), hzero]
  have he : φ (Matrix.single 0 0 1) = 0 := by
    rw [← h11] at hprod
    exact mul_self_eq_zero.mp hprod
  have hsum : (1 : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.single 0 0 1 + Matrix.single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  have h10 : (1 : ℚ) = 0 := by rw [← hone, hsum, hadd, ← h11, he, add_zero]
  exact one_ne_zero h10

end CategoryTheory.SingleObj
