/-
A gauge fixing of the theory of the weighted algebra of the plane.
-/
import Canon.Lemmas.FieldTheory.WeightedAlgebra.GaugeFixing
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Plane

/-!
# A gauge fixing for the weighted algebra of the plane

## Main definitions

* `BVTheory.planeContractions`: the derivation that takes `s` to one and its multiple with the
  imaginary unit, as contractions of the elements of the coordinates.
-/

noncomputable section

namespace BVTheory

open InnerTranslations

/-- The derivation that takes `s` to one and its multiple with the imaginary unit contract the
elements `s` and `t - i s` of the coordinates of the plane. -/
def planeContractions : planeAlgebra.Contractions where
  matrix i := .of fun a b => (contractionConst (1 - i) b a : ℝ)
  degree_matrix i a b h := by
    have h0 : ∀ i b a, contractionConst i b a ≠ 0 → degree a + 1 = degree b := by decide +kernel
    exact h0 _ b a (Int.cast_ne_zero.1 h)
  matrix_anticomm i j := by
    have h0 : ∀ i j b a, contractionSum j b (contractionConst i · a) +
        contractionSum i b (contractionConst j · a) = 0 := by decide +kernel
    ext a b
    have h := h0 (1 - i) (1 - j) b a
    simp only [← sum_mul_contractionConst] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    exact_mod_cast h
  genMatrix_anticomm i j := by
    have h0 : ∀ i j b a, contractionSum (1 - j) b (linearConst i · a) +
        linearSum i b (contractionConst (1 - j) · a) +
          (contractionSum (1 - i) b (linearConst j · a) +
            linearSum j b (contractionConst (1 - i) · a)) =
              if i = j then if a = b then 2 else 0 else 0 := by decide +kernel
    ext a b
    have h := h0 i j b a
    simp only [← sum_mul_contractionConst, ← sum_mul_linearConst] at h
    have e : (if i = j then 2 else 0 : Matrix (Fin 24) (Fin 24) ℝ) a b =
        ((if i = j then if a = b then 2 else 0 else 0 : ℤ) : ℝ) := by
      split_ifs <;> simp [Matrix.ofNat_apply, *]
    refine Eq.trans ?_ e.symm
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, WeightedAlgebra.genMatrix,
      linearConst_planeAlgebra]
    exact_mod_cast h
  transpose_mul_pairing i := by
    have h0 : ∀ i b c, contractionSum i b (fun a => (if Even (degree a) then 1 else -1) *
        structConst a c 22) = contractionSum i c fun a => structConst b a 22 := by decide +kernel
    have e (b c : Fin 24) : planeAlgebra.pairingConst b c =
        planeAlgebra.parity b * structConst b c 22 := by simp [WeightedAlgebra.pairingConst]
    ext b c
    have h := h0 (1 - i) b c
    simp only [← sum_mul_contractionConst] at h
    rw [Matrix.mul_assoc, Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, e, _root_.mul_assoc,
      ← Finset.mul_sum]
    rw [← _root_.mul_assoc, planeAlgebra.parity_mul_parity, _root_.one_mul]
    simp only [WeightedAlgebra.parity, neg_one_zpow_eq_ite]
    exact_mod_cast (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans h

end BVTheory
