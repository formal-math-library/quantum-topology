import Canon.Lemmas.Burau.Alexander
import Canon.Lemmas.Burau.FixedVectors
import Canon.Lemmas.Braid.Stabilisation

/-!
# The Alexander determinant under stabilisation

A braid on `n` strands, read as a braid on `n + 1` strands, has the Burau matrix `B ⊕ 1`, and a
stabilisation multiplies this matrix by the matrix of the last generator or of its inverse. The
determinant of `1 - B` without its first row and column does not change under a positive
stabilisation and is multiplied by `x⁻¹ y⁻¹` under a negative one; with the normalising power
of `t` this makes the Alexander polynomial of a closed braid invariant under the Markov moves.

## Main definitions

* `Burau.extendOne`: the matrix `C ⊕ 1`.

## Main statements

* `Burau.rep_inclSucc`: the Burau matrix of a braid with one strand added.
* `Burau.det_one_sub_extendOne_mul_blockMat`: the determinant of `1 - (C ⊕ 1) S` for a matrix
  `S` that is a two-by-two block on the two last coordinates.
* `Burau.alex_inclSucc_mul_σ`, `Burau.alex_inclSucc_mul_σ_inv`: the Alexander determinant of
  the two stabilisations of a braid.
-/

namespace Burau

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The matrix `C ⊕ 1`: the matrix `C` on the first `n` rows and columns, the entry `1` in the
last diagonal place, and `0` in the rest of the last row and of the last column. -/
def extendOne (C : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun p q => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) q)
    (fun i => Fin.lastCases 0 (fun j => C i j) q) p

/-- The upper left block of `extendOne C` is `C`. -/
theorem extendOne_castSucc_castSucc (C : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    extendOne C i.castSucc j.castSucc = C i j := by
  simp [extendOne]

/-- The last column of `extendOne C` vanishes above the diagonal. -/
theorem extendOne_castSucc_last (C : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    extendOne C i.castSucc (Fin.last n) = 0 := by
  simp [extendOne]

/-- The last row of `extendOne C` vanishes left of the diagonal. -/
theorem extendOne_last_castSucc (C : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    extendOne C (Fin.last n) j.castSucc = 0 := by
  simp [extendOne]

/-- The last diagonal entry of `extendOne C` is `1`. -/
theorem extendOne_last_last (C : Matrix (Fin n) (Fin n) R) :
    extendOne C (Fin.last n) (Fin.last n) = 1 := by
  simp [extendOne]

/-- The matrix `extendOne C` acts through `C` on the first coordinates of a vector and keeps
the last one. -/
theorem extendOne_mulVec_snoc (C : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (a : R) :
    extendOne C *ᵥ (Fin.snoc v a : Fin (n + 1) → R) = Fin.snoc (C *ᵥ v) a := by
  funext p
  induction p using Fin.lastCases with
  | last =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, extendOne_last_castSucc,
      extendOne_last_last]
  | cast i =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, extendOne_castSucc_castSucc,
      extendOne_castSucc_last]

/-- The Burau matrix of a braid with one strand added is the Burau matrix of the braid,
extended by the entry `1`. -/
theorem rep_inclSucc (x y : Rˣ) (γ : Braid.BraidGroup n) :
    (rep x y (n + 1) (Braid.BraidGroup.inclSucc n γ)).val = extendOne (rep x y n γ).val := by
  apply ext_mulVec
  intro v
  rw [← Fin.snoc_init_self v, rep_map_mulVec_snoc x y (Braid.BraidGroup.inclSucc_σ n),
    extendOne_mulVec_snoc]

/-- The entries of a product with a block matrix on the right. -/
theorem mul_blockMat_apply (A : Matrix (Fin n) (Fin n) R) (M : Matrix (Fin 2) (Fin 2) R)
    (i : Fin (n - 1)) (r s : Fin n) :
    (A * blockMat M i) r s = blockFun M.transpose i (fun l => A r l) s := by
  rw [← blockMat_mulVec, ← blockMat_transpose, Matrix.mulVec_transpose]
  rfl

/-- Replacing the first row by zero commutes with extending a matrix by the entry `1`. -/
theorem diagonal_mul_extendOne (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix.diagonal (fun i : Fin (n + 2) => if i = 0 then (0 : R) else 1) * extendOne C =
      extendOne (Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then (0 : R) else 1) * C) := by
  refine Matrix.ext fun p q => ?_
  rw [Matrix.diagonal_mul]
  induction p using Fin.lastCases with
  | last =>
    rw [if_neg (Fin.last_pos.ne')]
    induction q using Fin.lastCases with
    | last => rw [extendOne_last_last, extendOne_last_last, one_mul]
    | cast j => rw [extendOne_last_castSucc, extendOne_last_castSucc, one_mul]
  | cast i =>
    induction q using Fin.lastCases with
    | last => rw [extendOne_castSucc_last, extendOne_castSucc_last, mul_zero]
    | cast j =>
      rw [extendOne_castSucc_castSucc, extendOne_castSucc_castSucc, Matrix.diagonal_mul]
      congr 2
      rw [eq_iff_iff, ← Fin.castSucc_zero, Fin.castSucc_inj]

/-- The determinant of `1 - (C ⊕ 1) S`, for a matrix `S` that is the two-by-two block `M` on the
two last coordinates: if `M 0 0 + y * M 0 1 = 1` and `M 1 0 = y * (1 - M 1 1)`, then it is
`(1 - M 1 1) * det (1 - C)`. -/
theorem det_one_sub_extendOne_mul_blockMat (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (M : Matrix (Fin 2) (Fin 2) R) (y : R) (h1 : M 0 0 + y * M 0 1 = 1)
    (h2 : M 1 0 = y * (1 - M 1 1)) :
    (1 - extendOne C * blockMat M (Fin.last n : Fin (n + 2 - 1))).det =
      (1 - M 1 1) * (1 - C).det := by
  have hp : lo (Fin.last n : Fin (n + 2 - 1)) = (Fin.last n).castSucc := rfl
  have hq : hi (Fin.last n : Fin (n + 2 - 1)) = Fin.last (n + 1) := rfl
  have hpq : (Fin.last n).castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
  have hne : ∀ j : Fin (n + 1), j.castSucc ≠ Fin.last (n + 1) := fun j =>
    (Fin.castSucc_lt_last j).ne
  set X := extendOne C * blockMat M (Fin.last n : Fin (n + 2 - 1)) with hX
  have hX1 : ∀ i j : Fin (n + 1), X i.castSucc j.castSucc =
      if j = Fin.last n then C i (Fin.last n) * M 0 0 else C i j := by
    intro i j
    rw [hX, mul_blockMat_apply]
    split_ifs with hj
    · subst hj
      rw [← hp, blockFun_lo, hp, hq, extendOne_castSucc_castSucc, extendOne_castSucc_last]
      simp [mul_comm]
    · rw [blockFun_of_ne, extendOne_castSucc_castSucc]
      · rw [hp]
        exact fun e => hj (Fin.castSucc_injective _ e)
      · rw [hq]
        exact hne j
  have hX2 : ∀ i : Fin (n + 1), X i.castSucc (Fin.last (n + 1)) = C i (Fin.last n) * M 0 1 := by
    intro i
    rw [hX, mul_blockMat_apply, ← hq, blockFun_hi, hp, hq, extendOne_castSucc_castSucc,
      extendOne_castSucc_last]
    simp [mul_comm]
  have hX3 : ∀ j : Fin (n + 1), X (Fin.last (n + 1)) j.castSucc =
      if j = Fin.last n then M 1 0 else 0 := by
    intro j
    rw [hX, mul_blockMat_apply]
    split_ifs with hj
    · subst hj
      rw [← hp, blockFun_lo, hp, hq, extendOne_last_castSucc, extendOne_last_last]
      simp
    · rw [blockFun_of_ne, extendOne_last_castSucc]
      · rw [hp]
        exact fun e => hj (Fin.castSucc_injective _ e)
      · rw [hq]
        exact hne j
  have hX4 : X (Fin.last (n + 1)) (Fin.last (n + 1)) = M 1 1 := by
    rw [hX, mul_blockMat_apply, ← hq, blockFun_hi, hp, hq, extendOne_last_castSucc,
      extendOne_last_last]
    simp
  rw [← Matrix.det_updateCol_add_smul_self (1 - X) hpq y,
    Matrix.det_succ_row _ (Fin.last (n + 1)), Fin.sum_univ_castSucc]
  have hrow : ∀ j : Fin (n + 1),
      Matrix.updateCol (1 - X) (Fin.last n).castSucc
        (fun k => (1 - X) k (Fin.last n).castSucc + y • (1 - X) k (Fin.last (n + 1)))
        (Fin.last (n + 1)) j.castSucc = 0 := by
    intro j
    rw [Matrix.updateCol_apply]
    split_ifs with hj
    · rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne hpq.symm, hX3, if_pos rfl,
        Matrix.one_apply_eq, hX4, h2, smul_eq_mul]
      ring
    · rw [Matrix.sub_apply, Matrix.one_apply_ne (hne j).symm, hX3,
        if_neg (fun e => hj (congrArg Fin.castSucc e)), sub_zero]
  have hsub : (Matrix.updateCol (1 - X) (Fin.last n).castSucc
        (fun k => (1 - X) k (Fin.last n).castSucc + y • (1 - X) k (Fin.last (n + 1)))).submatrix
        (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove = 1 - C := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.updateCol_apply]
    split_ifs with hj
    · have hj' : j = Fin.last n := Fin.castSucc_injective _ hj
      subst hj'
      rw [Matrix.sub_apply, Matrix.sub_apply, hX1, if_pos rfl, hX2,
        Matrix.one_apply_ne (hne i), smul_eq_mul, Matrix.sub_apply]
      by_cases hi : i = Fin.last n
      · subst hi
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
        linear_combination (-C (Fin.last n) (Fin.last n)) * h1
      · rw [Matrix.one_apply_ne (fun e => hi (Fin.castSucc_injective _ e)),
          Matrix.one_apply_ne hi]
        linear_combination (-C i (Fin.last n)) * h1
    · have hj' : j ≠ Fin.last n := fun e => hj (congrArg Fin.castSucc e)
      rw [Matrix.sub_apply, hX1, if_neg hj', Matrix.sub_apply]
      congr 1
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne hij,
          Matrix.one_apply_ne (fun e => hij (Fin.castSucc_injective _ e))]
  rw [Finset.sum_eq_zero (fun j _ => by rw [hrow j, mul_zero, zero_mul]), zero_add, hsub,
    Matrix.updateCol_apply, if_neg hpq.symm, Matrix.sub_apply, Matrix.one_apply_eq, hX4]
  simp

/-- A positive stabilisation, which adds a strand and a positive crossing of the two last
strands, does not change the Alexander determinant. -/
theorem alex_inclSucc_mul_σ (x y : Rˣ) (γ : Braid.BraidGroup (n + 1)) :
    alex x y (Braid.BraidGroup.inclSucc (n + 1) γ *
      Braid.BraidGroup.σ (n := n + 2) (Fin.last n)) = alex x y γ := by
  rw [alex_eq_det_one_sub_diagonal_mul, alex_eq_det_one_sub_diagonal_mul, map_mul,
    Units.val_mul, rep_inclSucc, rep_σ, gen_val, ← Matrix.mul_assoc, diagonal_mul_extendOne,
    det_one_sub_extendOne_mul_blockMat _ _ (y : R)]
  · simp [block]
  · simp only [block, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    ring
  · simp [block]

/-- A negative stabilisation, which adds a strand and a negative crossing of the two last
strands, multiplies the Alexander determinant by `x⁻¹ y⁻¹`. -/
theorem alex_inclSucc_mul_σ_inv (x y : Rˣ) (γ : Braid.BraidGroup (n + 1)) :
    alex x y (Braid.BraidGroup.inclSucc (n + 1) γ *
      (Braid.BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹) =
      ((x⁻¹ : Rˣ) : R) * ((y⁻¹ : Rˣ) : R) * alex x y γ := by
  have hy : (y : R) * ((y⁻¹ : Rˣ) : R) = 1 := Units.mul_inv y
  rw [alex_eq_det_one_sub_diagonal_mul, alex_eq_det_one_sub_diagonal_mul, map_mul,
    Units.val_mul, rep_inclSucc, map_inv, rep_σ, gen_inv_val, ← Matrix.mul_assoc,
    diagonal_mul_extendOne, det_one_sub_extendOne_mul_blockMat _ _ (y : R)]
  · simp [blockInv]
  · simp only [blockInv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    linear_combination hy
  · simp only [blockInv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    linear_combination (-((x⁻¹ : Rˣ) : R)) * hy

end Burau
