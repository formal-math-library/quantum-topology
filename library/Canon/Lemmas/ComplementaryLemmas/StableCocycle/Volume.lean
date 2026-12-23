/-
The signed volume of a simplex in a cube.
-/
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The signed volume of a simplex

The signed volume of a simplex with `n + 1` vertices in an `n`-dimensional space, as a determinant
in the coordinates of the vertices.

## Main definitions

* `ComplementaryLemmas.StableCocycle.volume`
-/

namespace ComplementaryLemmas.StableCocycle

variable {n : ℕ}

/-- The signed volume of the simplex with the given coordinate functions on the vertices. -/
def volume (n : ℕ) : (Fin (n + 1) → ℚ) [⋀^Fin n]→ₗ[ℚ] ℚ :=
  Matrix.detRowAlternating.curryLeft 1

/-- The signed volume as a determinant. -/
theorem volume_apply (w : Fin n → Fin (n + 1) → ℚ) :
    volume n w = Matrix.det (Matrix.of (Matrix.vecCons 1 w)) :=
  rfl

/-- A simplex with a constant coordinate has no volume. -/
theorem volume_eq_zero (w : Fin n → Fin (n + 1) → ℚ) {j : Fin n} {c : ℚ} (h : ∀ i, w j i = c) :
    volume n w = 0 := by
  have h' : w j = c • 1 := funext fun i => by simp [h i]
  have h₁ : volume n (Function.update w j 1) = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero j).symm (by simp)
  rw [← Function.update_eq_self j w, h', (volume n).map_update_smul, h₁, smul_zero]

/-- The volumes of the faces of a simplex cancel. -/
theorem sum_volume (w : Fin n → Fin (n + 2) → ℚ) :
    ∑ j : Fin (n + 2), (-1 : ℚ) ^ (j : ℕ) * volume n (fun l i => w l (j.succAbove i)) = 0 := by
  have h := Matrix.det_succ_row_zero (Matrix.of (Matrix.vecCons 1 (Matrix.vecCons 1 w)))
  rw [Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by simp) (by rfl)] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h.symm
  rw [volume_apply]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Pi.one_apply, mul_one]
  congr 2
  ext l i
  refine Fin.cases ?_ (fun l => ?_) l <;> simp

/-- The vertex that is repeated at `k`, left out at `i`. -/
theorem predAbove_succAbove_coe (k j : Fin (n + 1)) (i : Fin (n + 2)) :
    (k.predAbove (i.succAbove j) : ℕ) =
      if (j : ℕ) < i then if (k : ℕ) < j then (j : ℕ) - 1 else (j : ℕ)
      else if (k : ℕ) ≤ j then (j : ℕ) else (j : ℕ) + 1 := by
  have h (l : Fin (n + 2)) :
      (k.predAbove l : ℕ) = if (k : ℕ) < l then (l : ℕ) - 1 else (l : ℕ) := by
    rw [Fin.predAbove]
    split_ifs with h₁ h₂ h₂
    · simp
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · simp
  have h' : (i.succAbove j : ℕ) = if (j : ℕ) < i then (j : ℕ) else (j : ℕ) + 1 := by
    rw [Fin.succAbove]
    split_ifs with h₁ h₂ h₂
    · simp
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · simp
  rw [h, h']
  split_ifs <;> omega

/-- The volume of a simplex of a prism. -/
theorem volume_snoc (w : Fin n → Fin (n + 1) → ℚ) (k : Fin (n + 1)) :
    volume (n + 1) (Fin.snoc (fun l i => w l (k.predAbove i))
      fun i => if i ≤ k.castSucc then 0 else 1) = (-1) ^ (n + k : ℕ) * volume n w := by
  have h (l : Fin (n + 1)) (i : Fin (n + 2)) : (Matrix.vecCons 1 (Fin.snoc (fun l i => w l
      (k.predAbove i)) fun i => if i ≤ k.castSucc then 0 else 1) : Fin (n + 2) → Fin (n + 2) → ℚ)
        l.castSucc i = (Matrix.vecCons 1 w : Fin (n + 1) → Fin (n + 1) → ℚ) l (k.predAbove i) := by
    refine Fin.cases rfl (fun l => ?_) l
    simp
  have h' (i : Fin (n + 2)) : (Matrix.vecCons 1 (Fin.snoc (fun l i => w l (k.predAbove i))
      fun i => if i ≤ k.castSucc then 0 else 1) : Fin (n + 2) → Fin (n + 2) → ℚ)
        (Fin.last (n + 1)) i = if i ≤ k.castSucc then 0 else 1 := by
    simp [← Fin.succ_last]
  rw [volume_apply, Matrix.det_succ_row _ (Fin.last (n + 1)), Finset.sum_eq_single k.succ]
  · rw [Matrix.of_apply, h', if_neg (by simp [Fin.le_def]), mul_one, Fin.val_last, Fin.val_succ,
      show n + 1 + (k + 1) = n + k + 2 by omega, pow_add, neg_one_sq, mul_one, volume_apply]
    congr 2
    ext l i
    have e : k.predAbove (k.succ.succAbove i) = i := Fin.ext <| by
      rw [predAbove_succAbove_coe, Fin.val_succ]
      split_ifs <;> omega
    rw [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.of_apply, h, Matrix.of_apply, e]
  · intro i _ hi
    rw [Matrix.of_apply, h']
    split_ifs with hk
    · simp
    · have := i.isLt
      rw [Fin.le_def, Fin.val_castSucc] at hk
      rw [Ne, Fin.ext_iff, Fin.val_succ] at hi
      obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), (j : ℕ) = k + 1 := ⟨⟨k + 1, by omega⟩, rfl⟩
      have e : k.predAbove (i.succAbove k) = k.predAbove (i.succAbove j) := Fin.ext <| by
        rw [predAbove_succAbove_coe, predAbove_succAbove_coe]
        split_ifs <;> omega
      rw [Matrix.det_zero_of_column_eq (fun h => by omega : k ≠ j) fun l => ?_, mul_zero]
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.of_apply, h, e]
  · simp

end ComplementaryLemmas.StableCocycle
