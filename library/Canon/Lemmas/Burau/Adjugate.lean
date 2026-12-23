import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-!
# The adjugate of a matrix with given kernel vectors

Lemmas on adjugates that hold over any commutative ring.

## Main statements

* `Burau.det_one_add_vecMulVec`: the determinant of `1 + v wᵀ` is `1 + w ⬝ v`.
* `Burau.adjugate_eq_smul_vecMulVec`: if `A r = 0` and `s A = 0` for vectors `r`, `s` with first
  coordinate `1`, then the adjugate of `A` is `(adjugate A) 0 0 • r sᵀ`. In particular all
  cofactors of `A` are multiples of the first one.
* `Burau.adjugate_mulVec_of_mulVec_eq`, `Burau.vecMul_adjugate_of_vecMul_eq`: the adjugate of a
  matrix that fixes a vector multiplies it by the determinant.
-/

namespace Burau

variable {R : Type*} [CommRing R]

/-- The determinant of the identity plus a matrix of rank at most one. -/
theorem det_one_add_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (v w : ι → R) :
    (1 + Matrix.vecMulVec v w).det = 1 + w ⬝ᵥ v := by
  rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]

/-- A square matrix `A` with `A r = 0` and `s A = 0`, where the vectors `r` and `s` have
first coordinate `1`: the adjugate of `A` is its first entry times the matrix `r sᵀ`. -/
theorem adjugate_eq_smul_vecMulVec {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (r s : Fin (n + 1) → R) (hr : r 0 = 1) (hs : s 0 = 1)
    (hAr : A.mulVec r = 0) (hsA : Matrix.vecMul s A = 0) :
    A.adjugate = A.adjugate 0 0 • Matrix.vecMulVec r s := by
  set e : Fin (n + 1) → R := Pi.single 0 1 with he
  set Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R := 1 + Matrix.vecMulVec (r - e) e with hQ
  set P : Matrix (Fin (n + 1)) (Fin (n + 1)) R := 1 + Matrix.vecMulVec e (s - e) with hP
  have hdetQ : Q.det = 1 := by
    rw [hQ, det_one_add_vecMulVec, he, single_dotProduct]
    simp [hr]
  have hdetP : P.det = 1 := by
    rw [hP, det_one_add_vecMulVec, he, dotProduct_single]
    simp [hs]
  have hQe : Q.mulVec e = r := by
    rw [hQ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, he,
      single_dotProduct]
    funext k
    simp
  have hPe : Matrix.vecMul e P = s := by
    rw [hP, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_vecMulVec, he,
      single_dotProduct]
    funext k
    simp
  have he0 : e 0 = 1 := by simp [he]
  have hek : ∀ k : Fin (n + 1), k ≠ 0 → e k = 0 := fun k hk => by simp [he, hk]
  -- the matrix `P * A * Q` is `A` with its first row and column replaced by zero
  have hZ : ∀ i j, (P * A * Q) i j = if i = 0 ∨ j = 0 then 0 else A i j := by
    intro i j
    have h1 : A * Q = A - Matrix.vecMulVec (A.mulVec e) e := by
      rw [hQ, Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_sub, hAr,
        zero_sub, Matrix.neg_vecMulVec, sub_eq_add_neg]
    have h2 : Matrix.vecMul (s - e) (A * Q) = - Matrix.vecMul e (A * Q) := by
      rw [Matrix.sub_vecMul, ← Matrix.vecMul_vecMul, hsA, Matrix.zero_vecMul, zero_sub]
    have h3 : P * A * Q = A * Q - Matrix.vecMulVec e (Matrix.vecMul e (A * Q)) := by
      rw [Matrix.mul_assoc, hP, Matrix.add_mul, Matrix.one_mul, Matrix.vecMulVec_mul, h2,
        Matrix.vecMulVec_neg, sub_eq_add_neg]
    have h4 : ∀ k l, (A * Q) k l = A k l - A k 0 * e l := by
      intro k l
      rw [h1, Matrix.sub_apply, Matrix.vecMulVec_apply, he, Matrix.mulVec_single_one]
      rfl
    have h5 : ∀ l, Matrix.vecMul e (A * Q) l = (A * Q) 0 l := by
      intro l
      rw [he, Matrix.single_one_vecMul]
      rfl
    rw [h3, Matrix.sub_apply, Matrix.vecMulVec_apply, h5, h4, h4]
    by_cases hi : i = 0
    · subst hi
      simp [he0]
    · by_cases hj : j = 0
      · subst hj
        simp [hi, he0]
      · simp [hi, hj, hek i hi, hek j hj]
  have hadjZ : (P * A * Q).adjugate = A.adjugate 0 0 • Matrix.vecMulVec e e := by
    ext i j
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.adjugate_fin_succ_eq_det_submatrix]
    by_cases hj : j = 0
    · subst hj
      by_cases hi : i = 0
      · subst hi
        have : (P * A * Q).submatrix (Fin.succAbove 0) (Fin.succAbove 0) =
            A.submatrix (Fin.succAbove 0) (Fin.succAbove 0) := by
          ext k l
          simp [hZ, Fin.succ_ne_zero]
        rw [this]
        simp [he0]
      · have hn : NeZero n := ⟨by
          rintro rfl
          exact hi (Fin.eq_zero i)⟩
        rw [Matrix.det_eq_zero_of_column_eq_zero (0 : Fin n)]
        · simp [he0, hek i hi]
        · intro k
          simp [hZ, Fin.succAbove_ne_zero_zero hi]
    · have hn : NeZero n := ⟨by
        rintro rfl
        exact hj (Fin.eq_zero j)⟩
      rw [Matrix.det_eq_zero_of_row_eq_zero (0 : Fin n)]
      · simp [hek j hj]
      · intro k
        simp [hZ, Fin.succAbove_ne_zero_zero hj]
  have e1 : Q * Q.adjugate = 1 := by rw [Matrix.mul_adjugate, hdetQ, one_smul]
  have e2 : P.adjugate * P = 1 := by rw [Matrix.adjugate_mul, hdetP, one_smul]
  calc A.adjugate = (Q * Q.adjugate) * A.adjugate * (P.adjugate * P) := by
        rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (P * A * Q).adjugate * P := by
        simp only [Matrix.adjugate_mul_distrib, Matrix.mul_assoc]
    _ = A.adjugate 0 0 • Matrix.vecMulVec r s := by
        rw [hadjZ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
          Matrix.vecMulVec_mul, hQe, hPe]
/-- The adjugate of a matrix that fixes a vector `r` multiplies `r` by the determinant. -/
theorem adjugate_mulVec_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι R) (r : ι → R) (h : X.mulVec r = r) :
    X.adjugate.mulVec r = X.det • r := by
  conv_lhs => rw [← h]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The adjugate of a matrix that fixes a row vector `r` multiplies `r` by the determinant. -/
theorem vecMul_adjugate_of_vecMul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι R) (r : ι → R) (h : Matrix.vecMul r X = r) :
    Matrix.vecMul r X.adjugate = X.det • r := by
  conv_lhs => rw [← h]
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]

end Burau
