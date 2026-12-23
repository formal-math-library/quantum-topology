import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.ElementaryComplete
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.Lemmas.SymmetricFunction.HomogeneousPolynomials
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The Schur function of a column

The determinant of Jacobi and Trudi of a column is a cofactor of the unitriangular matrix of the
complete functions, and so the coefficient of the inverse series: an elementary function.

## Main results

* `ComplementaryLemmas.SchurColumn.jtDet_one`: the determinant of a column.
* `ComplementaryLemmas.SchurColumn.map_schur_column`: its value in finitely many variables.
-/

open Finset Matrix MvPolynomial

namespace ComplementaryLemmas.SchurColumn

/-- The determinant of a column is, up to sign, the coefficient of the inverse series. -/
theorem jtDet_one {C : Type*} [CommRing C] {g h : ℕ → C} (h0 : h 0 = 1)
    (hg : ∀ n, ∑ x ∈ antidiagonal n, g x.1 * h x.2 = if n = 0 then 1 else 0) (k : ℕ) :
    JacobiTrudi.jtDet h (fun _ : Fin k => 1) = (-1) ^ k * g k := by
  let L : Matrix (Fin (k + 1)) (Fin (k + 1)) C :=
    Matrix.of fun i j => JacobiTrudi.extend h ((i : ℤ) - (j : ℕ))
  have hLij (i j) : L i j = JacobiTrudi.extend h ((i : ℤ) - (j : ℕ)) := rfl
  have hL : L.det = 1 := by
    rw [← det_transpose, det_of_isUpperTriangular fun i j (hij : j < i) => ?_]
    · exact prod_eq_one fun i _ => by
        rw [transpose_apply, hLij, sub_self, ← Nat.cast_zero, JacobiTrudi.extend_natCast, h0]
    · rw [transpose_apply, hLij, JacobiTrudi.extend_of_neg]
      exact sub_neg.2 (Int.ofNat_lt.2 hij)
  have hv : (L *ᵥ fun j : Fin (k + 1) => g j) = Pi.single 0 1 := by
    ext i
    have h1 : (L *ᵥ fun j : Fin (k + 1) => g j) i =
        ∑ j ∈ range (k + 1), JacobiTrudi.extend h ((i : ℤ) - j) * g j :=
      Fin.sum_univ_eq_sum_range (fun j => JacobiTrudi.extend h ((i : ℤ) - j) * g j) _
    rw [h1, ← sum_subset (range_subset_range.2 i.isLt) fun j _ hj => by
      rw [JacobiTrudi.extend_of_neg h (by have := mt mem_range.2 hj; omega), zero_mul]]
    have h2 := hg i
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
    rw [Pi.single_apply, if_congr (show i = 0 ↔ (i : ℕ) = 0 from Fin.ext_iff) rfl rfl, ← h2]
    refine sum_congr rfl fun j hj => ?_
    rw [mul_comm, ← Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hj)), JacobiTrudi.extend_natCast]
  have h1 : (fun j : Fin (k + 1) => g j) = L.adjugate *ᵥ Pi.single 0 1 := by
    rw [← hv, mulVec_mulVec, adjugate_mul, hL, one_smul, one_mulVec]
  have h2 := congrFun h1 (Fin.last k)
  rw [mulVec_single_one, col_apply, adjugate_fin_succ_eq_det_submatrix, ← det_transpose] at h2
  have h3 : (L.submatrix (Fin.succAbove 0) (Fin.last k).succAbove)ᵀ.det =
      JacobiTrudi.jtDet h (fun _ : Fin k => 1) := congrArg det (by
    ext i j
    rw [transpose_apply, submatrix_apply, hLij, of_apply, Fin.succAbove_zero, Fin.succAbove_last,
      Fin.val_succ, Fin.val_castSucc]
    exact congrArg _ (by push_cast; ring))
  rw [h3, Fin.val_last, Fin.val_zero, zero_add] at h2
  rw [h2, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- **The Schur function of a column** in finitely many variables is the elementary symmetric
polynomial. -/
theorem map_schur_column {R : Type*} [CommRing R] {N : ℕ}
    (φ : MvPolynomial ℕ R →+* MvPolynomial (Fin N) R)
    (hφ : ∀ m, φ (X m) = JacobiTrudi.completeHom X (m + 1)) (μ : YoungDiagram)
    (hμ : μ.rowLen 0 = 1) : φ (SymmetricFunction.schur R μ) = esymm (Fin N) R (μ.colLen 0) := by
  have h1 (i : Fin (μ.colLen 0)) : μ.rowLen i = 1 := by
    have h := YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 i.isLt)
    have := μ.rowLen_anti 0 i (Nat.zero_le i)
    omega
  rw [JacobiTrudi.map_schur φ (hsymm_zero (Fin N) R) (fun m => (hφ m).trans
    (JacobiTrudi.completeHom_X_eq_hsymm R _)) μ le_rfl, funext h1, jtDet_one (hsymm_zero (Fin N) R)
      (g := fun k => (-1) ^ k * esymm (Fin N) R k) fun n => ?_]
  · rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · have h := congrArg (PowerSeries.coeff n)
      (FurtherTheory.SymmetricLimit.mk_esymm_mul_mk_hsymm (σ := Fin N) (R := R))
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
    simpa only [PowerSeries.coeff_mk] using h

end ComplementaryLemmas.SchurColumn
