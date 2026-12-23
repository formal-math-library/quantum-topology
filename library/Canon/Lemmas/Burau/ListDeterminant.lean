/-
Determinants of matrices of integer coefficient lists.
-/
import Canon.Lemmas.Burau.ReducedVector
import Canon.Lemmas.Burau.Rep
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Determinants on integer coefficient lists

The determinant of a matrix of coefficient lists by expansion along the first row, in a form that
the kernel can evaluate, and the resulting computation of the Alexander determinant of a braid
word.

* `Burau.polyDet`: the expansion.
* `Burau.det_of_polyAt`: it is the determinant.
* `Burau.pow_smul_sub_one_eq_of`: the matrix `x ^ c (ρ - 1)` of a word in coefficient lists.
-/

namespace Burau

open Matrix

variable {R : Type*} [CommRing R]

/-- The product of two coefficient lists. -/
def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (q.map (a * ·)) (0 :: polyMul p q)

/-- The value of a scaled coefficient list. -/
theorem polyAt_map_mul (x : R) (a : ℤ) (p : List ℤ) :
    polyAt x (p.map (a * ·)) = (a : R) * polyAt x p := by
  induction p with
  | nil => simp [polyAt]
  | cons b p ih =>
    simp only [List.map_cons, polyAt, ih, Int.cast_mul]
    ring

/-- The value of a product of coefficient lists. -/
theorem polyAt_polyMul (x : R) (p q : List ℤ) :
    polyAt x (polyMul p q) = polyAt x p * polyAt x q := by
  induction p with
  | nil => simp [polyMul, polyAt]
  | cons a p ih =>
    simp only [polyMul, polyAt_polyAdd, polyAt_map_mul, polyAt, ih, Int.cast_zero]
    ring

/-- The value of a sum of a list of coefficient lists. -/
theorem polyAt_foldr (x : R) (l : List (List ℤ)) :
    polyAt x (l.foldr polyAdd []) = (l.map (polyAt x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [polyAt_polyAdd, ih]

/-- The determinant of a matrix of coefficient lists, by expansion along the first row. -/
def polyDet : ℕ → (ℕ → ℕ → List ℤ) → List ℤ
  | 0, _ => [1]
  | k + 1, M => (List.ofFn fun j : Fin (k + 1) =>
      polyMul ((M 0 j.val).map ((-1) ^ j.val * ·))
        (polyDet k fun i l => M (i + 1) (if l < j.val then l else l + 1))).foldr polyAdd []

/-- `Burau.polyDet` computes the determinant. -/
theorem det_of_polyAt (x : R) : ∀ (k : ℕ) (M : ℕ → ℕ → List ℤ),
    (Matrix.of fun i j : Fin k => polyAt x (M i j)).det = polyAt x (polyDet k M)
  | 0, _ => by simp [polyDet, polyAt]
  | k + 1, M => by
    rw [Matrix.det_succ_row_zero, polyDet, polyAt_foldr, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.comp_apply, polyAt_polyMul, polyAt_map_mul, ← det_of_polyAt x k]
    congr 1
    · simp
    · congr 1
      ext i l
      have h : (j.succAbove l).val = if l.val < j.val then l.val else l.val + 1 := by
        rw [Fin.succAbove]
        split_ifs with h1 <;> simp_all [Fin.lt_def]
      simp [h]

/-- The entry `(i, j)` of `x ^ c (ρ - 1)` of a word on `N + 1` strands with `c` negative letters,
as a coefficient list. -/
def subOneEntry (N : ℕ) (w : List (ℕ × Bool)) (i j : ℕ) : List ℤ :=
  polyAdd ((redRun w ((List.range N).map fun l => if l = i then [1] else [])).getD j [])
    (if i = j then List.replicate (w.countP fun a => !a.2) 0 ++ [-1] else [])

/-- The value of a monomial. -/
theorem polyAt_replicate_append (x : R) (c : ℕ) (a : ℤ) :
    polyAt x (List.replicate c 0 ++ [a]) = x ^ c * (a : R) := by
  induction c with
  | zero => simp [polyAt]
  | succ c ih =>
    simp only [List.replicate_succ, List.cons_append, polyAt, ih, Int.cast_zero]
    ring

/-- **The matrix `x ^ c (ρ - 1)` of a word**, for a homomorphism `ρ` with the reduced Burau
matrices as images of the generators. -/
theorem pow_smul_sub_one_eq_of {n : ℕ} (x : R)
    (ρ : Braid.BraidGroup n →* (Matrix (Fin (n - 1)) (Fin (n - 1)) R)ˣ)
    (hρ : ∀ i : Fin (n - 1), (ρ (Braid.BraidGroup.σ i)).val = reducedMat x i)
    (w : List (Fin (n - 1) × Bool)) :
    x ^ w.countP (fun a => !a.2) •
        ((ρ (Braid.BraidGroup.mk n (FreeGroup.mk w))).val - 1) =
      Matrix.of fun i j : Fin (n - 1) =>
        polyAt x (subOneEntry (n - 1) (w.map fun a => (a.1.val, a.2)) i j) := by
  ext i j
  set L := (List.range (n - 1)).map fun l => if l = i.val then [(1 : ℤ)] else [] with hL
  have hunit : (polyVec x L : Fin (n - 1) → R) = Pi.single i 1 := by
    funext l
    rcases eq_or_ne l i with rfl | h
    · simp [polyVec, hL, List.getD, polyAt]
    · simp [polyVec, hL, List.getD, polyAt, h, Fin.val_ne_of_ne h]
  have hlen : L.length = n - 1 := by simp [hL]
  have key := congrFun (pow_smul_vecMul_mk x ρ hρ w L hlen.le fun a _ => by
    rw [hlen]; exact a.1.isLt) j
  rw [hunit, Matrix.single_one_vecMul] at key
  have hc : (w.map fun a => (a.1.val, a.2)).countP (fun a => !a.2) = w.countP fun a => !a.2 := by
    rw [List.countP_map]
    rfl
  simp only [Matrix.of_apply, subOneEntry, polyAt_polyAdd, hc, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, mul_sub]
  rw [← hL]
  simp only [polyVec, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] at key
  rw [← key]
  rcases eq_or_ne i j with rfl | h
  · simp [polyAt_replicate_append, sub_eq_add_neg]
  · simp [h, Fin.val_ne_of_ne h, polyAt]

end Burau
