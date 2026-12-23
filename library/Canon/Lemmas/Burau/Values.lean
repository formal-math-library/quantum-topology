import Canon.Lemmas.Burau.Alexander
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Burau matrices and Alexander determinants of small braids

Explicit Burau matrices of the generators of the braid groups on two and three strands, for
the two-parameter family `Burau.rep x y`, and the Alexander determinants of some braids: the
powers of the generator on two strands, whose closures are the torus links of type `(2, k)`,
a braid on three strands whose closure is the unknot, and the braid of the figure-eight knot.
-/

open Braid.BraidGroup

namespace Burau

variable {R : Type*} [CommRing R]

/-- The Alexander determinant of a braid on `n + 1` strands is the determinant of `1 - B`
without its first row and column, the remaining rows and columns being numbered by
`Fin.succ`. -/
theorem alex_succ {n : ℕ} (x y : Rˣ) (β : Braid.BraidGroup (n + 1)) :
    alex x y β = ((1 - (rep x y (n + 1) β : Matrix (Fin (n + 1)) (Fin (n + 1)) R)).submatrix
      Fin.succ Fin.succ).det := rfl

/-- The Alexander determinant of the braid on one strand is `1`. -/
theorem alex_one_strand (x y : Rˣ) (β : Braid.BraidGroup 1) : alex x y β = 1 := by
  rw [alex_succ, Matrix.det_isEmpty]

/-- The Burau matrix of the generator of the braid group on two strands. -/
theorem gen_two (x y : Rˣ) :
    ((gen x y (0 : Fin (2 - 1)) : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) =
      !![1 - (x : R) * y, x; y, 0] := by
  rw [gen_val]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [blockMat, block, lo, hi]

/-- The inverse of the Burau matrix of the generator of the braid group on two strands. -/
theorem gen_inv_two (x y : Rˣ) :
    (((gen x y (0 : Fin (2 - 1)))⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) =
      !![0, ((y⁻¹ : Rˣ) : R); ((x⁻¹ : Rˣ) : R), 1 - ((x⁻¹ : Rˣ) : R) * ((y⁻¹ : Rˣ) : R)] := by
  rw [gen_inv_val]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [blockMat, blockInv, lo, hi]

/-- The Burau matrix of the first generator of the braid group on three strands. -/
theorem gen_three_zero (x y : Rˣ) :
    ((gen x y (0 : Fin (3 - 1)) : (Matrix (Fin 3) (Fin 3) R)ˣ) : Matrix (Fin 3) (Fin 3) R) =
      !![1 - (x : R) * y, x, 0; y, 0, 0; 0, 0, 1] := by
  rw [gen_val]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [blockMat, block, lo, hi]

/-- The Burau matrix of the second generator of the braid group on three strands. -/
theorem gen_three_one (x y : Rˣ) :
    ((gen x y (1 : Fin (3 - 1)) : (Matrix (Fin 3) (Fin 3) R)ˣ) : Matrix (Fin 3) (Fin 3) R) =
      !![1, 0, 0; 0, 1 - (x : R) * y, x; 0, y, 0] := by
  rw [gen_val]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [blockMat, block, lo, hi]

/-- The inverse of the Burau matrix of the second generator of the braid group on three
strands. -/
theorem gen_inv_three_one (x y : Rˣ) :
    (((gen x y (1 : Fin (3 - 1)))⁻¹ : (Matrix (Fin 3) (Fin 3) R)ˣ) :
      Matrix (Fin 3) (Fin 3) R) =
      !![1, 0, 0; 0, 0, ((y⁻¹ : Rˣ) : R);
        0, ((x⁻¹ : Rˣ) : R), 1 - ((x⁻¹ : Rˣ) : R) * ((y⁻¹ : Rˣ) : R)] := by
  rw [gen_inv_val]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [blockMat, blockInv, lo, hi]

/-- The powers of the Burau matrix of the generator of the braid group on two strands, in
terms of the sums `g = 1 - x y + (x y)² - ⋯` with `k` terms. -/
theorem gen_two_pow (x y : Rˣ) (k : ℕ) :
    ((gen x y (0 : Fin (2 - 1)) : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) ^ k =
      !![1 - (x : R) * y * ∑ j ∈ Finset.range k, (-((x : R) * y)) ^ j,
          x * ∑ j ∈ Finset.range k, (-((x : R) * y)) ^ j;
        y * ∑ j ∈ Finset.range k, (-((x : R) * y)) ^ j,
          1 - ∑ j ∈ Finset.range k, (-((x : R) * y)) ^ j] := by
  induction k with
  | zero =>
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  | succ k ih =>
    have hg : ∑ j ∈ Finset.range (k + 1), (-((x : R) * y)) ^ j =
        1 - (x : R) * y * ∑ j ∈ Finset.range k, (-((x : R) * y)) ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [pow_succ, ih, gen_two, hg]
    set g := ∑ j ∈ Finset.range k, (-((x : R) * y)) ^ j
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The Alexander determinant of the `k`-th power of the generator of the braid group on two
strands, whose closure is the torus link of type `(2, k)`: the alternating sum
`1 - x y + (x y)² - ⋯` with `k` terms. -/
theorem alex_two_σ_pow (x y : Rˣ) (k : ℕ) :
    alex x y ((σ 0 : Braid.BraidGroup 2) ^ k) = ∑ j ∈ Finset.range k, (-((x : R) * y)) ^ j := by
  rw [alex_succ, map_pow, rep_σ, Units.val_pow_eq_pow_val, gen_two_pow]
  simp [Matrix.det_unique]

/-- The Alexander determinant of the inverse of the generator of the braid group on two
strands, whose closure is the unknot. -/
theorem alex_two_σ_inv (x y : Rˣ) :
    alex x y ((σ 0 : Braid.BraidGroup 2)⁻¹) = ((x⁻¹ : Rˣ) : R) * ((y⁻¹ : Rˣ) : R) := by
  rw [alex_succ, map_inv, rep_σ, gen_inv_two]
  simp [Matrix.det_unique]

/-- The Alexander determinant of the braid `σ 0 * σ 1` on three strands, whose closure is the
unknot. -/
theorem alex_three_σ_mul_σ (x y : Rˣ) : alex x y (σ 0 * σ 1 : Braid.BraidGroup 3) = 1 := by
  rw [alex_succ, map_mul, rep_σ, rep_σ, Units.val_mul, gen_three_zero, gen_three_one]
  simp [Matrix.det_fin_two]

/-- The Alexander determinant of the braid `σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹` on three strands,
whose closure is the figure-eight knot, for the parameters `t` and `1`. -/
theorem alex_figureEight (t : Rˣ) :
    alex t 1 (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3) =
      -((t⁻¹ : Rˣ) : R) ^ 2 + 3 * ((t⁻¹ : Rˣ) : R) - 1 := by
  have h : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  rw [alex_succ, map_mul, map_mul, map_mul, map_inv, rep_σ, rep_σ, Units.val_mul,
    Units.val_mul, Units.val_mul, gen_three_zero, gen_inv_three_one]
  simp [Matrix.det_fin_two]
  linear_combination (((t⁻¹ : Rˣ) : R) - 1) * h

end Burau
