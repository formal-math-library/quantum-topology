/-
The determinants of the S-matrix of U(N).
-/
import Canon.Lemmas.ChernSimons.UnitaryCategory.Label
import Mathlib.GroupTheory.Perm.Fin

/-!
# The alternating sums of the S-matrix of `U(N)`

The invariant of the Hopf link coloured by two weights of `U(N)` at level `k` is, up to a factor, the
determinant of the matrix `exp (2πi a_i b_j / l)`, `l = k + N`.

* `ChernSimons.hopfDet`: this determinant.
* `ChernSimons.hopfDet_add_add`: a translation of both arguments.
* `ChernSimons.hopfDet_rotateUp`: the simple current multiplies it by a root of unity.
* `ChernSimons.unitarySMatrix_div`: the normalised S-matrix.

This file contains lemmas and auxiliary definitions only.
-/

open Finset
open scoped Real ComplexConjugate

namespace ChernSimons

variable {N k : ℕ}

/-- The determinant of `exp (2πi a_i b_j / (k + N))`. -/
noncomputable def hopfDet (k : ℕ) (a b : Fin N → ℝ) : ℂ :=
  (Matrix.of fun i j : Fin N =>
    Complex.exp (2 * π * Complex.I * ((a i : ℂ) * (b j : ℂ)) / ((k + N : ℕ) : ℂ))).det

theorem hopfDet_comm (k : ℕ) (a b : Fin N → ℝ) : hopfDet k a b = hopfDet k b a := by
  unfold hopfDet
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [mul_comm (a j : ℂ)]

/-- Translating both arguments of sum zero multiplies the determinant by `exp (2πi N x y / l)`. -/
theorem hopfDet_add_add (k : ℕ) {a b : Fin N → ℝ} (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (x y : ℝ) : hopfDet k (fun i => a i + x) (fun i => b i + y) =
      hopfDet k a b * Complex.exp (2 * π * Complex.I * (N * (x * y)) / ((k + N : ℕ) : ℂ)) := by
  have ha' : ∑ i, (a i : ℂ) = 0 := by exact_mod_cast congrArg (Complex.ofReal) ha
  have hb' : ∑ i, (b i : ℂ) = 0 := by exact_mod_cast congrArg (Complex.ofReal) hb
  let u : Fin N → ℂ := fun i =>
    Complex.exp (2 * π * Complex.I * ((a i : ℂ) * y + x * y) / ((k + N : ℕ) : ℂ))
  let v : Fin N → ℂ := fun j =>
    Complex.exp (2 * π * Complex.I * (x * (b j : ℂ)) / ((k + N : ℕ) : ℂ))
  have h1 : (Matrix.of fun i j : Fin N => Complex.exp (2 * π * Complex.I *
      (((a i + x : ℝ) : ℂ) * ((b j + y : ℝ) : ℂ)) / ((k + N : ℕ) : ℂ))) =
      Matrix.of fun i j => u i * (Matrix.of fun i j : Fin N => v j * (Matrix.of fun i j : Fin N =>
        Complex.exp (2 * π * Complex.I * ((a i : ℂ) * (b j : ℂ)) / ((k + N : ℕ) : ℂ))) i j) i j := by
    ext i j
    simp only [Matrix.of_apply, u, v]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hu : ∏ i, u i = Complex.exp (2 * π * Complex.I * (N * (x * y)) / ((k + N : ℕ) : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ha', zero_mul,
      zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv : ∏ i, v i = 1 := by
    rw [← Complex.exp_sum, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, hb', mul_zero,
      mul_zero, zero_div, Complex.exp_zero]
  unfold hopfDet
  rw [h1, Matrix.det_mul_column, Matrix.det_mul_row, hu, hv, one_mul, mul_comm]

/-- The first coordinate of `ρ` and the sign of a cycle of length `N`. -/
theorem exp_weylVector_zero (hN : 0 < N) :
    Complex.exp (-(2 * π * Complex.I * (weylVector N ⟨0, hN⟩ : ℂ))) = (-1) ^ (N - 1) := by
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
  congr 1
  unfold weylVector
  push_cast [Nat.cast_pred hN]
  ring

/-- The simple current multiplies the determinant by `exp (2πi (b_0 - ρ_0))`, if the coordinates of
`b` differ by integers. -/
theorem hopfDet_rotateUp (hN : 0 < N) (a : Fin N → ℝ) {b : Fin N → ℝ}
    (hb : ∀ i, ∃ n : ℤ, b i = b ⟨0, hN⟩ + n) :
    hopfDet k (rotateUp (k + N) a) b =
      Complex.exp (2 * π * Complex.I * ((b ⟨0, hN⟩ : ℂ) - weylVector N ⟨0, hN⟩)) *
        hopfDet k a b := by
  have h0 := exp_weylVector_zero hN
  rw [mul_sub, sub_eq_add_neg, Complex.exp_add, h0]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hl : ((k + (M + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let u : Fin (M + 1) → ℂ := fun i =>
    if i = Fin.last M then Complex.exp (2 * π * Complex.I * (b ⟨0, hN⟩ : ℂ)) else 1
  have h1 : (Matrix.of fun i j : Fin (M + 1) => Complex.exp (2 * π * Complex.I *
      ((rotateUp (k + (M + 1)) a i : ℂ) * (b j : ℂ)) / ((k + (M + 1) : ℕ) : ℂ))) =
      Matrix.of fun i j => u i * ((Matrix.of fun i j : Fin (M + 1) => Complex.exp (2 * π * Complex.I *
        ((a i : ℂ) * (b j : ℂ)) / ((k + (M + 1) : ℕ) : ℂ))).submatrix (finRotate (M + 1)) id) i j := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id, u]
    by_cases hi : i = Fin.last M
    · subst hi
      obtain ⟨n, hn⟩ := hb j
      rw [if_pos rfl, finRotate_last, rotateUp, dif_neg (by simp), ← Complex.exp_add,
        Complex.exp_eq_exp_iff_exists_int]
      refine ⟨n, ?_⟩
      change _ = 2 * π * Complex.I * _ + 2 * π * Complex.I * ((a ⟨0, hN⟩ : ℂ) * _) / _ + _
      rw [hn]
      push_cast at hl ⊢
      field_simp
      ring
    · have h : (i : ℕ) + 1 < M + 1 := by
        have := Fin.val_lt_last hi
        omega
      have h2 : finRotate (M + 1) i = ⟨i + 1, h⟩ :=
        Fin.ext (coe_finRotate_of_ne_last hi)
      rw [if_neg hi, one_mul, h2, rotateUp, dif_pos h]
  have hu : ∏ i, u i = Complex.exp (2 * π * Complex.I * (b ⟨0, hN⟩ : ℂ)) := by
    rw [Finset.prod_ite_eq' univ (Fin.last M), if_pos (mem_univ _)]
  unfold hopfDet
  rw [h1, Matrix.det_mul_column, Matrix.det_permute, hu, sign_finRotate]
  push_cast
  ring

/-- The twist of the product with the simple current. -/
theorem unitaryTwist_rotateUp (hN : 0 < N) (a : Fin N → ℝ) :
    unitaryTwist N k (rotateUp (k + N) a) = (-1) ^ (k + 1) *
      Complex.exp (2 * π * Complex.I * ((a ⟨0, hN⟩ : ℂ) - weylVector N ⟨0, hN⟩)) *
        unitaryTwist N k a := by
  have h0 := exp_weylVector_zero hN
  rw [mul_sub, sub_eq_add_neg, Complex.exp_add, h0]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hl : ((k + (M + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : ∑ i, (rotateUp (k + (M + 1)) a i : ℂ) ^ 2 =
      ∑ i, (a i : ℂ) ^ 2 + 2 * a ⟨0, hN⟩ * ((k + (M + 1) : ℕ) : ℂ) + ((k + (M + 1) : ℕ) : ℂ) ^ 2 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => (a i : ℂ) ^ 2), rotateUp,
      dif_neg (by simp)]
    have h2 (i : Fin M) : rotateUp (k + (M + 1)) a i.castSucc = a i.succ := by
      rw [rotateUp, dif_pos (by simp)]
      rfl
    simp only [h2]
    change _ + ((a ⟨0, hN⟩ + _ : ℝ) : ℂ) ^ 2 = (a ⟨0, hN⟩ : ℂ) ^ 2 + _ + _ + _
    push_cast
    ring
  have h2 : (-1 : ℂ) ^ (k + 1) * (-1) ^ (M + 1 - 1) =
      Complex.exp (π * Complex.I * ((k + (M + 1) : ℕ) : ℂ)) := by
    rw [← pow_add, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [mul_left_comm, h2, unitaryTwist, unitaryTwist, h1, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast at hl ⊢
  field_simp
  ring

/-- The S-matrix of `U(N)` at level `k`, normalised at the vacuum, is the complex conjugate of a
quotient of determinants. -/
theorem unitarySMatrix_div (hN : 0 < N) (k : ℕ) (a b c d : Fin N → ℝ) :
    unitarySMatrix N k a b / unitarySMatrix N k c d =
      conj (hopfDet k a b / hopfDet k c d) := by
  have h (a b : Fin N → ℝ) : (Matrix.of fun i j : Fin N =>
      Complex.exp (-(2 * π * Complex.I * ((a i : ℂ) * (b j : ℂ))) / ((k + N : ℕ) : ℂ))).det =
        conj (hopfDet k a b) := by
    unfold hopfDet
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← Complex.exp_conj,
      map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat, map_natCast]
    congr 1
    ring
  have h0 : Complex.I ^ (N * (N - 1) / 2) / ((Real.sqrt ((k + N : ℕ) : ℝ) : ℂ)) ^ N ≠ 0 := by
    refine div_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ ?_)
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (by omega)))
  unfold unitarySMatrix
  rw [h, h, mul_div_mul_left _ _ h0, map_div₀]

end ChernSimons
