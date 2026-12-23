import Canon.Cluster.Feed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for `Cluster.Feed`

With the denominators cleared the skew-symmetry of a feed reads `ε k l * d k = -(ε l k * d l)`:
the diagonal of `ε` vanishes, the entries `ε k l` and `ε l k` have opposite signs, and `ε` is
skew-symmetric when all the `d k` are equal. The matrix with rows `0, 1` and `-1, 0` with
`d = (1, 1)` is a feed, of type `A₂`, and so is the matrix with rows `0, 2` and `-1, 0` with
`d = (1, 2)`, of type `B₂`, for which no constant `d` will do. A non-zero symmetric matrix is the
matrix of no feed, and a feed has no zero among its integers `d k`.
-/

namespace Cluster.Feed

section General

variable {I : Type*} [Finite I]

/-- A feed is determined by its matrix and its family of integers. -/
theorem ext_of_eq {i j : Feed I} (hε : i.ε = j.ε) (hd : i.d = j.d) : i = j := by
  cases i
  cases j
  cases hε
  cases hd
  rfl

/-- The integers `d k` of a feed are not zero. -/
theorem d_ne_zero (i : Feed I) (k : I) : i.d k ≠ 0 :=
  (i.d_pos k).ne'

/-- The skew-symmetry of a feed with the denominators cleared: `ε k l * d k = -(ε l k * d l)`. -/
theorem mul_eq_neg_mul (i : Feed I) (k l : I) : i.ε k l * i.d k = -(i.ε l k * i.d l) := by
  have hk : (i.d k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (i.d_ne_zero k)
  have hl : (i.d l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (i.d_ne_zero l)
  have h := i.skew k l
  field_simp at h
  have h' : ((i.ε k l * i.d k : ℤ) : ℚ) = ((-(i.ε l k * i.d l) : ℤ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-- Integers `ε k l` and positive integers `d k` with `ε k l * d k = -(ε l k * d l)` make a
feed. -/
theorem exists_of_mul_eq_neg_mul (ε : Matrix I I ℤ) (d : I → ℕ) (hd : ∀ k, 0 < d k)
    (h : ∀ k l, ε k l * d k = -(ε l k * d l)) : ∃ i : Feed I, i.ε = ε ∧ i.d = d := by
  refine ⟨⟨ε, d, hd, fun k l => ?_⟩, rfl, rfl⟩
  have hk : (d k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hd k).ne'
  have hl : (d l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hd l).ne'
  have h' : ((ε k l * d k : ℤ) : ℚ) = ((-(ε l k * d l) : ℤ) : ℚ) := congrArg _ (h k l)
  push_cast at h'
  field_simp
  linarith

/-- The diagonal of the matrix of a feed vanishes. -/
theorem ε_self (i : Feed I) (k : I) : i.ε k k = 0 := by
  have h := i.mul_eq_neg_mul k k
  have hk : (0 : ℤ) < i.d k := Nat.cast_pos.mpr (i.d_pos k)
  have h2 : i.ε k k * i.d k = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_right hk.ne'

/-- The entries `ε k l` and `ε l k` of the matrix of a feed have opposite signs. -/
theorem ε_pos_iff (i : Feed I) (k l : I) : 0 < i.ε k l ↔ i.ε l k < 0 := by
  have h := i.mul_eq_neg_mul k l
  have hk : (0 : ℤ) < i.d k := Nat.cast_pos.mpr (i.d_pos k)
  have hl : (0 : ℤ) < i.d l := Nat.cast_pos.mpr (i.d_pos l)
  constructor
  · intro h1
    have h2 : 0 < i.ε k l * i.d k := mul_pos h1 hk
    by_contra h3
    have h4 : 0 ≤ i.ε l k * i.d l := mul_nonneg (not_lt.mp h3) hl.le
    linarith
  · intro h1
    have h2 : i.ε l k * i.d l < 0 := mul_neg_of_neg_of_pos h1 hl
    by_contra h3
    have h4 : i.ε k l * i.d k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h3) hk.le
    linarith

/-- When all the integers `d k` are equal the matrix of a feed is skew-symmetric. -/
theorem ε_eq_neg_of_d_eq (i : Feed I) (k l : I) (h : i.d k = i.d l) : i.ε k l = -i.ε l k := by
  have h1 := i.mul_eq_neg_mul k l
  have hl : (0 : ℤ) < i.d l := Nat.cast_pos.mpr (i.d_pos l)
  rw [h, ← neg_mul] at h1
  exact mul_right_cancel₀ hl.ne' h1

end General

/-- The feed of type `A₂`: the matrix with rows `0, 1` and `-1, 0`, with `d = (1, 1)`. -/
def a2 : Feed (Fin 2) where
  ε := !![0, 1; -1, 0]
  d := ![1, 1]
  d_pos k := by fin_cases k <;> simp
  skew k l := by fin_cases k <;> fin_cases l <;> simp

/-- The feed of type `B₂`: the matrix with rows `0, 2` and `-1, 0`, with `d = (1, 2)`. -/
def b2 : Feed (Fin 2) where
  ε := !![0, 2; -1, 0]
  d := ![1, 2]
  d_pos k := by fin_cases k <;> simp
  skew k l := by fin_cases k <;> fin_cases l <;> simp

/-- There is a feed with the matrix of rows `0, 2` and `-1, 0` and with `d = (1, 2)`. -/
theorem exists_b2 : ∃ i : Feed (Fin 2), i.ε = !![0, 2; -1, 0] ∧ i.d = ![1, 2] :=
  ⟨b2, rfl, rfl⟩

/-- The matrix with rows `0, 2` and `-1, 0` is not the matrix of a feed with `d = (2, 1)`: the
integers `d l` divide the columns, not the rows. -/
theorem not_exists_b2_swap : ¬ ∃ i : Feed (Fin 2), i.ε = !![0, 2; -1, 0] ∧ i.d = ![2, 1] := by
  rintro ⟨i, hε, hd⟩
  have h := i.mul_eq_neg_mul 0 1
  rw [hε, hd] at h
  norm_num at h

/-- The matrix with rows `0, 2` and `-1, 0` is not the matrix of a feed with all the `d k`
equal. -/
theorem not_exists_b2_const : ¬ ∃ i : Feed (Fin 2), i.ε = !![0, 2; -1, 0] ∧ i.d 0 = i.d 1 := by
  rintro ⟨i, hε, hd⟩
  have h := i.ε_eq_neg_of_d_eq 0 1 hd
  rw [hε] at h
  norm_num at h

/-- A non-zero symmetric matrix is not the matrix of a feed: here the matrix with rows `0, 1`
and `1, 0`. -/
theorem not_exists_symmetric : ¬ ∃ i : Feed (Fin 2), i.ε = !![0, 1; 1, 0] := by
  rintro ⟨i, hε⟩
  have h := (i.ε_pos_iff 0 1).mp (by rw [hε]; norm_num)
  rw [hε] at h
  norm_num at h

/-- No feed has a zero among its integers `d k`. -/
theorem not_exists_d_zero : ¬ ∃ i : Feed (Fin 1), i.d 0 = 0 := by
  rintro ⟨i, h⟩
  exact i.d_ne_zero 0 h

end Cluster.Feed
