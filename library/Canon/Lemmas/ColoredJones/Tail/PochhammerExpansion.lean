/-
Expansions of finite q-Pochhammer symbols and their inverses in powers of `q ^ (m + 1)`.
-/
import Canon.Lemmas.ColoredJones.Tail.KExpansion
import Canon.Algebra.BigOperators.QPochhammer
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Expansions of `(q; q)_m` and of its inverse

Both sequences satisfy a first order recursion, so by telescoping they have expansions of every
order in the powers of `q ^ (m + 1)`, and so do their translates and the partial sums of
`q ^ (c * m)` times such sequences.  The quotient of two symbols at neighbouring indices is a
polynomial in `q ^ (N + 1)`.
-/

open Finset HahnSeries

namespace ColoredJones.Tail

/-- The symbol `(q; q)_m` as a Laurent series. -/
noncomputable def qp (m : ℕ) : LaurentSeries ℤ :=
  HahnSeries.ofPowerSeries ℤ ℤ (qPochhammerSelf PowerSeries.X m)

/-- The inverse of `(q; q)_m` as a Laurent series. -/
noncomputable def qpInv (m : ℕ) : LaurentSeries ℤ :=
  HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.invOfUnit (qPochhammerSelf PowerSeries.X m) 1)

/-- A power series has no negative exponent. -/
theorem vanishBelow_ofPowerSeries (f : PowerSeries ℤ) :
    VanishBelow 0 (HahnSeries.ofPowerSeries ℤ ℤ f) :=
  fun _ hj => (PowerSeries.coeff_coe _ _).trans (if_pos hj)

/-- The symbol `(q; q)_m` has no negative powers. -/
theorem vanishBelow_qp (m : ℕ) : VanishBelow 0 (qp m) := vanishBelow_ofPowerSeries _

/-- The inverse of the symbol has no negative powers. -/
theorem vanishBelow_qpInv (m : ℕ) : VanishBelow 0 (qpInv m) := vanishBelow_ofPowerSeries _

/-- The recursion of the symbols. -/
theorem qp_succ (m : ℕ) : qp (m + 1) = qp m * (1 - qPow ((m : ℤ) + 1)) := by
  unfold qp qPochhammerSelf
  rw [Finset.prod_Icc_succ_top (by omega), map_mul, map_sub, map_one, map_pow,
    HahnSeries.ofPowerSeries_X, single_pow, one_pow]
  simp [qPow]

/-- The symbol times its inverse is one. -/
theorem qp_mul_qpInv (m : ℕ) : qp m * qpInv m = 1 := by
  rw [qp, qpInv, ← map_mul, PowerSeries.mul_invOfUnit _ _ ?_, map_one]
  simp only [qPochhammerSelf, map_prod, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
    Units.val_one]
  exact Finset.prod_eq_one fun i hi => by
    rw [zero_pow (by have := Finset.mem_Icc.1 hi; omega), sub_zero]

/-- The recursion of the inverse symbols. -/
theorem qpInv_succ_sub (m : ℕ) :
    qpInv (m + 1) - qpInv m = qPow ((m : ℤ) + 1) * qpInv (m + 1) := by
  have h := qp_mul_qpInv (m + 1)
  rw [qp_succ] at h
  linear_combination (-qpInv m) * (-h) + (-(1 - qPow ((m : ℤ) + 1)) * qpInv (m + 1)) *
    qp_mul_qpInv m

/-- `(q; q)_m` has an expansion of every order. -/
theorem hasExpansion_qp (k : ℕ) : HasExpansion k 0 0 qp := by
  induction k with
  | zero =>
    obtain ⟨L, hL, hlim⟩ := exists_limit (H := qp) (φ := fun m => (m : ℤ) + 1) (C := 0)
      (fun a b h => by simp only; omega) (fun d => ⟨d.toNat, by omega⟩)
      (fun m => by
        rw [qp_succ, show qp m * (1 - qPow ((m : ℤ) + 1)) - qp m =
          qPow ((m : ℤ) + 1) * -qp m by ring]
        simpa using (vanishBelow_qp m).neg.qPow_mul ((m : ℤ) + 1))
      vanishBelow_qp
    exact ((hasExpansion_const (k := 0) (t := 0) (C := 0) (by simpa using hL)).add
      (hasExpansion_remainder fun m _ => by simpa using hlim m)).congr fun m _ => by ring
  | succ k ih =>
    refine hasExpansion_of_differences le_rfl
      (g := fun m => -(1 : LaurentSeries ℤ) * qp m) ?_
      (by simpa using vanishBelow_qp) fun m => ?_
    · simpa using (hasExpansion_const (k := k) (t := 0) (C := 0)
        (b := -1) (by simpa using (vanishBelow_one (d := 0) le_rfl).neg)).mul ih
    · rw [qp_succ]; push_cast; ring_nf

/-- The inverse of `(q; q)_m` has an expansion of every order. -/
theorem hasExpansion_qpInv (k : ℕ) : HasExpansion k 0 0 qpInv := by
  induction k with
  | zero =>
    obtain ⟨L, hL, hlim⟩ := exists_limit (H := qpInv) (φ := fun m => (m : ℤ) + 1) (C := 0)
      (fun a b h => by simp only; omega) (fun d => ⟨d.toNat, by omega⟩)
      (fun m => by
        rw [qpInv_succ_sub]
        simpa using (vanishBelow_qpInv (m + 1)).qPow_mul ((m : ℤ) + 1))
      vanishBelow_qpInv
    exact ((hasExpansion_const (k := 0) (t := 0) (C := 0) (by simpa using hL)).add
      (hasExpansion_remainder fun m _ => by simpa using hlim m)).congr fun m _ => by ring
  | succ k ih =>
    refine hasExpansion_of_differences le_rfl (ih.shift_add 1) (by simpa using vanishBelow_qpInv)
      fun m => ?_
    rw [qpInv_succ_sub]; simp

/-- The translate `n ↦ 1 / (q; q)_{n - a}` has an expansion of type `(a + 1, 0)`. -/
theorem hasExpansion_qpInv_sub (k a : ℕ) :
    HasExpansion k ((a : ℤ) + 1) 0 fun n => qpInv (n - a) := by
  simpa using (hasExpansion_qpInv k).shift_sub le_rfl a

/-- The translate `n ↦ (q; q)_{n - a}` has an expansion of type `(a + 1, 0)`. -/
theorem hasExpansion_qp_sub (k a : ℕ) :
    HasExpansion k ((a : ℤ) + 1) 0 fun n => qp (n - a) := by
  simpa using (hasExpansion_qp k).shift_sub le_rfl a

/-- Partial sums of `q ^ (c * m)` times a sequence with an expansion, for `c ≥ 1`. -/
theorem hasExpansion_partialSum {k c : ℕ} (hc : 1 ≤ c) {C : ℤ} {u : ℕ → LaurentSeries ℤ}
    (hu : HasExpansion k 0 C u) :
    HasExpansion k 0 (C + c) fun N => ∑ m ∈ range N, qPow (c * (m : ℤ)) * u m := by
  refine (hasExpansion_of_differences hc (g := fun m => qPow (-(c : ℤ)) * u m) ?_
    (fun N => vanishBelow_sum fun m _ =>
      ((vanishBelow_qPow le_rfl).mul (hu.vanishBelow (by omega))).mono (by
        have : (0 : ℤ) ≤ c * m := by positivity
        omega))
    fun m => ?_).mono (Nat.le_succ k) le_rfl le_rfl
  · simpa [add_comm] using (hasExpansion_const (k := k) (t := 0) (C := (c : ℤ))
      (b := qPow (-(c : ℤ))) (by simpa using vanishBelow_qPow le_rfl)).mul hu
  · rw [Finset.sum_range_succ, add_sub_cancel_left, ← mul_assoc, ← qPow_add]
    congr 2; ring

/-- The quotient `(q; q)_{N - a} / (q; q)_{N - a - d}` is a polynomial of degree at most `d` in
`q ^ (N + 1)` with coefficients that do not depend on `N`. -/
theorem exists_polynomial_qp_ratio (a d : ℕ) :
    ∃ P : Polynomial (LaurentSeries ℤ), P.natDegree ≤ d ∧ ∀ N : ℕ, a + d ≤ N →
      qp (N - a) * qpInv (N - (a + d)) = P.eval (qPow ((N : ℤ) + 1)) := by
  refine ⟨∏ l ∈ range d, (1 - Polynomial.C (qPow (-((a : ℤ) + l + 1))) * Polynomial.X), ?_, ?_⟩
  · refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans (by simp)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  · intro N hN
    induction d with
    | zero => simpa using qp_mul_qpInv (N - a)
    | succ d ih =>
      obtain ⟨b, rfl⟩ : ∃ b, N = a + d + 1 + b := ⟨N - (a + d + 1), by omega⟩
      rw [Finset.prod_range_succ, Polynomial.eval_mul, ← ih (by omega),
        show a + d + 1 + b - (a + d) = b + 1 by omega,
        show a + d + 1 + b - (a + (d + 1)) = b by omega]
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      rw [← qPow_add, show -((a : ℤ) + d + 1) + (((a + d + 1 + b : ℕ) : ℤ) + 1) = (b : ℤ) + 1 by
        push_cast; ring]
      linear_combination qp (a + d + 1 + b - a) * qpInv_succ_sub b * (-1)

end ColoredJones.Tail
