/-
The profiles of legs turned in nested shells.
-/
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turns in nested shells

The turn of number `k` lives in the shell `|v| < 2⁻¹ ^ (k + 1)` of the radial coordinate: it is
whole on a plateau that holds the next shell and rises strictly monotonically on both sides of it.
So at every place at most one turn is between nothing and the whole.

## Main definitions

* `Canon.nestedShellTurn`: the turn of a number at a radial place.
* `Canon.nestedShellWeight`: the weight that is one on all shells.

## Main results

* `Canon.nestedShellTurn_cases`: of two turns one is at rest.
* `Canon.deriv_nestedShellTurn_ne_zero`: a turn at work moves.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

/-- The turn of number `k`. -/
def nestedShellTurn (k : ℕ) (v : ℝ) : ℝ :=
  smoothTransition (2 * (1 - (2 ^ (k + 1) * v) ^ 2))

/-- The weight that is one on all shells and none near the ends of the radial interval. -/
def nestedShellWeight (v : ℝ) : ℝ :=
  smoothTransition (3 * (1 - v ^ 2) - 1)

variable {k l : ℕ} {v : ℝ}

theorem contDiff_nestedShellTurn (k : ℕ) : ContDiff ℝ ∞ (nestedShellTurn k) :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_nestedShellWeight : ContDiff ℝ ∞ nestedShellWeight :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem nestedShellWeight_mem (v : ℝ) : nestedShellWeight v ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem nestedShellWeight_eq_one (h : |v| ≤ 1 / 2) : nestedShellWeight v = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  linarith

theorem nestedShellWeight_eq_zero (h : 2 / 3 ≤ v ^ 2) : nestedShellWeight v = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem nestedShellTurn_mem (k : ℕ) (v : ℝ) : nestedShellTurn k v ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem nestedShellTurn_zero (k : ℕ) : nestedShellTurn k 0 = 1 :=
  smoothTransition.one_of_one_le (by norm_num)

/-- A turn lives in its shell, which lies inside the half. -/
theorem nestedShellTurn_support (h : nestedShellTurn k v ≠ 0) :
    (2 ^ (k + 1) * v) ^ 2 < 1 ∧ |v| < 1 / 2 := by
  have hq : (2 ^ (k + 1) * v) ^ 2 < 1 := by
    by_contra hq
    exact h (smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.2 (not_lt.1 hq))))
  refine ⟨hq, ?_⟩
  have h₁ : |2 ^ (k + 1) * v| < 1 := (sq_lt_one_iff_abs_lt_one _).1 hq
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))] at h₁
  have h₂ : (2 : ℝ) ≤ 2 ^ (k + 1) := le_self_pow₀ one_le_two (Nat.succ_ne_zero k)
  nlinarith [abs_nonneg v]

theorem nestedShellTurn_eq_zero (h : 1 / 4 ≤ v ^ 2) : nestedShellTurn k v = 0 := by
  by_contra hne
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (nestedShellTurn_support hne).2
  nlinarith [sq_nonneg v]

/-- Where a later turn is not nothing an earlier one is whole. -/
theorem nestedShellTurn_eq_one_of_later (hkl : k < l) (h : nestedShellTurn l v ≠ 0) :
    nestedShellTurn k v = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have hq := (nestedShellTurn_support h).1
  have hpow : (2 : ℝ) * 2 ^ (k + 1) ≤ 2 ^ (l + 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hp : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have hsq : 4 * (2 ^ (k + 1) * v) ^ 2 ≤ (2 ^ (l + 1) * v) ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_assoc]
    gcongr
    nlinarith
  linarith

/-- Of two turns at one place one is at rest. -/
theorem nestedShellTurn_cases (hkl : k ≠ l) (h : nestedShellTurn k v ∈ Ioo (0 : ℝ) 1) :
    nestedShellTurn l v = 0 ∨ nestedShellTurn l v = 1 := by
  by_contra! hl
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · exact h.2.ne (nestedShellTurn_eq_one_of_later hlt hl.1)
  · exact hl.2 (nestedShellTurn_eq_one_of_later hlt h.1.ne')

/-- A turn at rest has no derivative. -/
theorem deriv_nestedShellTurn_eq_zero (h : nestedShellTurn k v = 0 ∨ nestedShellTurn k v = 1) :
    deriv (nestedShellTurn k) v = 0 := by
  rcases h with h | h
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun w => ?_)
    rw [h]
    exact (nestedShellTurn_mem k w).1
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun w => ?_)
    rw [h]
    exact (nestedShellTurn_mem k w).2

/-- **A turn at work moves.** -/
theorem deriv_nestedShellTurn_ne_zero (h : nestedShellTurn k v ∈ Ioo (0 : ℝ) 1) :
    deriv (nestedShellTurn k) v ≠ 0 := by
  set x := 2 * (1 - (2 ^ (k + 1) * v) ^ 2) with hx
  have hx0 : 0 < x := by
    by_contra hle
    exact h.1.ne' (smoothTransition.zero_of_nonpos (not_lt.1 hle))
  have hx1 : x < 1 := by
    by_contra hle
    exact h.2.ne (smoothTransition.one_of_one_le (not_lt.1 hle))
  have hv : v ≠ 0 := by
    rintro rfl
    exact h.2.ne (nestedShellTurn_zero k)
  have h₁ : HasDerivAt (fun w : ℝ => 2 * (1 - (2 ^ (k + 1) * w) ^ 2))
      (-4 * (2 ^ (k + 1)) ^ 2 * v) v := by
    refine (((((hasDerivAt_id v).const_mul ((2 : ℝ) ^ (k + 1))).pow 2).const_sub 1).const_mul
      2).congr_deriv ?_
    simp
    ring
  have hS : HasDerivAt smoothTransition (deriv smoothTransition x) x :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  rw [show deriv (nestedShellTurn k) v = _ from (hS.comp v h₁).deriv]
  exact mul_ne_zero (deriv_smoothTransition_pos hx0 hx1).ne'
    (mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) hv)

end Canon

end
