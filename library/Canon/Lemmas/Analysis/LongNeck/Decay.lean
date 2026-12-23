import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-!
# Decay along a neck by filling holes

Let `S k` be the energy of a solution on the part of a neck at distance at least `k` from both
ends.  If the translation invariant operator of the neck is bounded below, cutting off gives
`S (k + 1) ≤ C (S k - S (k + 1))`: the energy inside is controlled by that of the two shells.  So
the energy decays geometrically in the distance from the ends, at a rate which does not depend
on the length of the neck.
-/

namespace LongNeck

/-- **Hole filling**: if each inner energy is at most `C` times the energy of the shell around
it, the energies decay geometrically with ratio `C / (1 + C)`. -/
theorem le_pow_mul_of_shell {S : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (h : ∀ k < n, S (k + 1) ≤ C * (S k - S (k + 1))) {k : ℕ} (hk : k ≤ n) :
    S k ≤ (C / (1 + C)) ^ k * S 0 := by
  have h1 : (0 : ℝ) < 1 + C := by linarith
  induction k with
  | zero => simp
  | succ j ih =>
    calc S (j + 1) ≤ C / (1 + C) * S j := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h1]
          linarith [h j hk]
      _ ≤ C / (1 + C) * ((C / (1 + C)) ^ j * S 0) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (div_nonneg hC h1.le)
      _ = (C / (1 + C)) ^ (j + 1) * S 0 := by rw [pow_succ]; ring

/-- A bounded energy on an infinite end which is controlled by its shells decays geometrically,
in particular to zero. -/
theorem tendsto_zero_of_shell {S : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hS : ∀ k, 0 ≤ S k)
    (h : ∀ k, S (k + 1) ≤ C * (S k - S (k + 1))) :
    Filter.Tendsto S Filter.atTop (nhds 0) := by
  have h1 : C / (1 + C) < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine squeeze_zero hS (fun k => le_pow_mul_of_shell hC (fun j _ => h j) le_rfl) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hC (by linarith)) h1).mul_const
    (S 0)

end LongNeck
