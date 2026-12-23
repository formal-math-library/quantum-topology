/-
The plethysm with a power sum in finitely many variables.
-/
import Canon.Lemmas.LMOV.Assembly.PlethysmCongruence

/-!
# The plethysm with a power sum

Morton and Manchón define the plethysm `q[p]` of symmetric polynomials by substituting the
monomials `M₁, …, M_r` of `p` for the variables of `q`.  For `p = x₁ ^ m + ⋯ + x_n ^ m` this is
`q(x₁ ^ m, …, x_n ^ m)`.  An endomorphism of the ring of symmetric functions is this operation, in
every number of variables, exactly if it sends the power sum `p_k` to `p_(m k)` for all `k ≥ 1`.

## Main result

* `Checks.PowerSumPlethysm.isPowerSumPlethysm_iff`.
-/

open MvPolynomial SymmetricFunction
open TopologicalVertex (toVariables)

namespace Checks.PowerSumPlethysm

/-- The power sums in `n` variables. -/
theorem toVariables_powerSum (n k : ℕ) :
    toVariables ℤ n (powerSum ℤ (k + 1)) = ∑ i, (X i : MvPolynomial (Fin n) ℤ) ^ (k + 1) := by
  have hc : ∀ j : ℕ, toVariables ℤ n (complete ℤ j) = JacobiTrudi.completeHom X j := fun j => by
    cases j with
    | zero => rw [complete_zero, map_one, JacobiTrudi.completeHom_zero]
    | succ j => rw [complete_succ, toVariables, eval₂Hom_X']
  refine JacobiTrudi.eq_sum_pow_of_newton (p := fun k => toVariables ℤ n (powerSum ℤ k)) X
    (fun j => ?_) k
  simpa only [map_mul, map_natCast, map_sum, hc] using
    congrArg (toVariables ℤ n) (succ_mul_complete ℤ j)

/-- **The plethysm with the power sum `p_m`** is the substitution of the `m`-th powers of the
variables. -/
theorem isPowerSumPlethysm_iff {m : ℕ} (hm : 0 < m) {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ} :
    IsPowerSumPlethysm m ψ ↔
      ∀ n q, toVariables ℤ n (ψ q) = expand m (toVariables ℤ n q) := by
  refine ⟨fun h n q => LMOV.Assembly.toVariables_plethysm hm h n q, fun h k hk => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hm k.succ_pos).ne'
  refine sub_eq_zero.1 (LMOV.Assembly.eq_zero_of_forall_toVariables fun n => ?_)
  rw [map_sub, h, hl, toVariables_powerSum, toVariables_powerSum, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [map_pow, expand_X, ← pow_mul, hl]

end Checks.PowerSumPlethysm
