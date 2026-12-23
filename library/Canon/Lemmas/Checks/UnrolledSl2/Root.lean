/-
The root of unity `q` of the unrolled quantum group of `sl(2)`, its complex powers, and the
symbols `{x}`.
-/
import Canon.Lemmas.CGP.Scalars
import Canon.QuantumGroup.Unrolled
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The number `q`, its powers and the symbols `{x}`

The number `q` of the unrolled quantum group of `sl(2)` at level `r` is the principal `r`-th root
of `-1`: among the `r`-th roots of `-1` in the upper half plane it is the one nearest to `1`. Its
powers `q ^ x` with complex exponents are Mathlib's, which use the principal branch of the
logarithm. The symbols `{x}` satisfy the sum formula of quantum integers, in which `{1}` is not
divided out.

## Main results

* `Checks.UnrolledSl2.rootQ_eq_neg_one_cpow`: `q` is the principal `r`-th root of `-1`.
* `Checks.UnrolledSl2.qPow_eq_rootQ_cpow`: `q ^ x` is the principal complex power of `q`.
* `Checks.UnrolledSl2.qBrace_natCast_mul`: `{n x} = {x} ∑_{j < n} q ^ ((n - 1 - 2 j) x)`.
-/

open QuantumGroup.UnrolledSl2

namespace Checks.UnrolledSl2

/-- The parameter `q` at level `r` is the principal `r`-th root of `-1`. -/
theorem rootQ_eq_neg_one_cpow (r : ℕ) : (rootQ r : ℂ) = (-1 : ℂ) ^ ((r : ℂ)⁻¹) := by
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr one_ne_zero), Complex.log_neg_one]
  change CGP.qPow r 1 = _
  rw [CGP.qPow_one_eq_exp, div_eq_mul_inv]

/-- For `r ≥ 1` the power `q ^ x` is the complex power of `q` for the principal branch of the
logarithm. -/
theorem qPow_eq_rootQ_cpow {r : ℕ} (hr : r ≠ 0) (x : ℂ) :
    CGP.qPow r x = (rootQ r : ℂ) ^ x := by
  have hlog : Complex.log (CGP.qPow r 1) = Real.pi * Complex.I / r := by
    have him : (Real.pi * Complex.I / r : ℂ).im = Real.pi / r := by
      rw [Complex.div_natCast_im]
      simp
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    rw [CGP.qPow_one_eq_exp, Complex.log_exp]
    · rw [him]
      have : 0 < Real.pi / r := div_pos Real.pi_pos (by linarith)
      linarith [Real.pi_pos]
    · rw [him]
      exact div_le_self Real.pi_pos.le hr1
  rw [Complex.cpow_def_of_ne_zero (rootQ r).ne_zero]
  change _ = Complex.exp (Complex.log (CGP.qPow r 1) * x)
  rw [hlog, CGP.qPow_eq_exp]
  congr 1
  ring

/-- The sum formula `{n x} = {x} ∑_{j < n} q ^ ((n - 1 - 2 j) x)`. At `x = 1` it writes the
symbol `{n}` as `{1}` times the quantum integer `q ^ (n - 1) + q ^ (n - 3) + ⋯ + q ^ (1 - n)`. -/
theorem qBrace_natCast_mul (r n : ℕ) (x : ℂ) :
    CGP.qBrace r (n * x) =
      CGP.qBrace r x * ∑ j ∈ Finset.range n, CGP.qPow r ((n - 1 - 2 * j) * x) := by
  induction n with
  | zero => simp [CGP.qBrace]
  | succ n ih =>
    have hstep : ∀ j : ℕ, CGP.qPow r (((n + 1 : ℕ) - 1 - 2 * j) * x) =
        CGP.qPow r x * CGP.qPow r ((n - 1 - 2 * j) * x) := by
      intro j
      rw [CGP.qPow_mul_qPow]
      congr 1
      push_cast
      ring
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j _ => hstep j, ← Finset.mul_sum, mul_add,
      mul_left_comm, ← ih]
    unfold CGP.qBrace
    simp only [mul_sub, sub_mul, CGP.qPow_mul_qPow]
    push_cast
    ring_nf

end Checks.UnrolledSl2
