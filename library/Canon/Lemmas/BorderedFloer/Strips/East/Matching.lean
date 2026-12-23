/-
The equation that matches the two sheets at a degeneration to east infinity.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Matching two sheets

On two merging sheets the difference of the logarithms of the surface projection is `α log p -
β log q` up to a term `κ (p, q)` that is Lipschitz near the origin.  For exponents of opposite
signs it has no solutions near the origin.

## Main results

* `BorderedFloer.Strips.East.exists_forall_matching_ne`: no end.
-/

open Set Filter
open scoped Topology NNReal

namespace BorderedFloer.Strips.East

/-- **No end** for exponents of the same sign in a bounded combination. -/
theorem exists_forall_matching_ne {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β) (M : ℝ) :
    ∃ δ > (0 : ℝ), ∀ p ∈ Ioo 0 δ, ∀ q ∈ Ioo 0 δ, ∀ κ : ℝ, |κ| ≤ M →
      α * Real.log p + β * Real.log q ≠ κ := by
  refine ⟨Real.exp ((-M - 1) / (α + β)), Real.exp_pos _, fun p hp q hq κ hκ he => ?_⟩
  have h1 := Real.log_lt_log hp.1 hp.2
  have h2 := Real.log_lt_log hq.1 hq.2
  rw [Real.log_exp] at h1 h2
  have h : α * Real.log p + β * Real.log q ≤ (α + β) * ((-M - 1) / (α + β)) := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1.le hα) (mul_le_mul_of_nonneg_left h2.le hβ)
  rw [mul_div_cancel₀ _ hαβ.ne'] at h
  linarith [(abs_le.1 hκ).1]

end BorderedFloer.Strips.East
