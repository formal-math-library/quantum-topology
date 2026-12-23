import Canon.Lemmas.Braid.Homological.Config.LiftLogs
import Canon.Lemmas.Braid.Homological.Conf.CentredLog
import Canon.Lemmas.Braid.Homological.Rel.RigidTurn

/-!
# Changes of logarithms along curves

The change of the logarithm along a curve without zeros exponentiates to the ratio of its ends and
does not see the sign of the curve.

## Main results

* `Complex.exp_logChange`, `Complex.logChange_neg`.
-/

namespace Complex

/-- The change of the logarithm exponentiates to the ratio of the two ends of the curve. -/
theorem exp_logChange {γ : unitInterval → ℂ} (hγ : Continuous γ) (h0 : ∀ s, γ s ≠ 0) :
    exp (logChange γ) = γ 1 / γ 0 := by
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_continuous_log_of_ne_zero hγ h0
  rw [logChange_eq hℓ hexp, exp_sub, hexp, hexp]

/-- The change of the logarithm does not see the sign of the curve. -/
theorem logChange_neg {γ : unitInterval → ℂ} (hγ : Continuous γ) (h0 : ∀ s, γ s ≠ 0) :
    logChange (fun s => -γ s) = logChange γ := by
  simpa using logChange_const_mul (c := -1) (by norm_num) hγ h0

end Complex
