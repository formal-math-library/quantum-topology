/-
The derivatives of the smooth transition function.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The smooth transition function

The derivatives of `Real.smoothTransition` are bounded, because the function is constant off an
interval.

## Main results

* `Real.smoothTransition.exists_norm_iteratedFDeriv_le`: the bounds.
-/

open Filter Set
open scoped ContDiff Topology

namespace Real.smoothTransition

/-- The derivatives of `Real.smoothTransition` are bounded. -/
theorem exists_norm_iteratedFDeriv_le (j : ℕ) :
    ∃ c : ℝ, ∀ t, ‖iteratedFDeriv ℝ j Real.smoothTransition t‖ ≤ c := by
  rcases eq_or_ne j 0 with rfl | hj
  · refine ⟨1, fun t => ?_⟩
    rw [norm_iteratedFDeriv_zero, norm_eq_abs, abs_of_nonneg (nonneg t)]
    exact le_one t
  have h {t c : ℝ} (h1 : smoothTransition =ᶠ[𝓝 t] fun _ => c) :
      iteratedFDeriv ℝ j smoothTransition t = 0 := by
    rw [(h1.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_const_of_ne hj, Pi.zero_apply]
  have h0 : HasCompactSupport (iteratedFDeriv ℝ j smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := 1)) fun t ht => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    obtain ht | ht := ht
    · exact h (mem_of_superset (Iio_mem_nhds ht) fun s hs => zero_of_nonpos (le_of_lt hs))
    · exact h (mem_of_superset (Ioi_mem_nhds ht) fun s hs => one_of_one_le (le_of_lt hs))
  exact h0.exists_bound_of_continuous
    (smoothTransition.contDiff.continuous_iteratedFDeriv (m := j) (mod_cast le_top))

end Real.smoothTransition
