/-
The norm of the multiplication by a function on the strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripTerms

/-!
# Norms of terms

The norm of the multiplication by a continuous function is the supremum of its values.

## Main result

* `FloerAnalysis.norm_le_norm_fibreMul_restrict`: the values of a function.
-/

open MeasureTheory Set
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ}

/-- **The values of a function** are bounded by the norm of the multiplication by it. -/
theorem norm_le_norm_fibreMul_restrict (hαβ : α < β)
    (M : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) {s : ℝ}
    (hs : s ∈ Icc α β) : ‖M s‖ ≤ ‖fibreMul (volume.restrict (Icc α β)) 2 M‖ := by
  set C := ‖fibreMul (volume.restrict (Icc α β)) 2 M‖
  have h1 : Ioo α β ⊆ {s | ‖M s‖ ≤ C} := fun s hs =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      by_contra! h
      obtain ⟨c, hc, hc'⟩ := exists_between h
      have hc0 : 0 < c := (by positivity : 0 ≤ C * ‖v‖).trans_lt hc
      have h2 : IsOpen {s | c < ‖M s v‖} := isOpen_lt continuous_const (by fun_prop)
      obtain ⟨U, hU, hU', hsU, hUM⟩ : ∃ U : Set ℝ, IsOpen U ∧ U ⊆ Icc α β ∧ s ∈ U ∧
          ∀ s ∈ U, c < ‖M s v‖ :=
        ⟨_, isOpen_Ioo.inter h2, fun s hs => Ioo_subset_Icc_self hs.1, ⟨hs, hc'⟩, fun s hs => hs.2⟩
      set μ := volume.restrict (Icc α β)
      have h3 : μ U ≠ ⊤ := measure_ne_top μ U
      have h4 : 0 < μ.real U := ENNReal.toReal_pos (by
        rw [Measure.restrict_apply hU.measurableSet, inter_eq_self_of_subset_left hU']
        exact (hU.measure_pos _ ⟨s, hsU⟩).ne') h3
      have h5 : ‖indicatorConstLp 2 hU.measurableSet h3 c‖ ≤
          ‖fibreMul μ 2 M (indicatorConstLp 2 hU.measurableSet h3 v)‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [coeFn_fibreMul M (indicatorConstLp 2 hU.measurableSet h3 v),
          indicatorConstLp_coeFn (p := 2) (hs := hU.measurableSet) (hμs := h3) (c := v),
          indicatorConstLp_coeFn (p := 2) (hs := hU.measurableSet) (hμs := h3) (c := c)]
          with x h6 h7 h8
        rw [h6, h7, h8]
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx, indicator_of_mem hx, Real.norm_of_nonneg hc0.le]
          exact (hUM x hx).le
        · rw [indicator_of_notMem hx, norm_zero]
          exact norm_nonneg _
      have h6 := h5.trans (ContinuousLinearMap.le_opNorm _ _)
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
        norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Real.norm_of_nonneg hc0.le,
        ← mul_assoc, mul_le_mul_iff_left₀ (by positivity)] at h6
      exact h6.not_gt hc
  exact closure_minimal h1 (isClosed_le (by fun_prop) continuous_const)
    (closure_Ioo hαβ.ne ▸ hs)

end FloerAnalysis
