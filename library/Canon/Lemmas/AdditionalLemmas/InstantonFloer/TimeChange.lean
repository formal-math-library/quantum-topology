/-
Changes of the time that leave out a short initial interval.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changes of the time that leave out a short initial interval

## Main result

* `AdditionalLemmas.exists_timeChange`: a smooth function with positive derivative that begins at a small
  positive value and is the identity from the time `δ` on.
-/

open Set Topology
open scoped ContDiff

namespace AdditionalLemmas

/-- For each `δ > 0` there is a smooth function with positive derivative whose value at `0` lies
between `0` and `δ`, and which is the identity from `δ` on. -/
theorem exists_timeChange {δ : ℝ} (hδ : 0 < δ) : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    (∀ t, 0 < deriv f t) ∧ 0 < f 0 ∧ f 0 < δ ∧ ∀ t, δ ≤ t → f t = t := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hs.continuous_deriv (by simp)).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have hd : ∀ t, deriv Real.smoothTransition t ≤ C := fun t => by
    rcases lt_or_ge t 0 with h | h
    · have h1 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
        (eventually_lt_nhds h).mono fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
      rw [h1.deriv_eq, deriv_const]
      exact hC0
    rcases lt_or_ge 1 t with h' | h'
    · have h1 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
        (eventually_gt_nhds h').mono fun s hs => Real.smoothTransition.one_of_one_le hs.le
      rw [h1.deriv_eq, deriv_const]
      exact hC0
    · exact (le_abs_self _).trans (hC t ⟨h, h'⟩)
  let a := δ / (C + 1)
  let b := a / 2
  have hb : 0 < b := by positivity
  let f : ℝ → ℝ := fun t => t + b * (1 - Real.smoothTransition (t / δ))
  have hf : ∀ t, HasDerivAt f (1 + b * -(deriv Real.smoothTransition (t / δ) * (1 / δ))) t :=
    fun t => by
      have h1 : HasDerivAt (fun t : ℝ => t / δ) (1 / δ) t := (hasDerivAt_id t).div_const δ
      have h2 := ((hs.differentiable (by simp)) (t / δ)).hasDerivAt.comp t h1
      exact (hasDerivAt_id t).add ((h2.const_sub 1).const_mul b)
  refine ⟨f, ?_, fun t => ?_, ?_, ?_, fun t ht => ?_⟩
  · exact contDiff_id.add (contDiff_const.mul (contDiff_const.sub
      (hs.comp (contDiff_id.div_const δ))))
  · rw [(hf t).deriv]
    have h1 := hd (t / δ)
    have h2 : b * (C * (1 / δ)) < 1 := by
      have : b * (C * (1 / δ)) = C / (2 * (C + 1)) := by
        simp only [b, a]
        field_simp
      rw [this, div_lt_one (by positivity)]
      linarith
    have h3 : b * (deriv Real.smoothTransition (t / δ) * (1 / δ)) ≤ b * (C * (1 / δ)) := by
      gcongr
    linarith
  · simpa [f] using hb
  · have h1 : b < δ := by
      have : a ≤ δ := div_le_self hδ.le (by linarith)
      simp only [b]
      linarith
    simpa [f] using h1
  · simp only [f]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 ht)]
    ring

end AdditionalLemmas
