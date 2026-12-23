import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Logarithmic cut-offs

A smooth cut-off `w` which falls from `1` to `0` on a short interval `[ε, σ]` has a large
derivative there, but the product `s * w'(s)` can be kept as small as one likes: the function
`w s = 1 - θ (d * log (s / ε))`, for the smooth transition `θ` and a small `d`, falls from `1` to
`0` on `[ε, ε * exp (1 / d)]` and satisfies `s * w'(s) = -d * θ'(·)`, which lies in `[-2 d, 0]`.

## Main result

* `exists_logCutoff`: for `η > 0` and `σ > 0` there are `ε ∈ (0, σ)` and a smooth function `w`
  with values in `[0, 1]`, equal to `1` up to `ε` and to `0` from `σ` on, with
  `-η ≤ s * w'(s) ≤ 0` for `s ≥ 0`.
-/

open scoped ContDiff Topology

open Set

noncomputable section

/-- **Logarithmic cut-offs exist.**  For `η > 0` and `σ > 0` there are `ε` with `0 < ε < σ` and
a smooth function `w` with values in `[0, 1]`, equal to `1` on `s ≤ ε` and to `0` on `s ≥ σ`,
such that `s * w'(s)` lies in `[-η, 0]` for all `s ≥ 0`: the function
`w s = 1 - θ ((η / 2) * log (s / ε))` for the smooth transition `θ`. -/
theorem exists_logCutoff {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    ∃ (ε : ℝ) (w : ℝ → ℝ), 0 < ε ∧ ε < σ ∧ ContDiff ℝ ∞ w ∧ (∀ s, 0 ≤ w s ∧ w s ≤ 1) ∧
      (∀ s, s ≤ ε → w s = 1) ∧ (∀ s, σ ≤ s → w s = 0) ∧
      ∀ s, 0 ≤ s → -η ≤ s * deriv w s ∧ s * deriv w s ≤ 0 := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = η / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = σ * Real.exp (-(1 / d)) / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεσ : ε < σ := by
    have h1 : Real.exp (-(1 / d)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by rw [neg_lt_zero]; positivity)
    rw [hε]
    nlinarith
  -- the cut-off away from the origin
  set g : ℝ → ℝ := fun x => 1 - Real.smoothTransition (d * (Real.log x - Real.log ε)) with hg
  set w : ℝ → ℝ := fun x => if x ≤ ε / 2 then 1 else g x with hw
  have hone : ∀ x, x ≤ ε → w x = 1 := by
    intro x hx
    simp only [hw]
    split_ifs with h
    · rfl
    · have hx0 : 0 < x := by linarith [not_le.1 h]
      have hlog : Real.log x - Real.log ε ≤ 0 := sub_nonpos.2 (Real.log_le_log hx0 hx)
      have : d * (Real.log x - Real.log ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0.le hlog
      simp [hg, Real.smoothTransition.zero_of_nonpos this]
  have hnear1 : ∀ x, x < ε → w =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    intro x hx
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact hone y (le_of_lt hy)
  have hnearg : ∀ x, ε / 2 < x → w =ᶠ[𝓝 x] g := by
    intro x hx
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [hw]
    rw [if_neg (not_le.2 hy)]
  have hgderiv : ∀ x, 0 < x → HasDerivAt g
      (-(deriv Real.smoothTransition (d * (Real.log x - Real.log ε)) * (d * x⁻¹))) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => d * (Real.log y - Real.log ε)) (d * x⁻¹) x :=
      ((Real.hasDerivAt_log hx.ne').sub_const (Real.log ε)).const_mul d
    have h2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (d * (Real.log x - Real.log ε)))
        (d * (Real.log x - Real.log ε)) :=
      (hsm.differentiable (by simp) _).hasDerivAt
    exact (h2.comp x h1).const_sub 1
  have hmem : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x
    have h1 := Real.smoothTransition.le_one (d * (Real.log x - Real.log ε))
    have h0 := Real.smoothTransition.nonneg (d * (Real.log x - Real.log ε))
    simp only [hw]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · simp only [hg]
      exact ⟨by linarith, by linarith⟩
  refine ⟨ε, w, hε0, hεσ, ?_, hmem, hone, ?_, ?_⟩
  · -- smoothness
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge x ε with hx | hx
    · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (hnear1 x hx)
    · have hx0 : x ≠ 0 := by linarith
      have hgc : ContDiffAt ℝ ∞ g x :=
        contDiffAt_const.sub (hsm.contDiffAt.comp x
          (contDiffAt_const.mul ((Real.contDiffAt_log.2 hx0).sub contDiffAt_const)))
      exact hgc.congr_of_eventuallyEq (hnearg x (by linarith))
  · -- the cut-off vanishes from `σ` on
    intro x hx
    have hx1 : ¬ x ≤ ε / 2 := by linarith
    have hx0 : 0 < x := by linarith
    have h1 : 1 ≤ d * (Real.log x - Real.log ε) := by
      have hlog : Real.log σ ≤ Real.log x := Real.log_le_log hσ hx
      have hlogε : Real.log ε = Real.log σ - 1 / d - Real.log 2 := by
        rw [hε, Real.log_div (by positivity) two_ne_zero,
          Real.log_mul hσ.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have h2 : 1 / d ≤ Real.log x - Real.log ε := by linarith
      have := mul_le_mul_of_nonneg_left h2 hd0.le
      rwa [mul_one_div_cancel hd0.ne'] at this
    simp only [hw]
    rw [if_neg hx1]
    simp [hg, Real.smoothTransition.one_of_one_le h1]
  · -- the slow decay
    intro x _
    rcases lt_or_ge x ε with hx | hx
    · rw [(hnear1 x hx).deriv_eq, deriv_const, mul_zero]
      exact ⟨by linarith, le_rfl⟩
    · have hx0 : 0 < x := by linarith
      rw [(hnearg x (by linarith)).deriv_eq, (hgderiv x hx0).deriv]
      have h0 : 0 ≤ deriv Real.smoothTransition (d * (Real.log x - Real.log ε)) :=
        Real.smoothTransition.monotone.deriv_nonneg
      have h2 := Real.deriv_smoothTransition_le_two (d * (Real.log x - Real.log ε))
      have hcalc : x * -(deriv Real.smoothTransition (d * (Real.log x - Real.log ε)) *
          (d * x⁻¹)) = -(d * deriv Real.smoothTransition (d * (Real.log x - Real.log ε))) := by
        field_simp
      rw [hcalc]
      constructor
      · have : d * deriv Real.smoothTransition (d * (Real.log x - Real.log ε)) ≤ d * 2 :=
          mul_le_mul_of_nonneg_left h2 hd0.le
        rw [hd] at this ⊢
        linarith
      · exact neg_nonpos.2 (mul_nonneg hd0.le h0)
