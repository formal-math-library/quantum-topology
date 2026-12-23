/-
Smooth maps of the plane which commute with the translation by `1` in the first variable and are
prescribed on a period.
-/
import Canon.Lemmas.Analysis.PeriodicReparam

/-!
# Making a change of the first variable periodic

A closed band is parametrised by a strip, the first variable being read modulo `1`.  A change of
the first variable which depends on the second one, `(s, t) ↦ (S (s, t), t)`, is a change of
parameter of the band when `S (s + 1, t) = S (s, t) + 1` and the derivative of `S` in the first
variable is positive.  This file makes such an `S` from a function which is the first projection
outside a strip narrower than a period: the analogue with a parameter of
`SmoothReparam.exists_periodic_of_eq_id`.

## Main result

* `SmoothReparam.exists_periodic_shear_of_eq_id`: the periodic change of the first variable.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace SmoothReparam

/-- **Making a change of the first variable periodic.**  Let `σ` be a smooth function of two
variables with positive derivative in the first variable, equal to the first variable `s` for
`s ≤ c'` and for `d' ≤ s`, where `c < c'` and `d' < c + 1`.  Then some smooth `S` with positive
derivative in the first variable satisfies `S (s + 1, t) = S (s, t) + 1` and agrees with `σ` for
`s` in the period `[c, c + 1]`. -/
theorem exists_periodic_shear_of_eq_id {σ : ℝ × ℝ → ℝ} {c c' d' : ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hpos : ∀ s t, 0 < fderiv ℝ σ (s, t) (1, 0)) (hc : c < c') (hd : d' < c + 1)
    (hl : ∀ s t, s ≤ c' → σ (s, t) = s) (hr : ∀ s t, d' ≤ s → σ (s, t) = s) :
    ∃ S : ℝ × ℝ → ℝ, ContDiff ℝ ∞ S ∧ (∀ s t, 0 < fderiv ℝ S (s, t) (1, 0)) ∧
      (∀ s t, S (s + 1, t) = S (s, t) + 1) ∧ ∀ s ∈ Icc c (c + 1), ∀ t, S (s, t) = σ (s, t) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ × ℝ → ℝ,
      S = fun p => σ (p.1 - ⌊p.1 - c⌋, p.2) + ⌊p.1 - c⌋ := ⟨_, rfl⟩
  -- near every point `S` is a translate of `σ`
  have hloc : ∀ p₀ : ℝ × ℝ,
      S =ᶠ[𝓝 p₀] fun p => σ (p - ((⌊p₀.1 - c⌋ : ℝ), (0 : ℝ))) + ⌊p₀.1 - c⌋ := by
    intro p₀
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (c' - c) (c + 1 - d') := ⟨_, rfl⟩
    have hδpos : 0 < δ := hδ ▸ lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ c' - c := hδ ▸ min_le_left _ _
    have hδ2 : δ ≤ c + 1 - d' := hδ ▸ min_le_right _ _
    have h0 : (⌊p₀.1 - c⌋ : ℝ) ≤ p₀.1 - c := Int.floor_le _
    have h0' : p₀.1 - c < ⌊p₀.1 - c⌋ + 1 := Int.lt_floor_add_one _
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds p₀.1 hδpos)] with p hp
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt] at hp
    have h1 : (⌊p.1 - c⌋ : ℝ) ≤ p.1 - c := Int.floor_le _
    have h1' : p.1 - c < ⌊p.1 - c⌋ + 1 := Int.lt_floor_add_one _
    rw [hS]
    beta_reduce
    rw [Prod.mk_sub_mk, sub_zero] -- unfolds `p - (n, 0)` once `p` is a pair
    rcases lt_trichotomy ⌊p.1 - c⌋ ⌊p₀.1 - c⌋ with hj | hj | hj
    · have hj' : (⌊p.1 - c⌋ : ℝ) + 1 ≤ ⌊p₀.1 - c⌋ := by exact_mod_cast Int.add_one_le_iff.2 hj
      rw [hr (p.1 - ⌊p.1 - c⌋) p.2 (by linarith), hl (p.1 - ⌊p₀.1 - c⌋) p.2 (by linarith)]
      ring
    · rw [hj]
    · have hj' : (⌊p₀.1 - c⌋ : ℝ) + 1 ≤ ⌊p.1 - c⌋ := by exact_mod_cast Int.add_one_le_iff.2 hj
      rw [hl (p.1 - ⌊p.1 - c⌋) p.2 (by linarith), hr (p.1 - ⌊p₀.1 - c⌋) p.2 (by linarith)]
      ring
  refine ⟨S, ?_, fun s t => ?_, fun s t => ?_, fun s hs t => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p₀
    have h : ContDiff ℝ ∞
        fun p : ℝ × ℝ => σ (p - ((⌊p₀.1 - c⌋ : ℝ), (0 : ℝ))) + ⌊p₀.1 - c⌋ :=
      (hσ.comp (contDiff_id.sub contDiff_const)).add contDiff_const
    exact h.contDiffAt.congr_of_eventuallyEq (hloc p₀)
  · rw [(hloc (s, t)).fderiv_eq, fderiv_add_const, fderiv_comp_sub, Prod.mk_sub_mk, sub_zero]
    exact hpos _ _
  · rw [hS]
    beta_reduce
    rw [show s + 1 - c = s - c + 1 by ring, Int.floor_add_one]
    push_cast
    rw [show s + 1 - (⌊s - c⌋ + 1 : ℝ) = s - ⌊s - c⌋ by ring]
    ring
  · rw [hS]
    beta_reduce
    rcases hs.2.eq_or_lt with h | h
    · have hf : ⌊s - c⌋ = 1 := by
        rw [h, add_sub_cancel_left]
        exact Int.floor_one
      rw [hf, h, hr (c + 1) t (by linarith), Int.cast_one, add_sub_cancel_right, hl c t hc.le]
    · have hf : ⌊s - c⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hs.1], by linarith⟩
      rw [hf, Int.cast_zero, sub_zero, add_zero]

end SmoothReparam
