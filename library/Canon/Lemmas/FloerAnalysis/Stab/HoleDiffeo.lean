/-
A diffeomorphism of the plane that resizes and moves the two holes of the standard pair of pants.
-/
import Canon.Lemmas.PlanarDomain.Diffeo.Scale
import Mathlib.Analysis.Complex.Basic

/-!
# Moving the holes of the standard pair of pants

The standard pair of pants is the closed disc of radius `3` about `0` without the open discs of
radius `1 / 4` about `0` and `1`.  For two disjoint round discs inside the disc of radius `3`, one
about `0`, the other centred on the real axis beyond the first, a diffeomorphism of the plane
that fixes everything near and outside the circle of radius `3` carries the holes onto them.  It
is a composite of dilations and one translation with small supports.

## Main result

* `FloerAnalysis.exists_holeDiffeo`: the diffeomorphism.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace FloerAnalysis

open PlaneDiffeo

/-- A diffeomorphism of the plane that is the identity on `3 ≤ ‖w‖`, stretches the disc of radius
`1 / 4` about `0` onto the disc of radius `R₀` about `0` and maps the disc of radius `1 / 4`
about `1` by a dilation onto the disc of radius `r` about the real point `c`. -/
theorem exists_holeDiffeo {R₀ c r : ℝ} (hR₀ : 1 / 4 ≤ R₀) (hr : 0 < r) (hc0 : R₀ < c - r)
    (hc1 : 1 ≤ c) (hc3 : c + r < 3) :
    ∃ H : ℂ ≃ₜ ℂ, IsOrientedDiffeo H ∧ (∀ w, 3 ≤ ‖w‖ → H w = w) ∧
      (∀ w, ‖w‖ ≤ 1 / 4 → H w = (4 * R₀) • w) ∧
      ∀ w, ‖w - 1‖ ≤ 1 / 4 → H w = c + (4 * r) • (w - 1) := by
  set s : ℝ := min (1 / 32) (r / 2) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs32 : s ≤ 1 / 32 := min_le_left _ _
  have hsr : s ≤ r / 2 := min_le_right _ _
  set ε : ℝ := min (3 - c - r) (c - r - R₀) / 2 with hε
  have hε0 : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) two_pos
  have hε1 : 2 * ε ≤ 3 - c - r := by linarith [min_le_left (3 - c - r) (c - r - R₀)]
  have hε2 : 2 * ε ≤ c - r - R₀ := by linarith [min_le_right (3 - c - r) (c - r - R₀)]
  obtain ⟨F₁, hF₁, hF₁b, hF₁o⟩ := exists_isOrientedDiffeo_dilation (1 : ℂ) (c := 4 * s)
    (ρ := 1 / 4) (R := 1 / 3) (by positivity) (by norm_num) (by norm_num) (by linarith)
  obtain ⟨F₂, hF₂, hF₂b, hF₂o⟩ :=
    exists_isOrientedDiffeo_translate (1 : ℂ) ((c : ℂ) - 1) (r := s) (R := 2 * s) hs0 (by linarith)
  obtain ⟨F₃, hF₃, hF₃b, hF₃o⟩ := exists_isOrientedDiffeo_dilation (c : ℂ) (c := r / s)
    (ρ := s) (R := r + ε) (by positivity) hs0 (by linarith) (by field_simp; linarith)
  obtain ⟨F₄, hF₄, hF₄b, hF₄o⟩ := exists_isOrientedDiffeo_dilation (0 : ℂ) (c := 4 * R₀)
    (ρ := 1 / 4) (R := R₀ + ε) (by linarith) (by norm_num) (by linarith) (by linarith)
  -- points at distance from the path of the second hole
  have hfar₂ : ∀ w : ℂ, (∀ t : ℝ, 1 ≤ t → t ≤ c → 2 * s ≤ ‖w - t‖) → F₂ w = w := fun w hw => by
    refine hF₂o w fun t ht => ?_
    have h := hw (1 + t * (c - 1)) (by nlinarith [ht.1]) (by nlinarith [ht.2])
    rw [dist_eq_norm]
    calc 2 * s ≤ _ := h
      _ = _ := congrArg _ (by rw [Complex.real_smul]; push_cast; ring)
  refine ⟨((F₁.trans F₂).trans F₃).trans F₄, ((hF₁.trans hF₂).trans hF₃).trans hF₄,
    fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have e₁ : F₁ w = w := hF₁o w <| by
      rw [dist_eq_norm]
      have := norm_sub_norm_le w 1
      rw [norm_one] at this
      linarith
    have e₂ : F₂ w = w := hfar₂ w fun t ht1 htc => by
      have := norm_sub_norm_le w t
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
      linarith
    have e₃ : F₃ w = w := hF₃o w <| by
      rw [dist_eq_norm]
      have := norm_sub_norm_le w c
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
      linarith
    simp only [Homeomorph.trans_apply, e₁, e₂, e₃]
    exact hF₄o w (by rw [dist_zero_right]; linarith)
  · have e₁ : F₁ w = w := hF₁o w <| by
      rw [dist_comm, dist_eq_norm]
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one] at this
      linarith
    have e₂ : F₂ w = w := hfar₂ w fun t ht1 _ => by
      rw [norm_sub_rev]
      have := norm_sub_norm_le (t : ℂ) w
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
      linarith
    have e₃ : F₃ w = w := hF₃o w <| by
      rw [dist_comm, dist_eq_norm]
      have := norm_sub_norm_le (c : ℂ) w
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
      linarith
    simp only [Homeomorph.trans_apply, e₁, e₂, e₃]
    rw [hF₄b w (by rwa [dist_zero_right]), zero_add, sub_zero]
  · have e₁ : F₁ w = 1 + (4 * s) • (w - 1) := hF₁b w (by rwa [dist_eq_norm])
    have hn₁ : ‖(4 * s) • (w - 1)‖ ≤ s := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg (w - 1)]
    have e₂ : F₂ (F₁ w) = (c : ℂ) + (4 * s) • (w - 1) := by
      rw [hF₂b (F₁ w) (by rw [dist_eq_norm, e₁, add_sub_cancel_left]; exact hn₁), e₁]
      ring
    have e₃ : F₃ (F₂ (F₁ w)) = (c : ℂ) + (4 * r) • (w - 1) := by
      rw [hF₃b (F₂ (F₁ w)) (by rw [dist_eq_norm, e₂, add_sub_cancel_left]; exact hn₁), e₂,
        add_sub_cancel_left, smul_smul]
      congr 2
      field_simp
    simp only [Homeomorph.trans_apply, e₃]
    refine hF₄o _ ?_
    rw [dist_zero_right]
    have hn₂ : ‖(4 * r) • (w - 1)‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg (w - 1)]
    have h : ‖(c : ℂ)‖ ≤ ‖(c : ℂ) + (4 * r) • (w - 1)‖ + ‖(4 * r) • (w - 1)‖ :=
      norm_le_add_norm_add _ _
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
    linarith

end FloerAnalysis
