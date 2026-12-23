/-
Lemmas only: a closed disc is shrunk onto a neighbourhood of one of its points, rel its circle.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shrinking inside the unit disc

An isotopy of the closed unit disc, fixed on the circle, carries a given smaller concentric disc
into any given neighbourhood of any given interior point: a radial map with two linear pieces,
followed by a push towards the point.

## Main definitions

* `FarFloer.LensSpace.radialShrink`, `FarFloer.LensSpace.discPush`: the two maps.

## Main results

* `FarFloer.LensSpace.exists_discShrink`: the isotopy.
-/

open Set Metric Filter Function
open scoped Topology

noncomputable section

namespace FarFloer.LensSpace

/-- The radial map which shrinks by `μ` until the image of the norm reaches the line of slope `k`
through one at one. -/
def radialShrink (μ k : ℝ) (z : ℂ) : ℂ :=
  max μ ((1 - k * (1 - ‖z‖)) / ‖z‖) • z

/-- The push of the disc that moves the centre to `c` and fixes the circle. -/
def discPush (c z : ℂ) : ℂ :=
  z + (1 - ‖z‖) • c

theorem norm_radialShrink {μ k : ℝ} (hμ : 0 ≤ μ) (hk : 1 ≤ k) (z : ℂ) :
    ‖radialShrink μ k z‖ = max (μ * ‖z‖) (1 - k * (1 - ‖z‖)) := by
  rw [radialShrink, norm_smul, Real.norm_of_nonneg (hμ.trans (le_max_left _ _))]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [max_eq_left (sub_nonpos.2 hk)]
  · rw [max_mul_of_nonneg _ _ (norm_nonneg z), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

theorem radialShrink_of_le {μ ρ : ℝ} (hμ : μ ∈ Icc 0 1) (hρ : ρ < 1) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    radialShrink μ ((1 - μ * ρ) / (1 - ρ)) z = μ • z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [radialShrink]
  · rw [radialShrink, max_eq_left]
    rw [div_le_iff₀ (norm_pos_iff.2 hz0), div_mul_eq_mul_div, sub_le_iff_le_add,
      ← sub_le_iff_le_add',
      le_div_iff₀ (sub_pos.2 hρ)]
    nlinarith [mul_nonneg (sub_nonneg.2 hμ.2) (sub_nonneg.2 hz), norm_nonneg z]

/-- **The shrink of the disc.** -/
theorem exists_discShrink {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {c : ℂ} (hc : ‖c‖ < 1) {U : Set ℂ}
    (hU : U ∈ 𝓝 c) :
    ∃ σ : ℂ × ℝ → ℂ, ContinuousOn σ (closedBall 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        BijOn (fun z => σ (z, t)) (closedBall 0 1) (closedBall 0 1)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, σ (z, 0) = z) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ∀ t ∈ Icc (0 : ℝ) 1, σ (z, t) = z) ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → σ (z, 1) ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  set η := min (1 / 2) (ε / 4) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set μ : ℝ → ℝ := fun t => 1 - t * (1 - η) with hμ
  set k : ℝ → ℝ := fun t => (1 - μ t * ρ) / (1 - ρ) with hk
  set σ : ℂ × ℝ → ℂ := fun p => discPush (p.2 • c) (radialShrink (μ p.2) (k p.2) p.1) with hσ
  have hμ' : ∀ t ∈ Icc (0 : ℝ) 1, μ t ∈ Icc 0 1 ∧ 0 < μ t ∧ 1 ≤ k t := fun t ht => by
    have h1 : η ≤ μ t := by simp only [hμ]; nlinarith [ht.1, ht.2]
    have h2 : μ t ≤ 1 := by simp only [hμ]; nlinarith [ht.1, ht.2]
    exact ⟨⟨hη0.le.trans h1, h2⟩, hη0.trans_le h1, by
      rw [hk, le_div_iff₀ (sub_pos.2 hρ)]; nlinarith⟩
  -- the norm of the radial map
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖radialShrink (μ t) (k t) z‖ = max (μ t * ‖z‖) (1 - k t * (1 - ‖z‖)) ∧
      ‖radialShrink (μ t) (k t) z‖ ≤ ‖z‖ := fun t ht z hz => by
    obtain ⟨hm, -, hk1⟩ := hμ' t ht
    have h := norm_radialShrink hm.1 hk1 z
    refine ⟨h, h.trans_le (max_le (mul_le_of_le_one_left (norm_nonneg z) hm.2) ?_)⟩
    nlinarith [mem_closedBall_zero_iff.1 hz]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (fun z => σ (z, t)) (closedBall 0 1) (closedBall 0 1) :=
    fun t ht z hz => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      have hr : ‖radialShrink (μ t) (k t) z‖ ≤ 1 :=
        ((hg t ht z (mem_closedBall_zero_iff.2 hz)).2).trans hz
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hr), Real.norm_of_nonneg ht.1]
      nlinarith [mul_le_one₀ ht.2 (norm_nonneg c) hc.le]
  refine ⟨σ, ?_, fun t ht => ⟨hmem t ht, ?_, ?_⟩, fun z hz => ?_, fun z hz t ht => ?_,
    fun z hz => ?_⟩
  · -- continuity
    have hrad : ContinuousOn (fun p : ℂ × ℝ => radialShrink (μ p.2) (k p.2) p.1)
        (closedBall 0 1 ×ˢ Icc 0 1) := by
      rintro ⟨z, t⟩ ⟨hz, ht⟩
      rcases eq_or_ne z 0 with rfl | hz0
      · have h0 : radialShrink (μ t) (k t) 0 = 0 := smul_zero _
        rw [ContinuousWithinAt, h0]
        refine squeeze_zero_norm' (a := fun p : ℂ × ℝ => ‖p.1‖) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact (hg p.2 hp.2 p.1 hp.1).2
        · exact Tendsto.mono_left (by
            simpa using (continuous_fst.norm.tendsto ((0 : ℂ), t))) nhdsWithin_le_nhds
      · refine ContinuousAt.continuousWithinAt ?_
        have hn : ContinuousAt (fun p : ℂ × ℝ => ‖p.1‖) (z, t) := continuous_fst.norm.continuousAt
        exact ((by fun_prop : Continuous fun p : ℂ × ℝ => μ p.2).continuousAt.max
          (((by fun_prop : Continuous fun p : ℂ × ℝ => 1 - k p.2 * (1 - ‖p.1‖)).continuousAt).div
            hn (norm_ne_zero_iff.2 hz0))).smul continuousAt_fst
    exact hrad.add ((continuousOn_const.sub hrad.norm).smul
      ((continuousOn_snd).smul continuousOn_const))
  · -- injectivity
    intro z hz z' hz' he
    obtain ⟨hm, hm0, hk1⟩ := hμ' t ht
    have hr : radialShrink (μ t) (k t) z = radialShrink (μ t) (k t) z' := by
      set w := radialShrink (μ t) (k t) z
      set w' := radialShrink (μ t) (k t) z'
      have hd : w - w' = (‖w‖ - ‖w'‖) • (t • c) := by
        simp only [hσ, discPush] at he
        linear_combination (norm := module) he
      refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
      have hle : ‖w - w'‖ ≤ ‖w - w'‖ * ‖c‖ := by
        conv_lhs => rw [hd]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg ht.1]
        exact mul_le_mul (abs_norm_sub_norm_le w w')
          (mul_le_of_le_one_left (norm_nonneg c) ht.2) (mul_nonneg ht.1 (norm_nonneg c))
          (norm_nonneg _)
      nlinarith [norm_nonneg (w - w')]
    have hn := congrArg norm hr
    rw [(hg t ht z hz).1, (hg t ht z' hz').1] at hn
    have hz'' : ‖z‖ = ‖z'‖ := by
      rcases lt_trichotomy ‖z‖ ‖z'‖ with h | h | h
      · exact absurd hn (ne_of_lt (max_lt_max (mul_lt_mul_of_pos_left h hm0) (by nlinarith)))
      · exact h
      · exact absurd hn.symm (ne_of_lt (max_lt_max (mul_lt_mul_of_pos_left h hm0) (by nlinarith)))
    rw [radialShrink, radialShrink, hz''] at hr
    exact smul_right_injective ℂ
      (ne_of_gt (lt_of_lt_of_le hm0 (le_max_left _ _))) hr
  · -- surjectivity
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    obtain ⟨hm, hm0, hk1⟩ := hμ' t ht
    -- the preimage under the push
    obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Icc (0 : ℝ) 1, ‖w - (1 - r) • (t • c)‖ - r = 0 :=
      intermediate_value_Icc' zero_le_one (by fun_prop)
        ⟨by simpa using sub_nonpos.2 hw, by simp⟩
    set v := w - (1 - r) • (t • c) with hv
    have hv' : ‖v‖ = r := sub_eq_zero.1 hr'
    -- the preimage under the radial map
    obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Icc (0 : ℝ) 1, max (μ t * s) (1 - k t * (1 - s)) = r :=
      intermediate_value_Icc zero_le_one (by fun_prop)
        ⟨by simpa [max_eq_left (sub_nonpos.2 hk1)] using hr.1,
          by simp only [mul_one, sub_self, mul_zero, sub_zero]; exact hr.2.trans (le_max_right _ _)⟩
    have hsv : ∃ z ∈ closedBall (0 : ℂ) 1, radialShrink (μ t) (k t) z = v := by
      rcases eq_or_ne v 0 with h | h
      · exact ⟨0, by simp, by rw [radialShrink, smul_zero, h]⟩
      · have hr0 : 0 < r := hv' ▸ norm_pos_iff.2 h
        have hn : ‖(s / r) • v‖ = s := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 hr0.le), hv',
            div_mul_cancel₀ _ hr0.ne']
        refine ⟨(s / r) • v, mem_closedBall_zero_iff.2 (hn.trans_le hs.2), ?_⟩
        have hs0 : s ≠ 0 := fun h0 => hr0.ne' (by
          rw [← hs', h0, mul_zero, sub_zero, mul_one, max_eq_left (sub_nonpos.2 hk1)])
        rw [radialShrink, hn, smul_smul]
        convert one_smul ℝ v using 2
        have hs0' : 0 < s := lt_of_le_of_ne hs.1 hs0.symm
        have hmx : max (μ t) ((1 - k t * (1 - s)) / s) * s = r := by
          rw [max_mul_of_nonneg _ _ hs.1, div_mul_cancel₀ _ hs0, hs']
        field_simp
        linarith
    obtain ⟨z, hz, hzv⟩ := hsv
    refine ⟨z, hz, ?_⟩
    simp only [hσ, discPush, hzv, hv']
    exact sub_add_cancel w _
  · simp only [hσ, hμ, hk, discPush, zero_mul, sub_zero, zero_smul, smul_zero, add_zero, one_mul,
      div_self (sub_pos.2 hρ).ne']
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [radialShrink]
    · rw [radialShrink, one_mul, sub_sub_cancel, div_self (norm_ne_zero_iff.2 hz0), max_self,
        one_smul]
  · obtain ⟨hm, -, hk1⟩ := hμ' t ht
    simp [hσ, discPush, radialShrink, hz, max_eq_right hm.2]
  · obtain ⟨hm, -, -⟩ := hμ' 1 ⟨zero_le_one, le_rfl⟩
    have he : μ 1 = η := by simp [hμ]
    refine hεU ?_
    have hrad : radialShrink η ((1 - η * ρ) / (1 - ρ)) z = η • z := by
      rw [← he]
      exact radialShrink_of_le hm hρ hz
    simp only [hσ, hk, discPush, he, hrad, one_smul, mem_ball, dist_eq_norm]
    rw [show η • z + (1 - ‖η • z‖) • c - c = η • z - ‖η • z‖ • c by module]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul ‖η • z‖, norm_norm, norm_smul, Real.norm_of_nonneg hη0.le]
    have h4 : η ≤ ε / 4 := min_le_right _ _
    nlinarith [mul_le_one₀ (hz.trans hρ.le) (norm_nonneg c) hc.le, norm_nonneg z]

end FarFloer.LensSpace
