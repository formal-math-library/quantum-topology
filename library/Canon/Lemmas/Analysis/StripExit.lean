/-
The exit of a plane curve from a small strip.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Leaving a small strip

A plane curve that starts at the origin with a velocity that points upwards leaves every small
horizontal strip around it exactly once near the start, at a place given by the velocity.

## Main results

* `exists_stripExit`: the parameters of the exits and their properties.
-/

open Set Filter Topology

noncomputable section

/-- A curve `ζ` from the origin whose velocity `v` points upwards has, near the start, one exit
from each small strip `|y| ≤ η / 2`: it tends to the start with `η`, stays in the strip before it
and above afterwards, and its place is `η v.1 / (2 v.2)` up to smaller terms. -/
theorem exists_stripExit {ζ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (h0 : ζ 0 = 0) (hv : HasDerivAt ζ v 0)
    (hd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ ζ t) (hc : ContinuousAt (deriv ζ) 0) (hv2 : 0 < v.2) :
    ∃ δ > (0 : ℝ), ∃ s : ℝ → ℝ, Tendsto s (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun η => (ζ (s η)).1 / η) (𝓝[>] 0) (𝓝 (v.1 / (2 * v.2))) ∧
      (∀ t ∈ Icc 0 δ, DifferentiableAt ℝ ζ t ∧ 0 < (deriv ζ t).2) ∧
      ∀ᶠ η in 𝓝[>] 0, s η ∈ Ioo 0 δ ∧ (ζ (s η)).2 = η / 2 ∧
        (∀ t ∈ Icc 0 (s η), (ζ t).2 ∈ Icc 0 (η / 2)) ∧ ∀ t ∈ Ioc (s η) δ, η / 2 < (ζ t).2 := by
  have hd2 : ∀ᶠ t in 𝓝 0, 0 < (deriv ζ t).2 := by
    have h1 : ContinuousAt (fun t => (deriv ζ t).2) 0 := continuous_snd.continuousAt.comp hc
    exact h1.eventually_const_lt (show 0 < (deriv ζ 0).2 by rwa [hv.deriv])
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and hd2)
  have hmem : ∀ t ∈ Icc 0 (δ / 2), DifferentiableAt ℝ ζ t ∧ 0 < (deriv ζ t).2 := fun t ht =>
    hball t (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
  have hD : ∀ t ∈ Icc 0 (δ / 2), HasDerivAt (fun t => (ζ t).2) (deriv ζ t).2 t := fun t ht =>
    (hmem t ht).1.hasDerivAt.snd
  have hmono : StrictMonoOn (fun t => (ζ t).2) (Icc 0 (δ / 2)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD t (interior_subset ht)).hasDerivWithinAt)
      fun t ht => (hmem t (interior_subset ht)).2
  have hcont : ContinuousOn (fun t => (ζ t).2) (Icc 0 (δ / 2)) := fun t ht =>
    (hD t ht).continuousAt.continuousWithinAt
  have hz : (fun t => (ζ t).2) 0 = 0 := by simp [h0]
  have hδ2 : (0 : ℝ) < δ / 2 := half_pos hδ
  have htop : 0 < (ζ (δ / 2)).2 := by
    simpa [h0] using hmono (left_mem_Icc.2 hδ2.le) (right_mem_Icc.2 hδ2.le) hδ2
  have hex : ∀ η, ∃ s, η ∈ Ioo 0 (2 * (ζ (δ / 2)).2) → s ∈ Ioo 0 (δ / 2) ∧ (ζ s).2 = η / 2 := by
    intro η
    by_cases hη : η ∈ Ioo 0 (2 * (ζ (δ / 2)).2)
    · obtain ⟨s, hs, he⟩ := intermediate_value_Ioo hδ2.le hcont
        (show η / 2 ∈ Ioo ((fun t => (ζ t).2) 0) ((fun t => (ζ t).2) (δ / 2)) by
          rw [hz]
          exact ⟨by linarith [hη.1], by linarith [hη.2]⟩)
      exact ⟨s, fun _ => ⟨hs, he⟩⟩
    · exact ⟨0, fun h => absurd h hη⟩
  choose s hs using hex
  have hev : ∀ᶠ η in 𝓝[>] 0, s η ∈ Ioo 0 (δ / 2) ∧ (ζ (s η)).2 = η / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * (ζ (δ / 2)).2 by linarith)] with η hη
    exact hs η hη
  have hlim : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have he : min ε (δ / 2) ∈ Icc 0 (δ / 2) := ⟨(lt_min hε hδ2).le, min_le_right _ _⟩
    have hpos : 0 < (ζ (min ε (δ / 2))).2 := by
      simpa [h0] using hmono (left_mem_Icc.2 hδ2.le) he (lt_min hε hδ2)
    filter_upwards [hev, Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * (ζ (min ε (δ / 2))).2 by linarith)]
      with η ⟨hη, heq⟩ hη'
    rw [Real.dist_eq, sub_zero, abs_of_pos hη.1]
    refine lt_of_lt_of_le ((hmono.lt_iff_lt (Ioo_subset_Icc_self hη) he).1 ?_) (min_le_left _ _)
    linarith [hη'.2]
  refine ⟨δ / 2, hδ2, s, hlim, ?_, hmem, hev.mono fun η ⟨hη, heq⟩ => ⟨hη, heq, fun t ht => ?_,
    fun t ht => ?_⟩⟩
  · have hs0 : Tendsto s (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, hev.mono fun η hη => ne_of_gt hη.1.1⟩
    have hsl := hv.tendsto_slope.comp hs0
    have h1 := (((continuous_fst.tendsto _).comp hsl).div
      (((continuous_snd.tendsto _).comp hsl).const_mul 2) (by positivity))
    refine h1.congr' (hev.mono fun η hη => ?_)
    have := hη.1.1.ne'
    simp [slope_def_module, h0, hη.2]
    field_simp
  · have hη' : s η ∈ Icc 0 (δ / 2) := Ioo_subset_Icc_self hη
    have ht' : t ∈ Icc 0 (δ / 2) := ⟨ht.1, ht.2.trans hη'.2⟩
    exact ⟨by simpa [h0] using hmono.monotoneOn (left_mem_Icc.2 hδ2.le) ht' ht.1,
      heq ▸ hmono.monotoneOn ht' hη' ht.2⟩
  · exact heq ▸ hmono (Ioo_subset_Icc_self hη) ⟨hη.1.le.trans ht.1.le, ht.2⟩ ht.1

end
