/-
Weights and tubes for the hybrid of two bands.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Weights and tubes for the hybrid of two bands

Two auxiliary facts for blending a family of bands into a fixed band near their common edge.

* `HybridBand.exists_contDiff_weight`: a smooth weight with values in `[0, 1]` which is `1` on
  an interval, vanishes outside a larger open interval, and has bounded derivative.
* `HybridBand.exists_pos_forall_of_eventually`: a property which holds near every point of the
  edge `s = 0` of the band `[0, 1] × [c, d]`, at all times of `[0, 1]`, holds on a band
  `[0, ρ] × [c, d]` at all times of `[-ρ, 1 + ρ]`.
-/

open Set Filter
open scoped Topology ContDiff

namespace HybridBand

/-- A smooth weight on the line with values in `[0, 1]`, equal to `1` on `[a, b]`, vanishing on
`(-∞, a₀]` and on `[b₀, ∞)`, with bounded derivative. -/
theorem exists_contDiff_weight {a₀ a b b₀ : ℝ} (ha : a₀ < a) (hb : b < b₀) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ t, 0 ≤ μ t ∧ μ t ≤ 1) ∧ (∀ t ∈ Icc a b, μ t = 1) ∧
      (∀ t, t ≤ a₀ → μ t = 0) ∧ (∀ t, b₀ ≤ t → μ t = 0) ∧ ∃ X : ℝ, ∀ t, |deriv μ t| ≤ X := by
  have ha' : 0 < a - a₀ := sub_pos.2 ha
  have hb' : 0 < b₀ - b := sub_pos.2 hb
  set μ : ℝ → ℝ := fun t => Real.smoothTransition ((t - a₀) / (a - a₀)) *
    Real.smoothTransition ((b₀ - t) / (b₀ - b)) with hμ
  have hsm : ContDiff ℝ ∞ μ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hleft : ∀ t, t ≤ a₀ → μ t = 0 := by
    intro t ht
    have h1 : (t - a₀) / (a - a₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha'.le
    simp only [hμ]
    rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
  have hright : ∀ t, b₀ ≤ t → μ t = 0 := by
    intro t ht
    have h1 : (b₀ - t) / (b₀ - b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hb'.le
    simp only [hμ]
    rw [Real.smoothTransition.zero_of_nonpos h1, mul_zero]
  refine ⟨μ, hsm, fun t => ⟨mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩, fun t ht => ?_,
    hleft, hright, ?_⟩
  · have h1 : 1 ≤ (t - a₀) / (a - a₀) := by
      rw [le_div_iff₀ ha']
      linarith [ht.1]
    have h2 : 1 ≤ (b₀ - t) / (b₀ - b) := by
      rw [le_div_iff₀ hb']
      linarith [ht.2]
    simp only [hμ]
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, one_mul]
  · have hd : Continuous (deriv μ) := hsm.continuous_deriv (by simp)
    obtain ⟨X, hX⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a₀ b₀) hd.continuousOn
    refine ⟨max X 0, fun t => ?_⟩
    by_cases ht : t ∈ Icc a₀ b₀
    · exact (hX t ht).trans (le_max_left _ _)
    · have hev : μ =ᶠ[𝓝 t] fun _ => 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht | ht
        · filter_upwards [Iio_mem_nhds ht] with x hx
          exact hleft x (le_of_lt hx)
        · filter_upwards [Ioi_mem_nhds ht] with x hx
          exact hright x (le_of_lt hx)
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _

/-- **A tube around the edge.**  If a property of the points `(u, s, t)` holds near every point
`(u, 0, t)` with `u ∈ [0, 1]` and `t ∈ [c, d]`, within the set of the points with `s ∈ [0, 1]`
and `t ∈ [c, d]`, then it holds for all `u ∈ [-ρ, 1 + ρ]`, `s ∈ [0, ρ]` and `t ∈ [c, d]`, for
some `ρ` in `(0, 1]`. -/
theorem exists_pos_forall_of_eventually {c d : ℝ} {P : ℝ × ℝ × ℝ → Prop}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c d,
      ∀ᶠ y in 𝓝[univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc c d)] ((u, 0, t) : ℝ × ℝ × ℝ), P y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ u ∈ Icc (-ρ) (1 + ρ), ∀ s ∈ Icc (0 : ℝ) ρ, ∀ t ∈ Icc c d, P (u, s, t) := by
  set S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc c d) with hS
  set K : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (({0} : Set ℝ) ×ˢ Icc c d) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc)
  set V : Set (ℝ × ℝ × ℝ) := {y | ∃ O : Set (ℝ × ℝ × ℝ), IsOpen O ∧ y ∈ O ∧ ∀ z ∈ O ∩ S, P z}
    with hV
  have hVo : IsOpen V := by
    refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
    obtain ⟨O, hO, hyO, hOP⟩ := hy
    exact ⟨O, fun z hz => ⟨O, hO, hz, hOP⟩, hO, hyO⟩
  have hKV : K ⊆ V := by
    rintro ⟨u, s, t⟩ ⟨hu, hs, ht⟩
    have hs0 : s = 0 := hs
    subst hs0
    obtain ⟨O, hO, hxO, hOP⟩ := mem_nhdsWithin.1 (h u hu t ht)
    exact ⟨O, hO, hxO, fun z hz => hOP hz⟩
  obtain ⟨δ, hδ, hδV⟩ := hKc.exists_thickening_subset_open hVo hKV
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, min_le_right _ _,
    fun u hu s hs t ht => ?_⟩
  have hρ : min (δ / 2) 1 < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hρ1 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
  have hρ0 : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
  have hclamp : |u - max 0 (min u 1)| ≤ min (δ / 2) 1 := by
    rw [abs_le]
    rcases le_total u 1 with h1 | h1
    · rw [min_eq_left h1]
      rcases le_total 0 u with h0 | h0
      · rw [max_eq_right h0]
        constructor <;> linarith [hu.1, hu.2, hρ0]
      · rw [max_eq_left h0]
        constructor <;> linarith [hu.1, hu.2, hρ0]
    · rw [min_eq_right h1, max_eq_right zero_le_one]
      constructor <;> linarith [hu.1, hu.2, hρ0]
  have hmem : ((u, s, t) : ℝ × ℝ × ℝ) ∈ Metric.thickening δ K := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(max 0 (min u 1), 0, t), ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
      rfl, ht⟩, ?_⟩
    change max (dist u (max 0 (min u 1))) (max (dist s 0) (dist t t)) < δ
    rw [dist_self, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (lt_of_le_of_lt hclamp hρ) (max_lt
      (lt_of_le_of_lt (by rw [abs_of_nonneg hs.1]; exact hs.2) hρ) hδ)
  obtain ⟨O, -, hyO, hOP⟩ := hδV hmem
  exact hOP _ ⟨hyO, mem_univ _, ⟨hs.1, hs.2.trans hρ1⟩, ht⟩

end HybridBand
