/-
The part of an injective regular arc in a small disc about one of its points.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Small discs about a point of an arc

An injective arc that passes a point with a velocity that does not vanish meets every small enough
disc about the point in one subarc, with the point inside.

## Main results

* `FloerLinks.Sweep.exists_radius_subarc`: **small discs cut out subarcs.**
-/

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace FloerLinks.Sweep

/-- **Small discs cut out subarcs.** -/
theorem exists_radius_subarc {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ γ)
    {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) (hd : deriv γ t₀ ≠ 0) (hinj : InjOn γ (Icc a b)) :
    ∃ ρ > 0, ∀ r ∈ Ioo 0 ρ, ∃ lo hi, a < lo ∧ lo < t₀ ∧ t₀ < hi ∧ hi < b ∧
      ∀ t ∈ Icc a b, (dist (γ t) (γ t₀) ≤ r ↔ t ∈ Icc lo hi) ∧
        (dist (γ t) (γ t₀) < r ↔ t ∈ Ioo lo hi) := by
  let g : ℝ → ℝ := fun t => ‖γ t - γ t₀‖ ^ 2
  let h : ℝ → ℝ := fun t => 2 * ⟪γ t - γ t₀, deriv γ t⟫
  have hγ' : ∀ t, HasDerivAt γ (deriv γ t) t := fun t => (hγ.differentiable (by simp) t).hasDerivAt
  have hg : ∀ t, HasDerivAt g (h t) t := fun t => ((hγ' t).sub_const _).norm_sq
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  -- the slope of the squared distance has the sign of the parameter
  have hh : HasDerivAt h (2 * ⟪deriv γ t₀, deriv γ t₀⟫) t₀ := by
    have h2 := ((contDiff_infty_iff_deriv.1 hγ).2.differentiable (by simp) t₀).hasDerivAt
    have := (((hγ' t₀).sub_const (γ t₀)).inner ℝ h2).const_mul 2
    simpa [h] using this
  have hpos : 0 < 2 * ⟪deriv γ t₀, deriv γ t₀⟫ := mul_pos two_pos (real_inner_self_pos.2 hd)
  obtain ⟨δ, hδ, hsub, hsign⟩ : ∃ δ > 0, Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo a b ∧
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), t ≠ t₀ → 0 < (t - t₀) * h t := by
    have h0 : h t₀ = 0 := by simp [h]
    have hslope := hasDerivAt_iff_tendsto_slope.1 hh |>.eventually (lt_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff] at hslope
    have hev := hslope.and (Ioo_mem_nhds ht.1 ht.2)
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨e / 2, half_pos he, fun t htm => (hball (y := t) ?_).2, fun t htm hne => ?_⟩
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [htm.1, htm.2]
    · have hs := (hball (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [htm.1, htm.2])).1 hne
      rw [slope_def_field, h0, sub_zero, div_pos_iff] at hs
      rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [mul_pos h₂ h₁, mul_pos_of_neg_of_neg h₂ h₁]
  have hmem : ∀ {t}, t ∈ Icc (t₀ - δ) (t₀ + δ) → t ∈ Icc a b := fun ht =>
    Ioo_subset_Icc_self (hsub ht)
  have hleft : StrictAntiOn g (Icc (t₀ - δ) t₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hgc.continuousOn fun t htm => ?_
    rw [interior_Icc] at htm
    rw [(hg t).deriv]
    have := hsign t ⟨htm.1.le, le_add_of_le_of_nonneg htm.2.le hδ.le⟩ htm.2.ne
    exact ((mul_pos_iff.1 this).resolve_left fun e => e.1.not_ge (sub_nonpos.2 htm.2.le)).2
  have hright : StrictMonoOn g (Icc t₀ (t₀ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hgc.continuousOn fun t htm => ?_
    rw [interior_Icc] at htm
    rw [(hg t).deriv]
    have := hsign t ⟨sub_le_iff_le_add.2 (le_add_of_le_of_nonneg htm.1.le hδ.le), htm.2.le⟩
        htm.1.ne'
    exact ((mul_pos_iff.1 this).resolve_right fun e => e.1.not_ge (sub_nonneg.2 htm.1.le)).2
  -- away from the point the distance is bounded below
  have hg0 : g t₀ = 0 := by simp [g]
  have hgpos : ∀ t ∈ Icc a b, t ≠ t₀ → 0 < g t := fun t htm hne => by
    have : γ t - γ t₀ ≠ 0 := sub_ne_zero.2 fun e => hne (hinj htm (Ioo_subset_Icc_self ht) e)
    positivity
  have hl := hsub (left_mem_Icc.2 (le_add_of_le_of_nonneg (sub_le_self _ hδ.le) hδ.le))
  have hr' := hsub (right_mem_Icc.2 (le_add_of_le_of_nonneg (sub_le_self _ hδ.le) hδ.le))
  obtain ⟨z, hz, hmin⟩ := (isCompact_Icc.union isCompact_Icc).exists_isMinOn
    (s := Icc a (t₀ - δ) ∪ Icc (t₀ + δ) b) ⟨a, .inl ⟨le_rfl, hl.1.le⟩⟩ hgc.continuousOn
  have hzab : z ∈ Icc a b ∧ z ≠ t₀ := by
    rcases hz with hz | hz
    · exact ⟨⟨hz.1, hz.2.trans hl.2.le⟩, fun e => hz.2.not_gt
        (sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos e.ge hδ))⟩
    · exact ⟨⟨hr'.1.le.trans hz.1, hz.2⟩, fun e => hz.1.not_gt (lt_add_of_le_of_pos e.le hδ)⟩
  refine ⟨√(g z), Real.sqrt_pos.2 (hgpos z hzab.1 hzab.2), fun r hr => ?_⟩
  have hrz : r ^ 2 < g z := by
    have := pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero
    rwa [Real.sq_sqrt (hgpos z hzab.1 hzab.2).le] at this
  have hbig : ∀ t ∈ Icc a (t₀ - δ) ∪ Icc (t₀ + δ) b, r ^ 2 < g t := fun t htm =>
    hrz.trans_le (hmin htm)
  have h2 : 0 < r ^ 2 := pow_pos hr.1 2
  obtain ⟨lo, hlo, hglo⟩ := intermediate_value_Ioo' (sub_le_self _ hδ.le : t₀ - δ ≤ t₀)
      hgc.continuousOn
    (show r ^ 2 ∈ Ioo (g t₀) (g (t₀ - δ)) from
      ⟨hg0 ▸ h2, hbig _ (.inl ⟨hl.1.le, le_rfl⟩)⟩)
  obtain ⟨hi, hhi, hghi⟩ := intermediate_value_Ioo (le_add_of_nonneg_right hδ.le : t₀ ≤ t₀ + δ)
      hgc.continuousOn
    (show r ^ 2 ∈ Ioo (g t₀) (g (t₀ + δ)) from
      ⟨hg0 ▸ h2, hbig _ (.inr ⟨le_rfl, hr'.2.le⟩)⟩)
  refine ⟨lo, hi, hl.1.trans hlo.1, hlo.2, hhi.1, hhi.2.trans hr'.2, fun t htm => ?_⟩
  have key : (g t ≤ r ^ 2 ↔ t ∈ Icc lo hi) ∧ (g t < r ^ 2 ↔ t ∈ Ioo lo hi) := by
    by_cases hout : t ∈ Icc a (t₀ - δ) ∪ Icc (t₀ + δ) b
    · have := hbig t hout
      have hno : t ∉ Icc lo hi := fun e => by
        rcases hout with h' | h'
        · exact h'.2.not_gt (hlo.1.trans_le e.1)
        · exact h'.1.not_gt (e.2.trans_lt hhi.2)
      exact ⟨iff_of_false this.not_ge hno,
        iff_of_false this.le.not_gt fun e => hno (Ioo_subset_Icc_self e)⟩
    rcases le_total t t₀ with hle | hle
    · have hm : t ∈ Icc (t₀ - δ) t₀ :=
        ⟨(not_le.1 fun e => hout (.inl ⟨htm.1, e⟩)).le, hle⟩
      rw [← hglo, hleft.le_iff_ge hm ⟨hlo.1.le, hlo.2.le⟩,
        hleft.lt_iff_gt hm ⟨hlo.1.le, hlo.2.le⟩]
      exact ⟨⟨fun e => ⟨e, hle.trans hhi.1.le⟩, fun e => e.1⟩,
        ⟨fun e => ⟨e, hle.trans_lt hhi.1⟩, fun e => e.1⟩⟩
    · have hm : t ∈ Icc t₀ (t₀ + δ) :=
        ⟨hle, (not_le.1 fun e => hout (.inr ⟨e, htm.2⟩)).le⟩
      rw [← hghi, hright.le_iff_le hm ⟨hhi.1.le, hhi.2.le⟩,
        hright.lt_iff_lt hm ⟨hhi.1.le, hhi.2.le⟩]
      exact ⟨⟨fun e => ⟨hlo.2.le.trans hle, e⟩, fun e => e.2⟩,
        ⟨fun e => ⟨hlo.2.trans_le hle, e⟩, fun e => e.2⟩⟩
  rw [dist_eq_norm, ← pow_le_pow_iff_left₀ (norm_nonneg _) hr.1.le two_ne_zero,
    ← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.1.le two_ne_zero]
  exact key

end FloerLinks.Sweep

end
