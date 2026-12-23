/-
Arcs to the bottom of an obstacle and the first place where they leave a region right of a ramp.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.Ramp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Arcs to the bottom of an obstacle

An arc runs in the part of the open strip right of the vertical `L` off the obstacle
`[L, R] × [B, T]`, from the height `e` to the bottom of the obstacle, rising at both ends.  For a
narrow ramp around the obstacle it crosses the graph of the ramp once, leftwards, where it rises.

## Main definitions

* `DefectTQFT.FRS.legRegion L R B T e`: the region of the arc.
* `DefectTQFT.FRS.IsLegArc L R B T e s₀ s₁ γ`: the arcs.

## Main results

* `DefectTQFT.FRS.IsLegArc.exists_crossing`: the crossing.
-/

open Set Filter Function Metric
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- A function which falls at each of its zeros is negative after its first one. -/
theorem neg_of_falling_at_zeros {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b)) (ha : f a = 0)
    (hz : ∀ x ∈ Ico a b, f x = 0 → ∃ d < 0, HasDerivAt f d x) : ∀ x ∈ Ioo a b, f x < 0 := by
  intro x hx
  by_contra hx0
  obtain ⟨d, hd, hfd⟩ := hz a ⟨le_rfl, hx.1.trans hx.2⟩ ha
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hfd).mono_left
    (nhdsWithin_mono _ (s := Ioi a) fun u hu => ne_of_gt hu)
  have hnear : ∀ᶠ u in 𝓝[>] a, u ∈ Ioo a x := Ioo_mem_nhdsGT hx.1
  obtain ⟨a', ha'x, ha'⟩ := (hnear.and (hsl.eventually (gt_mem_nhds hd))).exists
  rw [slope_def_field, ha, sub_zero] at ha'
  have hfa' : f a' < 0 := by
    by_contra hneg
    exact ha'.not_ge (div_nonneg (not_lt.1 hneg) (sub_nonneg.2 ha'x.1.le))
  -- the first later point which is not negative
  have hsub : Icc a' x ⊆ Icc a b := Icc_subset_Icc ha'x.1.le hx.2.le
  set Y : Set ℝ := {u ∈ Icc a' x | 0 ≤ f u}
  have hYc : IsCompact Y := isCompact_Icc.of_isClosed_subset
    (((hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici : IsClosed _))
    inter_subset_left
  obtain ⟨y, ⟨hyI, hy⟩, hmin⟩ := hYc.exists_isLeast ⟨x, ⟨ha'x.2.le, le_rfl⟩, not_lt.1 hx0⟩
  have hay : a' < y := hyI.1.lt_of_ne fun e => by
    rw [← e] at hy
    linarith
  have hy0 : f y = 0 := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) hy
    obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hyI.1
      ((hc.mono hsub).mono (Icc_subset_Icc_right hyI.2))
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hfa'.le, hlt.le⟩)
    obtain rfl := le_antisymm hv.2 (hmin ⟨⟨hv.1, hv.2.trans hyI.2⟩, hv0.ge⟩)
    exact hlt.ne' hv0
  obtain ⟨d', hd', hfd'⟩ := hz y ⟨ha'x.1.le.trans hyI.1, hyI.2.trans_lt hx.2⟩ hy0
  refine hd'.not_ge (ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hfd').mono_left
    (nhdsWithin_mono _ (s := Iio y) fun v hv => ne_of_lt hv)) ?_)
  filter_upwards [Ioo_mem_nhdsLT hay] with v hv
  rw [slope_def_field, hy0, sub_zero]
  refine div_nonneg_of_nonpos (not_lt.1 fun hneg => ?_) (sub_nonpos.2 hv.2.le)
  exact (hmin ⟨⟨hv.1.le, hv.2.le.trans hyI.2⟩, hneg.le⟩).not_gt hv.2

/-- The strip right of the vertical `L` above the height `e`, off the obstacle. -/
def legRegion (L R B T e : ℝ) : Set (ℝ × ℝ) :=
  (Ioo L 1 ×ˢ Ioo e 1) \ (Icc L R ×ˢ Icc B T)

/-- An arc in the region from its bottom to the bottom of the obstacle, rising at both ends, with
a smooth continuation at the start. -/
structure IsLegArc (L R B T e s₀ s₁ : ℝ) (γ : ℝ → ℝ × ℝ) : Prop where
  lt_one : R < 1
  lt_bottom : e < B
  lt_top : B < T
  start_lt : s₀ < s₁
  start_lt_one : s₁ < 1
  contDiffOn : ContDiffOn ℝ ∞ γ (Icc s₀ 1)
  injOn : InjOn γ (Icc s₁ 1)
  regular : ∀ s ∈ Icc s₁ 1, derivWithin γ (Icc s₀ 1) s ≠ 0
  start_fst : (γ s₁).1 ∈ Ioo L 1
  start_snd : (γ s₁).2 = e
  start_rises : 0 < (derivWithin γ (Icc s₀ 1) s₁).2
  inside : ∀ s ∈ Ioo s₁ 1, γ s ∈ legRegion L R B T e
  end_fst : (γ 1).1 ∈ Ioo L R
  end_snd : (γ 1).2 = B
  end_rises : 0 < (derivWithin γ (Icc s₀ 1) 1).2

namespace IsLegArc

variable {L R B T e s₀ s₁ : ℝ} {γ : ℝ → ℝ × ℝ}

/-- The ends of the obstacle are in their order. -/
theorem left_lt (h : IsLegArc L R B T e s₀ s₁ γ) : L < R :=
  h.end_fst.1.trans h.end_fst.2

/-- Inside the parameters the velocity is the derivative. -/
theorem hasDerivAt (h : IsLegArc L R B T e s₀ s₁ γ) {s : ℝ} (hs : s ∈ Ioo s₀ 1) :
    HasDerivAt γ (derivWithin γ (Icc s₀ 1) s) s :=
  (((h.contDiffOn s (Ioo_subset_Icc_self hs)).differentiableWithinAt (by simp)
    ).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

/-- The velocity is continuous. -/
theorem continuousOn_deriv (h : IsLegArc L R B T e s₀ s₁ γ) :
    ContinuousOn (derivWithin γ (Icc s₀ 1)) (Icc s₀ 1) :=
  h.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc (h.start_lt.trans h.start_lt_one))
    (by simp)

/-- **The crossing with a narrow ramp.** -/
theorem exists_crossing (h : IsLegArc L R B T e s₀ s₁ γ) :
    ∃ w sE : ℝ, 0 < w ∧ e ≤ B - w ∧ sE ∈ Ioo s₁ 1 ∧ (γ sE).1 = ramp L R B T w (γ sE).2 ∧
      (derivWithin γ (Icc s₀ 1) sE).1 <
        deriv (ramp L R B T w) (γ sE).2 * (derivWithin γ (Icc s₀ 1) sE).2 ∧
      (∀ s ∈ Ico s₁ sE, ramp L R B T w (γ s).2 < (γ s).1) ∧
      (∀ s ∈ Ioc sE 1, (γ s).1 < ramp L R B T w (γ s).2) ∧
      ∀ s ∈ Icc sE 1, 0 < (derivWithin γ (Icc s₀ 1) s).2 := by
  set D := derivWithin γ (Icc s₀ 1)
  have hLR := h.left_lt
  set ξ := (γ 1).1 with hξ
  obtain ⟨d₀, hd₀, hdL, hdR⟩ : ∃ d₀ > 0, L < ξ - d₀ ∧ ξ + d₀ < R :=
    ⟨min (ξ - L) (R - ξ) / 2, half_pos (lt_min (sub_pos.2 h.end_fst.1) (sub_pos.2 h.end_fst.2)),
      by linarith [min_le_left (ξ - L) (R - ξ), h.end_fst.1],
      by linarith [min_le_right (ξ - L) (R - ξ), h.end_fst.2]⟩
  -- the part next to the end
  set sub : Set ℝ := Icc s₁ 1
  have h1mem : (1 : ℝ) ∈ Icc s₀ 1 := ⟨(h.start_lt.trans h.start_lt_one).le, le_rfl⟩
  obtain ⟨m₁, hm₁, hm₁'⟩ : ∃ m₁ > 0, m₁ < (D 1).2 :=
    ⟨(D 1).2 / 2, half_pos h.end_rises, half_lt_self h.end_rises⟩
  obtain ⟨η, hη, hη1, hgerm⟩ : ∃ η > 0, η < 1 - s₁ ∧ ∀ s ∈ Icc (1 - η) 1,
      |(γ s).1 - ξ| ≤ d₀ ∧ m₁ < (D s).2 := by
    have hev : ∀ᶠ s in 𝓝[Icc s₀ 1] (1 : ℝ), |(γ s).1 - ξ| ≤ d₀ ∧ m₁ < (D s).2 :=
      ((((h.contDiffOn.continuousOn.fst 1 h1mem).sub continuousWithinAt_const).abs
        ).eventually (Iic_mem_nhds (by simpa using hd₀))).and
      (((h.continuousOn_deriv.snd) 1 h1mem).eventually (Ioi_mem_nhds hm₁'))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨min (ε / 2) ((1 - s₁) / 2), lt_min (half_pos hε) (by linarith [h.start_lt_one]),
      by linarith [min_le_right (ε / 2) ((1 - s₁) / 2), h.start_lt_one], fun s hs => hsub ⟨?_, ?_⟩⟩
    · rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left (ε / 2) ((1 - s₁) / 2)]
    · exact ⟨by linarith [hs.1, h.start_lt, min_le_right (ε / 2) ((1 - s₁) / 2), h.start_lt_one],
        hs.2⟩
  have hsubI : Icc (1 - η) 1 ⊆ Icc s₀ 1 := Icc_subset_Icc (by linarith [h.start_lt]) le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h.continuousOn_deriv.mono hsubI).fst)
  -- the earlier part stays off a thickened obstacle
  set K : Set (ℝ × ℝ) := γ '' Icc s₁ (1 - η)
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn
    (h.contDiffOn.continuousOn.mono (Icc_subset_Icc h.start_lt.le (by linarith)))
  have hKobs : Disjoint (Icc L R ×ˢ Icc B T) K := disjoint_right.2 fun x hx hobs => by
    obtain ⟨s, hs, rfl⟩ := hx
    rcases hs.1.eq_or_lt with rfl | hs'
    · have := hobs.2.1
      rw [h.start_snd] at this
      linarith [h.lt_bottom]
    · exact (h.inside s ⟨hs', by linarith [hs.2]⟩).2 hobs
  obtain ⟨ε, hε, hεK⟩ := hKobs.exists_thickenings (isCompact_Icc.prod isCompact_Icc) hK.isClosed
  obtain ⟨m, hm, hmramp⟩ := exists_pos_le_deriv_ramp (B := B) (T := T) hLR h.lt_top hdL hdR
  obtain ⟨w, hw, hwe, hwε, hwM⟩ : ∃ w > 0, e ≤ B - w ∧ w < ε ∧ M < m / w * m₁ := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 ⟨by linarith, le_rfl⟩)
    refine ⟨min (B - e) (min (ε / 2) (m * m₁ / (M + 1))), lt_min (sub_pos.2 h.lt_bottom)
      (lt_min (half_pos hε) (by positivity)), by linarith [min_le_left (B - e) (min (ε / 2)
        (m * m₁ / (M + 1)))], ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
        (half_lt_self hε), ?_⟩
    set w := min (B - e) (min (ε / 2) (m * m₁ / (M + 1)))
    have hw : 0 < w := lt_min (sub_pos.2 h.lt_bottom) (lt_min (half_pos hε) (by positivity))
    have h1 : w ≤ m * m₁ / (M + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hw]
    have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < M + 1)).1 h1
    nlinarith
  set f : ℝ → ℝ := fun s => (γ s).1 - ramp L R B T w (γ s).2 with hfdef
  have hfc : ContinuousOn f (Icc s₀ 1) := h.contDiffOn.continuousOn.fst.sub
    (contDiff_ramp.continuous.comp_continuousOn h.contDiffOn.continuousOn.snd)
  have hbefore : ∀ s ∈ Icc s₁ (1 - η), 0 < f s := fun s hs => by
    have hx : L < (γ s).1 := by
      rcases hs.1.eq_or_lt with rfl | hs'
      · exact h.start_fst.1
      · exact (h.inside s ⟨hs', by linarith [hs.2]⟩).1.1.1
    refine sub_pos.2 ?_
    by_cases ht : B - w < (γ s).2 ∧ (γ s).2 < T + w
    · refine (ramp_mem hLR.le _).2.trans_lt (not_le.1 fun hxR => ?_)
      refine (hεK.le_bot ⟨?_, self_subset_thickening hε _ (mem_image_of_mem γ hs)⟩ : _)
      refine mem_thickening_iff.2 ⟨((γ s).1, max B (min (γ s).2 T)),
        ⟨⟨hx.le, hxR⟩, le_max_left _ _, max_le h.lt_top.le (min_le_right _ _)⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_lt]
      rcases le_total (γ s).2 T with e1 | e1
      · rw [min_eq_left e1]
        rcases le_total B (γ s).2 with e2 | e2
        · rw [max_eq_right e2]; constructor <;> linarith
        · rw [max_eq_left e2]; constructor <;> linarith [ht.1]
      · rw [min_eq_right e1, max_eq_right h.lt_top.le]
        constructor <;> linarith [ht.2]
    · rw [ramp_eq_lower hw (by
        rcases not_and_or.1 ht with e1 | e1
        exacts [Or.inl (not_lt.1 e1), Or.inr (not_lt.1 e1)])]
      exact hx
  have hf1 : f 1 < 0 := by
    simp only [hfdef, h.end_snd, ramp_eq_upper hw ⟨le_rfl, h.lt_top.le⟩]
    linarith [h.end_fst.2]
  -- at every zero next to the end the difference falls
  have hrise : StrictMonoOn (fun s => (γ s).2) (Icc (1 - η) 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s => (D s).2) (convex_Icc _ _)
      ((h.contDiffOn.continuousOn.mono hsubI).snd) (fun s hs => ?_)
      fun s hs => hm₁.trans (hgerm s (interior_subset hs)).2
    rw [interior_Icc] at hs
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      (h.hasDerivAt ⟨by linarith [hs.1, h.start_lt], hs.2⟩)).hasDerivWithinAt
  have hfall : ∀ s ∈ Ico (1 - η) 1, f s = 0 →
      ∃ d < 0, HasDerivAt f d s ∧
        d = (D s).1 - deriv (ramp L R B T w) (γ s).2 * (D s).2 := by
    intro s hs hs0
    have hsI : s ∈ Icc (1 - η) 1 := Ico_subset_Icc_self hs
    have hle : (γ s).2 ≤ B := h.end_snd ▸ (hrise.monotoneOn hsI ⟨by linarith, le_rfl⟩ hs.2.le)
    obtain ⟨hg1, hg2⟩ := hgerm s hsI
    have hr : ramp L R B T w (γ s).2 = (γ s).1 := (sub_eq_zero.1 hs0).symm
    have hmem : ramp L R B T w (γ s).2 ∈ Icc (ξ - d₀) (ξ + d₀) := by
      rw [hr]
      obtain ⟨a, b⟩ := abs_le.1 hg1
      constructor <;> linarith
    have hsl := hmramp w hw _ hle hmem
    have hgd := h.hasDerivAt (s := s) ⟨by linarith [hs.1, h.start_lt], hs.2⟩
    refine ⟨_, ?_, ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hgd).sub
      (((contDiff_ramp (L := L) (R := R) (B := B) (T := T) (w := w)).differentiable (by simp)
        _).hasDerivAt.comp s
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hgd)), rfl⟩
    show (D s).1 - deriv (ramp L R B T w) (γ s).2 * (D s).2 < 0
    have hb : (D s).1 ≤ M := (le_abs_self _).trans (hM s hsI)
    have : m / w * m₁ ≤ deriv (ramp L R B T w) (γ s).2 * (D s).2 :=
      mul_le_mul hsl hg2.le hm₁.le ((div_pos hm hw).le.trans hsl)
    linarith
  -- the first zero
  set Z : Set ℝ := {s ∈ Icc (1 - η) 1 | f s ≤ 0} with hZ
  have hZc : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (((hfc.mono hsubI).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic : IsClosed _))
    inter_subset_left
  obtain ⟨sE, ⟨hsEI, hsE⟩, hmin⟩ := hZc.exists_isLeast ⟨1, ⟨by linarith, le_rfl⟩, hf1.le⟩
  have hb0 : 0 < f (1 - η) := hbefore _ ⟨by linarith, le_rfl⟩
  have hsE0 : f sE = 0 := by
    refine le_antisymm hsE (not_lt.1 fun hlt => ?_)
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hsEI.1
      ((hfc.mono hsubI).mono (Icc_subset_Icc_right hsEI.2)) (show (0 : ℝ) ∈ Icc _ _ from
        ⟨hlt.le, hb0.le⟩)
    obtain rfl := le_antisymm hx.2 (hmin ⟨⟨hx.1, hx.2.trans hsEI.2⟩, hx0.le⟩)
    exact hlt.ne hx0
  have hsElt : sE < 1 := hsEI.2.lt_of_ne fun e' => by
    rw [e'] at hsE0
    linarith
  obtain ⟨d, hd, -, hdeq⟩ := hfall sE ⟨hsEI.1, hsElt⟩ hsE0
  refine ⟨w, sE, hw, hwe, ⟨by linarith [hsEI.1], hsElt⟩, sub_eq_zero.1 hsE0, ?_, fun s hs => ?_,
    fun s hs => ?_, fun s hs => hm₁.trans (hgerm s ⟨hsEI.1.trans hs.1, hs.2⟩).2⟩
  · linarith
  · rcases le_or_gt s (1 - η) with h' | h'
    · exact sub_pos.1 (hbefore s ⟨hs.1, h'⟩)
    · exact sub_pos.1 (not_le.1 fun h'' =>
        (hmin ⟨⟨h'.le, by linarith [hs.2]⟩, h''⟩).not_gt hs.2)
  · refine sub_neg.1 ?_
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact hf1
    · exact neg_of_falling_at_zeros (hfc.mono ((Icc_subset_Icc_left hsEI.1).trans hsubI)) hsE0
        (fun x hx hx0 => by
          obtain ⟨d', hd', hfd, -⟩ := hfall x ⟨hsEI.1.trans hx.1, hx.2⟩ hx0
          exact ⟨d', hd', hfd⟩) s ⟨hs.1, hs1⟩

end IsLegArc

end DefectTQFT.FRS

end
