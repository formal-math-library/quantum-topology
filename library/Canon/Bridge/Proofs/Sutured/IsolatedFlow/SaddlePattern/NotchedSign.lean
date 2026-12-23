/-
The sign of a notched sheet flow: the old sign with a notch at each end of each strip.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Fingers
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.InsertHeight
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Triples
import Mathlib.Topology.PartitionOfUnity

/-!
# The sign of the changed field on the rim

Along the graph over an end of a strip the rate of the height of the side is its slope across the
graph times one excess, which is for small widths positive (at the other end negative) exactly
between two simple zeros next to `u = -ε/2` (or `ε/2`).  One finger move turns the sign exactly
there, so the changed field crosses the rim in proportion to the new sign and raises it at its
zeros.

## Main results

* `Canon.Sutured.SheetFlow.StripFamily.exists_notchedSign`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The excess over a graph `g`: on the graph, what the second coordinate of the model field
exceeds that of a vector along the graph with the same first coordinate by. -/
private def excess (g : ℝ → ℝ) (M ε ξ : ℝ) : ℝ :=
  StripModel.lift M ξ - g (ε * ξ) - ε * deriv g (ε * ξ) * StripModel.speed ξ

/-- Under the half turn the excess changes its sign. -/
private theorem excess_neg (g : ℝ → ℝ) (M ε ξ : ℝ) :
    excess g M ε ξ = -excess (fun x => -g (-x)) M ε (-ξ) := by
  have hd : deriv (fun x => -g (-x)) (ε * -ξ) = deriv g (ε * ξ) := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg, mul_neg, neg_neg]
  rw [excess, excess, hd, StripModel.lift_neg, StripModel.speed_neg, mul_neg, neg_neg]
  ring

/-- **For small widths the excess has two simple zeros**, about `-1/2`, and is positive exactly
between them. -/
private theorem eventually_excess {g : ℝ → ℝ} {M : ℝ}
    (hg : ∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ g u) (h0 : 0 < g 0) (hM : g 0 < M) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ a b, a ∈ Ioo (-(3 / 4) : ℝ) (-(9 / 16)) ∧
      b ∈ Ioo (-(7 / 16) : ℝ) (-(1 / 4)) ∧ ContinuousOn (excess g M ε) (Icc (-2) 2) ∧
      (∀ ξ ∈ Icc (-2 : ℝ) 2, (0 < excess g M ε ξ ↔ ξ ∈ Ioo a b) ∧
        (excess g M ε ξ = 0 ↔ ξ = a ∨ ξ = b)) ∧
      0 < deriv (excess g M ε) a ∧ deriv (excess g M ε) b < 0 := by
  obtain ⟨η, hη, hgη⟩ := Metric.eventually_nhds_iff.1 hg
  have hgU : ContDiffOn ℝ ∞ g (Metric.ball 0 η) := fun u hu =>
    (hgη (Metric.mem_ball.1 hu)).contDiffWithinAt
  set W : Set (ℝ × ℝ) := {p | p.1 * p.2 ∈ Metric.ball 0 η}
  have hW : IsOpen W := Metric.isOpen_ball.preimage (continuous_fst.mul continuous_snd)
  have hW0 : ∀ ξ, ((0 : ℝ), ξ) ∈ W := fun ξ => by simp [W, hη]
  set E : ℝ × ℝ → ℝ := fun p => excess g M p.1 p.2
  have hm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.1 * p.2) W :=
    (contDiff_fst.mul contDiff_snd).contDiffOn
  have hE : ContDiffOn ℝ ∞ E W :=
    (((StripModel.contDiff_lift M).comp contDiff_snd).contDiffOn.sub
      (hgU.comp hm fun p hp => hp)).sub ((contDiff_fst.contDiffOn.mul
        ((hgU.deriv_of_isOpen Metric.isOpen_ball le_rfl).comp hm fun p hp => hp)).mul
          (StripModel.contDiff_speed.comp contDiff_snd).contDiffOn)
  set D : ℝ × ℝ → ℝ := fun p => fderiv ℝ E p ((0 : ℝ), (1 : ℝ))
  have hder : ∀ ε ξ, (ε, ξ) ∈ W → HasDerivAt (excess g M ε) (D (ε, ξ)) ξ := fun ε ξ h =>
    ((hE.differentiableOn (by simp)).differentiableAt (hW.mem_nhds h)).hasFDerivAt.comp_hasDerivAt
      (f := fun x : ℝ => (ε, x)) ξ ((hasDerivAt_const ξ ε).prodMk (hasDerivAt_id ξ))
  have hzero : ∀ ξ, E (0, ξ) = StripModel.lift M ξ - g 0 := fun ξ => by simp [E, excess]
  have hD0 : ∀ ξ, D (0, ξ) = deriv (StripModel.lift M) ξ := fun ξ =>
    (hder 0 ξ (hW0 ξ)).unique
      ((((StripModel.contDiff_lift M).differentiable (by simp) ξ).hasDerivAt.sub_const
        (g 0)).congr_of_eventuallyEq (Eventually.of_forall hzero))
  have hEc : ∀ ξ, ContinuousAt E (0, ξ) := fun ξ =>
    hE.continuousOn.continuousAt (hW.mem_nhds (hW0 ξ))
  have hDc : ∀ ξ, ContinuousAt D (0, ξ) := fun ξ =>
    ((hE.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt
      (hW.mem_nhds (hW0 ξ))).clm_apply continuousAt_const
  obtain ⟨t, ⟨ht0, ht4⟩, hlt, heq, hda, hdb⟩ := StripModel.exists_crossing h0 hM
  set a₀ : ℝ := -(1 / 2) - t with ha₀
  set b₀ : ℝ := -(1 / 2) + t with hb₀
  have ht16 : 1 / 16 < t := by
    have h : g 0 < StripModel.lift M (-(1 / 2) + 1 / 16) := by
      rw [StripModel.lift_left M (by norm_num)]
      exact hM.trans_le (le_mul_of_one_le_right (h0.trans hM).le
        (StripModel.one_le_hump (by norm_num)))
    linarith [((hlt _).1 h).2, hb₀]
  have hdc : Continuous (deriv (StripModel.lift M)) :=
    (StripModel.contDiff_lift M).continuous_deriv (by simp)
  obtain ⟨r₁, hr₁, hpos⟩ := Metric.eventually_nhds_iff.1
    (hdc.continuousAt.eventually (eventually_gt_nhds hda))
  obtain ⟨r₂, hr₂, hneg⟩ := Metric.eventually_nhds_iff.1
    (hdc.continuousAt.eventually (eventually_lt_nhds hdb))
  obtain ⟨r, hr, hra, hrb, hrt, hrt'⟩ :
      ∃ r > 0, r < r₁ ∧ r < r₂ ∧ r < t - 1 / 16 ∧ r < 1 / 4 - t := by
    obtain ⟨r, ⟨h1, h2⟩, h3, h4⟩ := Filter.nonempty_of_mem (inter_mem
      (inter_mem (Ioo_mem_nhdsGT hr₁) (Ioo_mem_nhdsGT hr₂))
      (inter_mem (Ioo_mem_nhdsGT (sub_pos.2 ht16)) (Ioo_mem_nhdsGT (sub_pos.2 ht4))))
    exact ⟨r, h1.1, h1.2, h2.2, h3.2, h4.2⟩
  set K : Set ℝ := Icc (-2) (a₀ - r) ∪ Icc (b₀ + r) 2
  have hKneg : ∀ ξ ∈ K, E (0, ξ) < 0 := fun ξ hξ => by
    rw [hzero, sub_neg]
    rcases lt_trichotomy (StripModel.lift M ξ) (g 0) with h | h | h
    · exact h
    · rcases (heq ξ).1 h with rfl | rfl <;> rcases hξ with hξ | hξ <;>
        linarith [hξ.1, hξ.2, ha₀, hb₀]
    · have := (hlt ξ).1 h
      rcases hξ with hξ | hξ <;> linarith [hξ.1, hξ.2, this.1, this.2, ha₀, hb₀]
  have hmid : ∀ ξ ∈ Icc (a₀ + r) (b₀ - r), 0 < E (0, ξ) := fun ξ hξ => by
    rw [hzero, sub_pos]
    exact (hlt ξ).2 ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ ξ ∈ K, E (ε, ξ) < 0 :=
    (isCompact_Icc.union isCompact_Icc).eventually_forall_of_forall_eventually fun ξ hξ =>
      (hEc ξ).eventually (eventually_lt_nhds (hKneg ξ hξ))
  have e2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ ξ ∈ Icc (a₀ + r) (b₀ - r), 0 < E (ε, ξ) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun ξ hξ =>
      (hEc ξ).eventually (eventually_gt_nhds (hmid ξ hξ))
  have e3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ ξ ∈ Icc (a₀ - r) (a₀ + r), 0 < D (ε, ξ) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun ξ hξ =>
      (hDc ξ).eventually (eventually_gt_nhds (by
        rw [hD0]
        exact hpos (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξ.1, hξ.2])))
  have e4 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ ξ ∈ Icc (b₀ - r) (b₀ + r), D (ε, ξ) < 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun ξ hξ =>
      (hDc ξ).eventually (eventually_lt_nhds (by
        rw [hD0]
        exact hneg (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξ.1, hξ.2])))
  have e5 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ ξ ∈ Icc (-2 : ℝ) 2, (ε, ξ) ∈ W :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun ξ _ => hW.mem_nhds (hW0 ξ)
  filter_upwards [nhdsWithin_le_nhds (e1.and (e2.and (e3.and (e4.and e5))))]
    with ε ⟨h1, h2, h3, h4, h5⟩
  set f := excess g M ε
  have hd : ∀ ξ ∈ Icc (-2 : ℝ) 2, HasDerivAt f (D (ε, ξ)) ξ := fun ξ hξ => hder _ _ (h5 ξ hξ)
  have hc : ContinuousOn f (Icc (-2) 2) := fun ξ hξ => (hd ξ hξ).continuousAt.continuousWithinAt
  have hI₁ : Icc (a₀ - r) (a₀ + r) ⊆ Icc (-2) 2 := Icc_subset_Icc (by linarith) (by linarith)
  have hI₂ : Icc (b₀ - r) (b₀ + r) ⊆ Icc (-2) 2 := Icc_subset_Icc (by linarith) (by linarith)
  have hmono : StrictMonoOn f (Icc (a₀ - r) (a₀ + r)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono hI₁) fun ξ hξ => by
      rw [interior_Icc] at hξ
      rw [(hd ξ (hI₁ (Ioo_subset_Icc_self hξ))).deriv]
      exact h3 ξ (Ioo_subset_Icc_self hξ)
  have hanti : StrictAntiOn f (Icc (b₀ - r) (b₀ + r)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono hI₂) fun ξ hξ => by
      rw [interior_Icc] at hξ
      rw [(hd ξ (hI₂ (Ioo_subset_Icc_self hξ))).deriv]
      exact h4 ξ (Ioo_subset_Icc_self hξ)
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Ioo (by linarith : a₀ - r ≤ a₀ + r) (hc.mono hI₁)
    (show (0 : ℝ) ∈ Ioo (f (a₀ - r)) (f (a₀ + r)) from
      ⟨h1 _ (Or.inl ⟨by linarith, le_rfl⟩), h2 _ ⟨le_rfl, by linarith⟩⟩)
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Ioo' (by linarith : b₀ - r ≤ b₀ + r) (hc.mono hI₂)
    (show (0 : ℝ) ∈ Ioo (f (b₀ + r)) (f (b₀ - r)) from
      ⟨h1 _ (Or.inr ⟨le_rfl, by linarith⟩), h2 _ ⟨by linarith, le_rfl⟩⟩)
  have hout : ∀ ξ ∈ Icc (-2 : ℝ) 2, ξ < a ∨ b < ξ → f ξ < 0 := by
    rintro ξ hξ (h | h)
    · rcases le_total ξ (a₀ - r) with h' | h'
      · exact h1 ξ (Or.inl ⟨hξ.1, h'⟩)
      · exact hfa ▸ hmono ⟨h', by linarith [ha.2]⟩ (Ioo_subset_Icc_self ha) h
    · rcases le_total (b₀ + r) ξ with h' | h'
      · exact h1 ξ (Or.inr ⟨h', hξ.2⟩)
      · exact hfb ▸ hanti (Ioo_subset_Icc_self hb) ⟨by linarith [hb.1], h'⟩ h
  have hin : ∀ ξ ∈ Ioo a b, 0 < f ξ := fun ξ hξ => by
    rcases le_total ξ (a₀ + r) with h | h
    · exact hfa ▸ hmono (Ioo_subset_Icc_self ha) ⟨by linarith [ha.1, hξ.1], h⟩ hξ.1
    rcases le_total ξ (b₀ - r) with h' | h'
    · exact h2 ξ ⟨h, h'⟩
    · exact hfb ▸ hanti ⟨h', by linarith [hb.2, hξ.2]⟩ (Ioo_subset_Icc_self hb) hξ.2
  refine ⟨a, b, ⟨by linarith [ha.1], by linarith [ha.2]⟩,
    ⟨by linarith [hb.1], by linarith [hb.2]⟩, hc, fun ξ hξ => ⟨⟨fun h => ?_, hin ξ⟩,
      ⟨fun h => ?_, ?_⟩⟩, ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> by_contra! hle <;> rcases hle.eq_or_lt with e | e
    · rw [e, hfa] at h; exact lt_irrefl _ h
    · exact (hout ξ hξ (Or.inl e)).not_gt h
    · rw [← e, hfb] at h; exact lt_irrefl _ h
    · exact (hout ξ hξ (Or.inr e)).not_gt h
  · by_contra! hne
    rcases lt_or_gt_of_ne hne.1 with h' | h'
    · exact (hout ξ hξ (Or.inl h')).ne h
    rcases lt_or_gt_of_ne hne.2 with h'' | h''
    · exact (hin ξ ⟨h', h''⟩).ne' h
    · exact (hout ξ hξ (Or.inr h'')).ne h
  · rintro (rfl | rfl)
    exacts [hfa, hfb]
  · rw [(hd a (hI₁ (Ioo_subset_Icc_self ha))).deriv]
    exact h3 a (Ioo_subset_Icc_self ha)
  · rw [(hd b (hI₂ (Ioo_subset_Icc_self hb))).deriv]
    exact h4 b (Ioo_subset_Icc_self hb)

/-- An injective parametrisation of an interval about zero takes every small value, and its small
intervals are those of the parameter. -/
private theorem exists_params {w : ℝ → ℝ} (hc : ContinuousOn w (Ioo (-1) 1))
    (hi : InjOn w (Ioo (-1) 1)) (h0 : w 0 = 0) :
    ∃ η > 0, (∀ u, |u| ≤ η → ∃ τ ∈ Ioo (-1 : ℝ) 1, w τ = u) ∧
      ∀ α β, |α| ≤ η → |β| ≤ η → α < β → ∃ α' β', -1 < α' ∧ α' < β' ∧ β' < 1 ∧
        ∀ τ ∈ Ioo (-1 : ℝ) 1, (τ ∈ Ioo α' β' ↔ w τ ∈ Ioo α β) ∧
          (τ = α' ∨ τ = β' ↔ w τ = α ∨ w τ = β) := by
  set η := min |w (-(1 / 2))| |w (1 / 2)|
  have hne : ∀ x : ℝ, x ∈ Ioo (-1 : ℝ) 1 → x ≠ 0 → w x ≠ 0 := fun x hx hx0 h =>
    hx0 (hi hx ⟨by norm_num, by norm_num⟩ (h.trans h0.symm))
  have hl : (-(1 / 2) : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsub : uIcc (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := ordConnected_Ioo.uIcc_subset hl hr
  rcases hc.strictMonoOn_of_injOn_Ioo (by norm_num) hi with h | h
  all_goals
    have h1 := h hl ⟨by norm_num, by norm_num⟩ (show (-(1 / 2) : ℝ) < 0 by norm_num)
    have h2 := h ⟨by norm_num, by norm_num⟩ hr (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [h0] at h1 h2
    have hsurj : ∀ u, |u| ≤ η → ∃ τ ∈ Ioo (-1 : ℝ) 1, w τ = u := fun u hu => by
      obtain ⟨τ, hτ, e⟩ := intermediate_value_uIcc (hc.mono hsub) (show u ∈ uIcc _ _ from by
        obtain ⟨hu1, hu2⟩ := abs_le.1 (hu.trans (min_le_left _ _))
        obtain ⟨hu3, hu4⟩ := abs_le.1 (hu.trans (min_le_right _ _))
        rw [mem_uIcc]
        rcases abs_cases (w (-(1 / 2))) with ⟨e, -⟩ | ⟨e, -⟩ <;>
          rcases abs_cases (w (1 / 2)) with ⟨e', -⟩ | ⟨e', -⟩ <;>
          first
            | exact Or.inl ⟨by linarith, by linarith⟩
            | exact Or.inr ⟨by linarith, by linarith⟩)
      exact ⟨τ, hsub hτ, e⟩
    refine ⟨η, lt_min (abs_pos.2 (hne _ hl (by norm_num))) (abs_pos.2 (hne _ hr (by norm_num))),
      hsurj, fun α β hα hβ hαβ => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hsurj α hα
    obtain ⟨b, hb, rfl⟩ := hsurj β hβ
  · refine ⟨a, b, ha.1, (h.lt_iff_lt ha hb).1 hαβ, hb.2, fun τ hτ => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioo, h.lt_iff_lt ha hτ, h.lt_iff_lt hτ hb]
    · simp only [hi.eq_iff hτ ha, hi.eq_iff hτ hb]
  · refine ⟨b, a, hb.1, (h.lt_iff_gt ha hb).1 hαβ, ha.2, fun τ hτ => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioo, h.lt_iff_gt ha hτ, h.lt_iff_gt hτ hb, and_comm]
    · simp only [hi.eq_iff hτ ha, hi.eq_iff hτ hb, or_comm]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s s' : N → ℝ}
  {φ : N → ℂ} {G : SheetFlow o P.height s φ}

namespace StripFamily

variable (F : StripFamily G) {ε u : ℝ} {z : Fin G.size} {b : Bool}

/-- One at the first end, minus one at the other. -/
private def side (b : Bool) : ℝ := if b then 1 else -1

/-- The neighbourhood of an end of a strip. -/
private def zone (i : Fin G.size × Bool) : Set N :=
  (F.strip i.1).chart '' {p ∈ (F.strip i.1).chart.source | |p 0| < (F.strip i.1).width ∧
    |p 1 - F.graph i.1 i.2 0| < (F.strip i.1).margin ∧ |p 2| < (F.strip i.1).width}

/-- The first coordinate in a strip. -/
private def coord (i : Fin G.size × Bool) (x : N) : ℝ := (F.strip i.1).chart.symm x 0

/-- The excess of the model over an end. -/
private def endExcess (i : Fin G.size × Bool) (ε u : ℝ) : ℝ :=
  excess (F.graph i.1 i.2) (3 * StripModel.bound (F.strip i.1).first (F.strip i.1).second
    (F.strip i.1).margin) ε (u / ε)

/-- The slope of the height of the side across a graph. -/
private def endSlope (i : Fin G.size × Bool) (u : ℝ) : ℝ :=
  fderiv ℝ (fun p => P.height ((F.strip i.1).chart p)) (point u (F.graph i.1 i.2 u) 0)
    (point 0 1 0)

/-- The graphs are smooth. -/
private theorem contDiffAt_graph (hu : |u| ≤ (F.strip z).width) :
    ContDiffAt ℝ ∞ (F.graph z b) u := by
  obtain ⟨h1, h2, -⟩ := (F.isStrip z).graph u hu
  cases b
  exacts [h2, h1]

/-- The neighbourhoods of the ends are open. -/
private theorem isOpen_zone (i : Fin G.size × Bool) : IsOpen (F.zone i) := by
  have hc := fun j => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
  refine (F.strip i.1).chart.isOpen_image_of_subset_source ?_ fun p hp => hp.1
  exact (F.strip i.1).chart.open_source.inter ((isOpen_lt (hc 0).abs continuous_const).inter
    ((isOpen_lt ((hc 1).sub continuous_const).abs continuous_const).inter
      (isOpen_lt (hc 2).abs continuous_const)))

/-- They are in the targets of the charts. -/
private theorem zone_subset_target (i : Fin G.size × Bool) :
    F.zone i ⊆ (F.strip i.1).chart.target := by
  rintro _ ⟨p, hp, rfl⟩
  exact (F.strip i.1).chart.map_source hp.1

/-- The first coordinate is continuous. -/
private theorem continuousOn_coord (i : Fin G.size × Bool) :
    ContinuousOn (F.coord i) (F.zone i) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp_continuousOn
    (F.strip i.1).chart.continuousOn_symm).mono (F.zone_subset_target i)

/-- The neighbourhoods of distinct ends are disjoint. -/
private theorem pairwise_disjoint_zone : Pairwise (Disjoint on F.zone) := by
  rintro ⟨z, b⟩ ⟨z', b'⟩ hne
  refine disjoint_left.2 ?_
  rintro _ ⟨p, ⟨hps, hp0, hp1, hp2⟩, rfl⟩ ⟨q, ⟨hqs, hq0, hq1, hq2⟩, hqp⟩
  have hreg : ∀ {z : Fin G.size} {b : Bool} {p : E3}, |p 0| < (F.strip z).width →
      |p 1 - F.graph z b 0| < (F.strip z).margin → |p 2| < (F.strip z).width →
      (F.strip z).chart p ∈ (F.strip z).region := fun {z b p} h0 h1 h2 => by
    have S := F.isStrip z
    obtain ⟨-, -, hg1, hg2⟩ := F.graph_bounds z b (u := 0) (by simp [S.width_pos.le])
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    exact ⟨p, ⟨by linarith [S.width_pos], by linarith, by linarith, by linarith [S.width_pos]⟩,
      rfl⟩
  obtain rfl : z = z' := by
    by_contra h
    exact disjoint_left.1 (F.disjoint h) (hreg hp0 hp1 hp2) (hqp ▸ hreg hq0 hq1 hq2)
  obtain rfl : q = p := (F.strip z).chart.injOn hqs hps hqp
  have S := F.isStrip z
  have hbb : b ≠ b' := fun h => hne (by rw [h])
  obtain ⟨h1, h2⟩ := abs_lt.1 hp1
  obtain ⟨h3, h4⟩ := abs_lt.1 hq1
  obtain ⟨hm, hma, hmb⟩ := S.margin
  cases b <;> cases b' <;>
    simp only [graph, Bool.false_eq_true, if_false, if_true, S.graph_zero.1, S.graph_zero.2]
      at h1 h2 h3 h4 <;>
    first
      | exact hbb rfl
      | linarith [S.pos, S.neg]

/-- The points of the graphs are in the neighbourhoods. -/
private theorem entry_mem_zone (hu : |u| < (F.strip z).width) :
    F.entry z b u ∈ F.zone (z, b) := by
  have S := F.isStrip z
  refine ⟨_, ⟨F.point_graph_mem z b hu.le, by simpa using hu, ?_, by simp [S.width_pos]⟩, rfl⟩
  obtain ⟨-, -, ht, hb⟩ := S.graph u hu.le
  cases b <;> simpa [graph, S.graph_zero]

/-- The first coordinate of a point of a graph. -/
private theorem coord_entry (hu : |u| ≤ (F.strip z).width) :
    F.coord (z, b) (F.entry z b u) = u := by
  rw [coord, entry, (F.strip z).chart.left_inv (F.point_graph_mem z b hu), point_zero]

/-- The rim meets the neighbourhood of an end in the graph. -/
private theorem eq_entry {x : N} (hx : x ∈ F.zone (z, b)) (hxr : x ∈ P.rim φ) :
    |F.coord (z, b) x| < (F.strip z).width ∧ x = F.entry z b (F.coord (z, b) x) := by
  obtain ⟨p, ⟨hps, hp0, hp1, -⟩, rfl⟩ := hx
  have S := F.isStrip z
  have h2 : p 2 = 0 := (S.sheet_iff p hps hxr.1.ge).1 hxr.2
  have e : point (p 0) (p 1) 0 = p := by conv_rhs => rw [← point_eta p, h2]
  have hco : F.coord (z, b) ((F.strip z).chart p) = p 0 := by
    rw [coord, (F.strip z).chart.left_inv hps]
  obtain ⟨-, -, hg1, hg2⟩ := F.graph_bounds z b (u := 0) (by simp [S.width_pos.le])
  obtain ⟨h3, h4⟩ := abs_lt.1 hp1
  obtain ⟨hpos, hnn⟩ := S.height_iff (p 0) (p 1) hp0.le (by linarith) (by linarith)
  rw [e, hxr.1] at hpos hnn
  obtain ⟨hv1, hv2⟩ := hnn.1 le_rfl
  refine ⟨hco.symm ▸ hp0, ?_⟩
  rw [hco, entry]
  refine congrArg _ (e.symm.trans (congrArg (point (p 0) · 0) ?_))
  obtain ⟨-, -, ht, hb⟩ := S.graph (p 0) hp0.le
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  obtain ⟨hm, hma, hmb⟩ := S.margin
  have hends : p 1 = (F.strip z).bot (p 0) ∨ p 1 = (F.strip z).top (p 0) := by
    rcases hv1.lt_or_eq with h | h
    · exact Or.inr (le_antisymm hv2 (not_lt.1 fun h' => lt_irrefl _ (hpos.2 ⟨h, h'⟩)))
    · exact Or.inl h.symm
  cases b <;>
    simp only [graph, Bool.false_eq_true, if_false, if_true, S.graph_zero.1, S.graph_zero.2]
      at h3 h4 ⊢
  · exact hends.resolve_right fun h => by linarith [S.pos, S.neg]
  · exact hends.resolve_left fun h => by linarith [S.pos, S.neg]

/-- Off the middles of the strips the field on the rim is the old one. -/
private theorem field_eq_of_rim (hε : F.Fits ε) {x : N} (hx : x ∈ P.rim φ)
    (hoff : ∀ z b u, |u| ≤ 2 * ε → x ≠ F.entry z b u) : F.field ε x = G.field x := by
  refine (F.field_cases hε hx.1.ge hx.2).resolve_right ?_
  rintro ⟨z, u, v, rfl, hu, hv⟩
  have hu' : |u| ≤ (F.strip z).width := hε.abs_le_width z hu.le
  have S := F.isStrip z
  obtain ⟨hv1, hv2⟩ := F.mem_margins z hu' hv
  obtain ⟨hpos, -⟩ := S.height_iff u v hu' (by linarith [S.margin.1]) (by linarith [S.margin.1])
  rcases hv.1.lt_or_eq with h | h
  · rcases hv.2.lt_or_eq with h' | h'
    · exact (hpos.2 ⟨h, h'⟩).ne' hx.1
    · exact hoff z true u hu.le (by simp [entry, graph, h'])
  · exact hoff z false u hu.le (by simp [entry, graph, ← h])

/-- A function along a graph has the derivative in the coordinates along it. -/
private theorem hasDerivAt_comp_entry {g : N → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hu : |u| ≤ (F.strip z).width) :
    HasDerivAt (fun r => g (F.entry z b r)) (fderiv ℝ (fun p => g ((F.strip z).chart p))
      (point u (F.graph z b u) 0) (point 1 (deriv (F.graph z b) u) 0)) u := by
  have hd : HasDerivAt (fun r => point r (F.graph z b r) 0)
      (point 1 (deriv (F.graph z b) u) 0) u := by
    have hpi : HasDerivAt (fun r => ![r, F.graph z b r, 0])
        ![1, deriv (F.graph z b) u, 0] u := hasDerivAt_pi.2 fun i => by
      fin_cases i
      · exact hasDerivAt_id u
      · exact ((F.contDiffAt_graph hu).differentiableAt (by simp)).hasDerivAt
      · exact hasDerivAt_const u (0 : ℝ)
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt u hpi
  exact ((((F.isStrip z).toIsBranchChart.contDiffOn_comp hg).differentiableOn
    (by simp)).differentiableAt ((F.strip z).chart.open_source.mem_nhds
      (F.point_graph_mem z b hu))).hasFDerivAt.comp_hasDerivAt
        (f := fun r => point r (F.graph z b r) 0) u hd

/-- **The changed field along a graph** is the excess across it and the speed along it. -/
private theorem rateAlong_entry (hε : F.Fits ε) (hu : |u| ≤ (F.strip z).width) {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
    rateAlong (F.field ε) g (F.entry z b u) =
      ε * StripModel.speed (u / ε) * deriv (fun r => g (F.entry z b r)) u +
        F.endExcess (z, b) ε u * fderiv ℝ (fun p => g ((F.strip z).chart p))
          (point u (F.graph z b u) 0) (point 0 1 0) := by
  obtain ⟨-, -, hv1, hv2⟩ := F.graph_bounds z b hu
  have hmodel : F.model z ε u (F.graph z b u) =
      (ε * StripModel.speed (u / ε)) • point 1 (deriv (F.graph z b) u) 0 +
        F.endExcess (z, b) ε u • point 0 1 0 := by
    rw [model, endExcess, excess, mul_div_cancel₀ _ hε.1.ne']
    ext i
    fin_cases i <;> simp
    ring
  rw [entry, F.rateAlong_field hε z (by linarith [(F.isStrip z).width_pos]) hv1.le hv2.le hg,
    (F.hasDerivAt_comp_entry hg hu).deriv, hmodel, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]

/-- On the rim the height of the side is zero along the graphs. -/
private theorem deriv_height_entry (hu : |u| < (F.strip z).width) :
    deriv (fun r => P.height (F.entry z b r)) u = 0 := by
  have h : (fun r => P.height (F.entry z b r)) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (eventually_lt_nhds hu)] with r hr
    exact (F.entry_mem_rim z b hr.le).1
  rw [h.deriv_eq, deriv_const]

/-- Along a graph the rate of the height of the side is the slope times the excess. -/
private theorem rate_height_entry (hε : F.Fits ε) (hu : |u| < (F.strip z).width) :
    rateAlong (F.field ε) P.height (F.entry z b u) =
      F.endSlope (z, b) u * F.endExcess (z, b) ε u := by
  rw [F.rateAlong_entry hε hu.le P.isCompactSide.contMDiff, F.deriv_height_entry hu, mul_zero,
    zero_add, mul_comm, endSlope]

/-- The height of the side falls outwards. -/
private theorem side_mul_endSlope (hu : |u| ≤ (F.strip z).width) :
    side b * F.endSlope (z, b) u < 0 := by
  obtain ⟨h1, h2⟩ := (F.isStrip z).slope u hu
  cases b <;> simp [side, endSlope, graph, h1, h2]

/-- **The excess at an end for small widths.** -/
private theorem eventually_endExcess (i : Fin G.size × Bool) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ α β, α < β ∧ -(2 * ε) < α ∧ β < 2 * ε ∧
      (i.2 = true → -(3 * ε / 4) < α ∧ β < -(ε / 4)) ∧
      (i.2 = false → ε / 4 < α ∧ β < 3 * ε / 4) ∧
      0 < StripModel.speed (α / ε) ∧ StripModel.speed (β / ε) < 0 ∧
      ContinuousOn (F.endExcess i ε) (Icc (-(2 * ε)) (2 * ε)) ∧
      (∀ u, |u| ≤ 2 * ε → (0 < side i.2 * F.endExcess i ε u ↔ u ∈ Ioo α β) ∧
        (F.endExcess i ε u = 0 ↔ u = α ∨ u = β)) ∧
      0 < side i.2 * deriv (F.endExcess i ε) α ∧ side i.2 * deriv (F.endExcess i ε) β < 0 := by
  obtain ⟨z, b⟩ := i
  have S := F.isStrip z
  set M := 3 * StripModel.bound (F.strip z).first (F.strip z).second (F.strip z).margin
  have hM : (F.strip z).first < M ∧ -(F.strip z).second < M := by
    have h1 := le_max_left (F.strip z).first (-(F.strip z).second)
    have h2 := le_max_right (F.strip z).first (-(F.strip z).second)
    simp only [M, StripModel.bound]
    constructor <;> linarith [S.pos, S.neg, S.margin.1]
  have hsm : ∀ᶠ r in 𝓝 (0 : ℝ), |r| ≤ (F.strip z).width :=
    (continuous_abs.tendsto' 0 0 abs_zero).eventually (eventually_le_nhds S.width_pos)
  -- a positive factor carries the signs and derivatives from the scaled coordinate
  have hscale : ∀ (f : ℝ → ℝ) (ε c ξ : ℝ), 0 < c * deriv f ξ → 0 < ε →
      0 < c * deriv (fun u => f (u / ε)) (ξ * ε) := fun f ε c ξ h hε => by
    have hd : DifferentiableAt ℝ f ξ :=
      differentiableAt_of_deriv_ne_zero fun e => by simp [e] at h
    have h' := HasDerivAt.comp_of_eq (ξ * ε) hd.hasDerivAt ((hasDerivAt_id (ξ * ε)).div_const ε)
      (by simp [hε.ne'])
    rw [show (fun u => f (u / ε)) = f ∘ fun u => id u / ε from rfl, h'.deriv,
      mul_one_div, mul_div]
    exact div_pos h hε
  have hdiv : ∀ {u ε : ℝ}, 0 < ε → |u| ≤ 2 * ε → u / ε ∈ Icc (-2 : ℝ) 2 := fun {u ε} hε hu => by
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    exact ⟨by rw [le_div_iff₀ hε]; linarith, by rw [div_le_iff₀ hε]; linarith⟩
  cases b
  · -- the other end is the first one turned
    have hev := eventually_excess (g := fun x => -(F.strip z).bot (-x)) (M := M)
      (((continuous_neg.tendsto' 0 0 neg_zero).eventually hsm).mono fun r hr =>
        ((S.graph (-r) hr).2.1.comp r contDiff_neg.contDiffAt).neg)
      (by simp [S.graph_zero, S.neg]) (by simp [S.graph_zero, hM.2])
    filter_upwards [hev, self_mem_nhdsWithin] with ε ⟨a, b, ha, hb, hc, hpat, hda, hdb⟩ hε
    replace hε : 0 < ε := hε
    set f := excess (fun x => -(F.strip z).bot (-x)) M ε
    have hE : F.endExcess (z, false) ε = fun u => (fun ξ => -f (-ξ)) (u / ε) := funext fun u => by
      simp only [endExcess, graph, Bool.false_eq_true, if_false, f]
      exact excess_neg _ _ _ _
    have hder : ∀ x, deriv (fun ξ => -f (-ξ)) (-x) = deriv f x := fun x => by
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg, neg_neg]
    refine ⟨-b * ε, -a * ε, mul_lt_mul_of_pos_right (by linarith [ha.2, hb.1]) hε,
      by nlinarith [hb.2, hb.1], by nlinarith [ha.1, ha.2], by simp,
      fun _ => ⟨by nlinarith [hb.2], by nlinarith [ha.1]⟩, ?_, ?_, ?_, fun u hu => ?_, ?_, ?_⟩
    · rw [mul_div_cancel_right₀ _ hε.ne', StripModel.speed_neg,
        StripModel.speed_eq_self (abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩)]
      linarith [hb.2]
    · rw [mul_div_cancel_right₀ _ hε.ne',
        StripModel.speed_eq_sub (abs_le.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩)]
      linarith [ha.1, ha.2]
    · rw [hE]
      refine ContinuousOn.neg (hc.comp ((continuous_id.div_const ε).neg.continuousOn)
        fun u hu => ?_)
      have h := hdiv hε (abs_le.2 hu)
      exact ⟨by simpa using neg_le_neg h.2, by simpa using neg_le_neg h.1⟩
    · have h := hdiv hε hu
      obtain ⟨h1, h2⟩ := hpat (-(u / ε)) ⟨by linarith [h.2], by linarith [h.1]⟩
      simp only [hE, side, Bool.false_eq_true, if_false, neg_mul, one_mul, neg_neg, neg_eq_zero,
        h1, h2, mem_Ioo]
      refine ⟨?_, ?_⟩
      · rw [lt_neg, neg_lt, div_lt_iff₀ hε, lt_div_iff₀ hε, neg_mul, neg_mul, and_comm]
      · rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, div_eq_iff hε.ne', div_eq_iff hε.ne', neg_mul,
          neg_mul, or_comm]
    · rw [hE]
      exact hscale (fun ξ => -f (-ξ)) ε _ (-b) (by rw [hder]; simp [side, hdb]) hε
    · have := hscale (fun ξ => -f (-ξ)) ε (-side false) (-a) (by rw [hder]; simp [side, hda]) hε
      rw [hE]
      linarith [this]
  · have hev := eventually_excess (g := (F.strip z).top) (M := M)
      (hsm.mono fun r hr => (S.graph r hr).1) (by simp [S.graph_zero, S.pos])
      (by simp [S.graph_zero, hM.1])
    filter_upwards [hev, self_mem_nhdsWithin] with ε ⟨a, b, ha, hb, hc, hpat, hda, hdb⟩ hε
    replace hε : 0 < ε := hε
    set f := excess (F.strip z).top M ε
    have hE : F.endExcess (z, true) ε = fun u => f (u / ε) := funext fun u => by
      simp [endExcess, graph, f, M]
    refine ⟨a * ε, b * ε, mul_lt_mul_of_pos_right (by linarith [ha.2, hb.1]) hε,
      by nlinarith [ha.1], by nlinarith [hb.2], fun _ => ⟨by nlinarith [ha.1], by nlinarith [hb.2]⟩,
      by simp, ?_, ?_, ?_, fun u hu => ?_, ?_, ?_⟩
    · rw [mul_div_cancel_right₀ _ hε.ne', ← neg_neg a, StripModel.speed_neg,
        StripModel.speed_eq_sub (abs_le.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩)]
      linarith [ha.1, ha.2]
    · rw [mul_div_cancel_right₀ _ hε.ne',
        StripModel.speed_eq_self (abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩)]
      linarith [hb.2]
    · rw [hE]
      exact hc.comp (continuous_id.div_const ε).continuousOn fun u hu => hdiv hε (abs_le.2 hu)
    · obtain ⟨h1, h2⟩ := hpat (u / ε) (hdiv hε hu)
      simp only [hE, side, if_true, one_mul, h1, h2, mem_Ioo, lt_div_iff₀ hε, div_lt_iff₀ hε,
        div_eq_iff hε.ne']
      simp
    · rw [hE]
      exact hscale f ε _ _ (by simp [side, hda]) hε
    · have := hscale f ε (-side true) b (by simp [side, hdb]) hε
      rw [hE]
      linarith [this]

variable [T2Space N]

omit [T2Space N] in
/-- A sign that crosses the rim changes with non-zero speed along the graphs. -/
private theorem deriv_comp_entry_ne_zero (hφ : P.IsSheet φ) (hs : P.IsCrossingSign φ s')
    (hu : |u| < (F.strip z).width) (h0 : s' (F.entry z b u) = 0) :
    deriv (fun r => s' (F.entry z b r)) u ≠ 0 := by
  set Φ := (F.strip z).chart
  set p := point u (F.graph z b u) 0
  set v := point 1 (deriv (F.graph z b) u) 0
  have S := F.isStrip z
  have hp : p ∈ Φ.source := F.point_graph_mem z b hu.le
  have hd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      DifferentiableAt ℝ (fun q => g (Φ q)) p := fun {g} hg =>
    ((S.toIsBranchChart.contDiffOn_comp hg).differentiableOn (by simp)).differentiableAt
      (Φ.open_source.mem_nhds hp)
  have hh := P.isCompactSide.contMDiff
  have hJ0 : deriv (fun r => (φ (F.entry z b r)).im) u = 0 := by
    have h : (fun r => (φ (F.entry z b r)).im) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (eventually_lt_nhds hu)] with r hr
      simp [(F.entry_mem_rim z b hr.le).2]
    rw [h.deriv_eq, deriv_const]
  intro hzero
  set T : N → ℝ × ℝ × ℝ := fun y => (P.height y, s' y, (φ y).im)
  set L : E3 →L[ℝ] ℝ × ℝ × ℝ := fderiv ℝ (fun q => T (Φ q)) p
  have hL : L v = 0 := by
    have a₁ := (F.hasDerivAt_comp_entry hh hu.le (b := b)).deriv.symm.trans
      (F.deriv_height_entry hu)
    have a₂ := (F.hasDerivAt_comp_entry hs.contMDiff hu.le (b := b)).deriv.symm.trans hzero
    have a₃ := (F.hasDerivAt_comp_entry hφ.contMDiff_im hu.le (b := b)).deriv.symm.trans hJ0
    simp only [L, T, (hd hh).fderiv_prodMk ((hd hs.contMDiff).prodMk (hd hφ.contMDiff_im)),
      (hd hs.contMDiff).fderiv_prodMk (hd hφ.contMDiff_im), ContinuousLinearMap.prod_apply]
    exact Prod.ext a₁ (Prod.ext a₂ a₃)
  have hmd : Φ.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨S.toIsBranchChart.contMDiffOn.mdifferentiableOn (by simp),
      (contMDiffOn_of_mem_maximalAtlas S.mem_atlas).mdifferentiableOn (by simp)⟩
  have hsur : Surjective L := by
    have he : mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (T ∘ Φ) p =
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) T (Φ p)).comp (mfderiv (𝓡 3) (𝓡 3) Φ p) :=
      mfderiv_comp p ((hh.prodMk_space (hs.contMDiff.prodMk_space hφ.contMDiff_im)
        (Φ p)).mdifferentiableAt (by simp)) (hmd.mdifferentiableAt hp)
    rw [mfderiv_eq_fderiv] at he
    intro y
    obtain ⟨w, hw⟩ := hs.crossing _ (F.entry_mem_rim z b hu.le) h0 y
    obtain ⟨w', rfl⟩ := hmd.mfderiv_surjective hp w
    exact ⟨w', (DFunLike.congr_fun he w').trans hw⟩
  have hinj : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (L : E3 →ₗ[ℝ] ℝ × ℝ × ℝ))
      (by simp)).2 hsur
  simpa [v] using congrArg (fun q : E3 => q 0) (hinj (hL.trans (map_zero L).symm))

omit [T2Space N] in
/-- Where the sign on a graph turns from negative to positive it increases, where back it
decreases. -/
private theorem deriv_comp_entry_sign (hφ : P.IsSheet φ) (hs : P.IsCrossingSign φ s')
    (hu : |u| < (F.strip z).width) {c : ℝ} (hc : c = 1 ∨ c = -1) {β : ℝ} (hβ : 0 < c * (β - u))
    (h0 : s' (F.entry z b u) = 0)
    (hpos : ∀ r, 0 < c * (r - u) → c * r < c * β → 0 < s' (F.entry z b r)) :
    0 < c * deriv (fun r => s' (F.entry z b r)) u := by
  set ψ := fun r => s' (F.entry z b r)
  refine lt_of_le_of_ne ?_ (Ne.symm (mul_ne_zero (by rcases hc with rfl | rfl <;> norm_num)
    (F.deriv_comp_entry_ne_zero hφ hs hu h0)))
  have ht := (F.hasDerivAt_comp_entry hs.contMDiff hu.le (b := b)).differentiableAt.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at ht
  have hne : ∀ᶠ r in 𝓝[≠] u, c * r < c * β := nhdsWithin_le_nhds
    ((continuous_const.mul continuous_id).continuousAt.eventually (eventually_lt_nhds
      (show c * id u < c * β by simp only [id]; linarith)))
  rcases hc with rfl | rfl
  · refine ge_of_tendsto ((ht.mono_left (nhdsGT_le_nhdsNE u)).const_mul 1) ?_
    filter_upwards [nhdsGT_le_nhdsNE u hne, self_mem_nhdsWithin] with r hr hru
    rw [slope_def_field, one_mul, h0, sub_zero]
    exact div_nonneg (hpos r (by linarith [mem_Ioi.1 hru]) hr).le (by linarith [mem_Ioi.1 hru])
  · refine ge_of_tendsto ((ht.mono_left (nhdsLT_le_nhdsNE u)).const_mul (-1)) ?_
    filter_upwards [nhdsLT_le_nhdsNE u hne, self_mem_nhdsWithin] with r hr hru
    rw [slope_def_field, h0, sub_zero, neg_one_mul, ← div_neg]
    exact div_nonneg (hpos r (by linarith [mem_Iio.1 hru]) hr).le (by linarith [mem_Iio.1 hru])

omit [T2Space N] in
/-- **At a zero of the sign on a graph** the field crosses the rim in proportion to the sign,
nearby with a continuous factor, and raises the sign. -/
private theorem exists_factor_entry (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s') (hε : F.Fits ε)
    (hu : |u| < 2 * ε) (h0 : s' (F.entry z b u) = 0) (hE0 : F.endExcess (z, b) ε u = 0)
    (hEc : ContinuousOn (F.endExcess (z, b) ε) (Icc (-(2 * ε)) (2 * ε)))
    (hspeed : 0 < StripModel.speed (u / ε) * deriv (fun r => s' (F.entry z b r)) u)
    (hm : 0 < -(F.endSlope (z, b) u) * deriv (F.endExcess (z, b) ε) u /
      deriv (fun r => s' (F.entry z b r)) u) :
    0 < rateAlong (F.field ε) s' (F.entry z b u) ∧
      ∃ U ∈ 𝓝 (F.entry z b u), ∃ k : N → ℝ, ContinuousOn k U ∧ ∀ y ∈ U, y ∈ P.rim φ →
        0 < k y ∧ rateAlong (F.field ε) P.height y = -(k y * s' y) := by
  set ψ := fun r => s' (F.entry z b r)
  set E := F.endExcess (z, b) ε
  set Φ := (F.strip z).chart
  have hw : 2 * ε < (F.strip z).width := by linarith [hε.1, hε.2 z]
  have huw : |u| < (F.strip z).width := hu.trans hw
  refine ⟨?_, ?_⟩
  · rw [F.rateAlong_entry hε huw.le hs, show F.endExcess (z, b) ε u = 0 from hE0, zero_mul,
      add_zero, mul_assoc]
    exact mul_pos hε.1 hspeed
  set J := Ioo (-(2 * ε)) (2 * ε)
  have hJw : ∀ r ∈ J, |r| ≤ (F.strip z).width := fun r hr =>
    (abs_lt.2 hr).le.trans hw.le
  have huJ : u ∈ J := abs_lt.1 hu
  have hEd : DifferentiableAt ℝ E u := differentiableAt_of_deriv_ne_zero fun e => by
    simp [e] at hm
  have hA : ContinuousOn (fun r => -(F.endSlope (z, b) r) * dslope E u r) J := by
    refine ContinuousOn.mul ?_ ((continuousOn_dslope (isOpen_Ioo.mem_nhds huJ)).2
      ⟨hEc.mono Ioo_subset_Icc_self, hEd⟩)
    refine ((((F.isStrip z).toIsBranchChart.contDiffOn_comp
      P.isCompactSide.contMDiff).continuousOn_fderiv_of_isOpen Φ.open_source
        (by simp)).comp (fun r hr => ?_) fun r hr => F.point_graph_mem z b (hJw r hr)).clm_apply
          continuousOn_const |>.neg
    have hc : Continuous fun q : ℝ × ℝ => point q.1 q.2 0 :=
      (contDiff_point (n := ∞) contDiff_fst contDiff_snd contDiff_const).continuous
    exact (hc.continuousAt.comp (continuousAt_id.prodMk
      (F.continuousAt_graph z b (hJw r hr)))).continuousWithinAt
  have hB : ContinuousOn (dslope ψ u) J := (continuousOn_dslope (isOpen_Ioo.mem_nhds huJ)).2
    ⟨fun r hr => (F.hasDerivAt_comp_entry hs (hJw r hr)).continuousAt.continuousWithinAt,
      (F.hasDerivAt_comp_entry hs huw.le).differentiableAt⟩
  set K := fun r => -(F.endSlope (z, b) r) * dslope E u r / dslope ψ u r
  have hd : dslope ψ u u ≠ 0 := by
    rw [dslope_same]
    exact right_ne_zero_of_mul hspeed.ne'
  set J₁ := J ∩ dslope ψ u ⁻¹' {0}ᶜ
  have hJ₁ : IsOpen J₁ := hB.isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
  have hK : ContinuousOn K J₁ :=
    (hA.mono inter_subset_left).div (hB.mono inter_subset_left) fun r hr => hr.2
  set J₂ := J₁ ∩ K ⁻¹' Ioi 0
  have hJ₂ : IsOpen J₂ := hK.isOpen_inter_preimage hJ₁ isOpen_Ioi
  refine ⟨F.zone (z, b) ∩ F.coord (z, b) ⁻¹' J₂,
    ((F.continuousOn_coord _).isOpen_inter_preimage (F.isOpen_zone _) hJ₂).mem_nhds
      ⟨F.entry_mem_zone huw, ?_⟩, fun y => K (F.coord (z, b) y),
    hK.comp ((F.continuousOn_coord _).mono inter_subset_left) fun y hy => hy.2.1,
    fun y hy hyr => ?_⟩
  · rw [mem_preimage, F.coord_entry huw.le]
    refine ⟨⟨huJ, hd⟩, ?_⟩
    show 0 < K u
    simpa only [K, dslope_same] using hm
  · obtain ⟨hr, e⟩ := F.eq_entry hy.1 hyr
    obtain ⟨⟨-, hne⟩, hpos⟩ := hy.2
    set r := F.coord (z, b) y
    refine ⟨hpos, ?_⟩
    have hrate : rateAlong (F.field ε) P.height y = F.endSlope (z, b) r * E r :=
      (congrArg _ e).trans (F.rate_height_entry hε hr)
    have h1 : E r = (r - u) * dslope E u r := by
      have h := sub_smul_dslope E u r
      rw [smul_eq_mul, show E u = 0 from hE0, sub_zero] at h
      exact h.symm
    have h2 : s' y = (r - u) * dslope ψ u r := by
      have h := sub_smul_dslope ψ u r
      rw [smul_eq_mul, show ψ u = 0 from h0, sub_zero] at h
      exact (congrArg s' e).trans h.symm
    have hne' : dslope ψ u r ≠ 0 := hne
    rw [hrate, h1, h2]
    show _ = -(K r * _)
    simp only [K]
    field_simp

variable [CompactSpace N]

/-- **The notched sign.** For some small width that fits a finger move puts one notch next to each
end of each strip; the changed field crosses the rim in proportion to the new sign and raises it
at its zeros there, and the new sign still crosses every circle. -/
theorem exists_notchedSign (hφ : P.IsSheet φ) (hs : P.IsCrossingSign φ s)
    (hall : ∀ x ∈ P.rim φ, ∃ y ∈ connectedComponentIn (P.rim φ) x, s y = 0)
    {Q : ℝ → Prop} (hQ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Q ε) :
    ∃ ε, Q ε ∧ F.Fits ε ∧ ∃ s', P.IsFingerMove φ univ s s' ∧
      (∀ x ∈ P.rim φ, ∃ y ∈ connectedComponentIn (P.rim φ) x, s' y = 0) ∧
      (∃ c : N → ℝ, Continuous c ∧ ∀ x, P.height x = 0 → φ x = 1 →
        0 < c x ∧ rateAlong (F.field ε) P.height x = -(c x * s' x)) ∧
      (∀ x, P.height x = 0 → φ x = 1 → s' x = 0 → 0 < rateAlong (F.field ε) s' x) ∧
      (∀ z, ∃ α β, -(3 * ε / 4) < α ∧ α < β ∧ β < -(ε / 4) ∧ ∀ u, |u| ≤ 2 * ε →
        (0 < s' ((F.strip z).chart (point u ((F.strip z).top u) 0)) ↔ u ∈ Ioo α β) ∧
        (s' ((F.strip z).chart (point u ((F.strip z).top u) 0)) = 0 ↔ u = α ∨ u = β)) ∧
      ∀ z, ∃ α β, ε / 4 < α ∧ α < β ∧ β < 3 * ε / 4 ∧ ∀ u, |u| ≤ 2 * ε →
        (0 < s' ((F.strip z).chart (point u ((F.strip z).bot u) 0)) ↔ u ∈ Ioo α β) ∧
        (s' ((F.strip z).chart (point u ((F.strip z).bot u) 0)) = 0 ↔ u = α ∨ u = β) := by
  classical
  set q : Fin G.size × Bool → N := fun i => F.entry i.1 i.2 0
  have h0 : ∀ z, |(0 : ℝ)| < (F.strip z).width := fun z => by simp [(F.isStrip z).width_pos]
  obtain ⟨O, ρ, hOρ, hnotch⟩ := hφ.exists_notches
    (fun i => F.entry_mem_rim i.1 i.2 (h0 i.1).le)
    (fun i => (F.isOpen_zone i).mem_nhds (F.entry_mem_zone (h0 i.1)))
    F.pairwise_disjoint_zone (q := q)
  have hρO : ∀ i, ∀ τ ∈ Ioo (-1 : ℝ) 1, ρ i τ ∈ O i ∩ P.rim φ := fun i τ hτ =>
    (hOρ i).2.2.2.2.2.2 ▸ mem_image_of_mem _ hτ
  have hρeq : ∀ i, ∀ τ ∈ Ioo (-1 : ℝ) 1,
      |F.coord i (ρ i τ)| < (F.strip i.1).width ∧
        ρ i τ = F.entry i.1 i.2 (F.coord i (ρ i τ)) := fun i τ hτ =>
    F.eq_entry ((hOρ i).2.2.1 (hρO i τ hτ).1) (hρO i τ hτ).2
  have hneg : ∀ {z b u}, |u| ≤ (F.strip z).width → s (F.entry z b u) < 0 := fun {z b u} hu =>
    ((F.isStrip z).graph_rim u hu _ (by cases b <;> simp [graph])).2.2
  have hfree : ∀ i, ∀ x ∈ O i ∩ P.rim φ, s x ≠ 0 := fun i x hx => by
    obtain ⟨h1, h2⟩ := F.eq_entry ((hOρ i).2.2.1 hx.1) hx.2
    exact h2 ▸ (hneg h1.le).ne
  choose η hη hsurj hpar using fun i => exists_params
    (w := fun τ => F.coord i (ρ i τ))
    ((F.continuousOn_coord i).comp (hOρ i).2.2.2.2.1 fun τ hτ => (hOρ i).2.2.1 (hρO i τ hτ).1)
    (fun τ hτ τ' hτ' e => (hOρ i).2.2.2.1 hτ hτ' (by
      rw [(hρeq i τ hτ).2, (hρeq i τ' hτ').2]
      exact congrArg _ e))
    (show F.coord i (ρ i 0) = 0 by
      rw [(hOρ i).2.2.2.2.2.1]
      exact F.coord_entry (h0 i.1).le)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, 2 * ε ≤ η i := eventually_all.2 fun i => by
    filter_upwards [Ioo_mem_nhdsGT (half_pos (hη i))] with ε hε
    linarith [hε.2]
  obtain ⟨ε, hQε, hε, hex, hεη⟩ := (hQ.and (F.eventually_fits.and
    ((eventually_all.2 F.eventually_endExcess).and hsmall))).exists
  choose α β hαβ hα hβ hpt hpb hSα hSβ hEc hpat hdα hdβ using hex
  have hαi : ∀ i, |α i| < 2 * ε := fun i => abs_lt.2 ⟨hα i, by linarith [hαβ i, hβ i]⟩
  have hβi : ∀ i, |β i| < 2 * ε := fun i => abs_lt.2 ⟨by linarith [hαβ i, hα i], hβ i⟩
  choose α' β' hα' hαβ' hβ' hτ using fun i =>
    hpar i (α i) (β i) ((hαi i).le.trans (hεη i)) ((hβi i).le.trans (hεη i)) (hαβ i)
  obtain ⟨s', hmove, hs', hall'⟩ := hnotch s hs hall hfree α' β' fun i => ⟨hα' i, hαβ' i, hβ' i⟩
  have hsame : ∀ x ∈ P.rim φ, (∀ i, x ∉ O i) → s' =ᶠ[𝓝 x] s := fun x hx h =>
    hmove.eventuallyEq x hx (by simpa using h)
  -- the new sign on the graphs
  have hnew : ∀ {z b u}, |u| < (F.strip z).width →
      (0 < s' (F.entry z b u) ↔ u ∈ Ioo (α (z, b)) (β (z, b))) ∧
        (s' (F.entry z b u) = 0 ↔ u = α (z, b) ∨ u = β (z, b)) := fun {z b u} hu => by
    have hrim := F.entry_mem_rim z b hu.le
    by_cases hO : F.entry z b u ∈ O (z, b)
    · obtain ⟨τ, hτm, e⟩ : F.entry z b u ∈ ρ (z, b) '' Ioo (-1) 1 :=
        (hOρ (z, b)).2.2.2.2.2.2.symm ▸ ⟨hO, hrim⟩
      obtain ⟨h1, h2⟩ := hτ (z, b) τ hτm
      simp only [e, F.coord_entry hu.le] at h1 h2
      obtain ⟨h3, h4⟩ := hs' (z, b) τ hτm
      rw [e] at h3 h4
      have hq0 : s (q (z, b)) < 0 := hneg (h0 z).le
      exact ⟨(iff_of_eq (by simp [mul_neg_iff, hq0, hq0.not_gt])).trans (h3.trans h1),
        h4.trans h2⟩
    · have he : s' (F.entry z b u) = s (F.entry z b u) := by
        refine (hsame _ hrim fun j hj => hO ?_).self_of_nhds
        obtain rfl : j = (z, b) := by
          by_contra hne
          exact disjoint_left.1 (F.pairwise_disjoint_zone hne) ((hOρ j).2.2.1 hj)
            (F.entry_mem_zone hu)
        exact hj
      have hout : ¬ u ∈ Icc (α (z, b)) (β (z, b)) := fun h => hO (by
        obtain ⟨τ, hτm, e⟩ := hsurj (z, b) u ((abs_le.2 ⟨by linarith [h.1, hα (z, b)],
          by linarith [h.2, hβ (z, b)]⟩).trans (hεη (z, b)))
        rw [← e, ← (hρeq (z, b) τ hτm).2]
        exact (hρO (z, b) τ hτm).1)
      rw [he]
      refine ⟨iff_of_false (hneg hu.le).not_gt fun h => hout (Ioo_subset_Icc_self h),
        iff_of_false (hneg hu.le).ne ?_⟩
      rintro (rfl | rfl)
      exacts [hout (left_mem_Icc.2 (hαβ (z, b)).le), hout (right_mem_Icc.2 (hαβ (z, b)).le)]
  have hsC : P.IsCrossingSign φ s' := hmove.isCrossingSign
  have hwid : ∀ z, 2 * ε < (F.strip z).width := fun z => by linarith [hε.1, hε.2 z]
  obtain ⟨c₀, hc₀, hrate⟩ := G.rate_rim
  -- off the middles of the strips the rate is the old one
  have hold : ∀ x ∈ P.rim φ, (∀ z b u, |u| ≤ 2 * ε → x ≠ F.entry z b u) →
      0 < c₀ x ∧ rateAlong (F.field ε) P.height x = -(c₀ x * s x) := fun x hx h => by
    rw [rateAlong, F.field_eq_of_rim hε hx h]
    exact hrate x hx.1 hx.2
  have hne : ∀ x ∈ P.rim φ, s' x ≠ 0 → rateAlong (F.field ε) P.height x * s' x < 0 := by
    intro x hx h
    by_cases hwin : ∀ z b u, |u| ≤ 2 * ε → x ≠ F.entry z b u
    · obtain ⟨hc, hr⟩ := hold x hx hwin
      have hss : 0 < s x * s' x := by
        by_cases hz : ∃ i, x ∈ F.zone i
        · obtain ⟨⟨z, b⟩, hz⟩ := hz
          obtain ⟨hu, e⟩ := F.eq_entry hz hx
          set u := F.coord (z, b) x
          have hu2 : ¬ u ∈ Ioo (α (z, b)) (β (z, b)) := fun h' => hwin z b u
            (abs_le.2 ⟨by linarith [h'.1, hα (z, b)], by linarith [h'.2, hβ (z, b)]⟩) e
          rw [e] at h ⊢
          exact mul_pos_of_neg_of_neg (hneg hu.le)
            (lt_of_le_of_ne (not_lt.1 fun h' => hu2 ((hnew hu).1.1 h')) h)
        · push Not at hz
          have e := (hsame x hx fun i hi => hz i ((hOρ i).2.2.1 hi)).self_of_nhds
          rw [← e]
          exact mul_self_pos.2 h
      rw [hr, neg_mul, neg_lt_zero, mul_assoc]
      exact mul_pos hc hss
    · push Not at hwin
      obtain ⟨z, b, u, hu, rfl⟩ := hwin
      have huw := hu.trans_lt (hwid z)
      obtain ⟨h1, h2⟩ := hpat (z, b) u hu
      obtain ⟨h3, h4⟩ := hnew huw (b := b)
      have hE : F.endExcess (z, b) ε u ≠ 0 := fun e => h (h4.2 (h2.1 e))
      have hsgn : 0 < side b * F.endExcess (z, b) ε u * s' (F.entry z b u) := by
        rcases lt_or_gt_of_ne h with hlt | hgt
        · refine mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 fun h' => hlt.not_gt
            (h3.2 (h1.1 h'))) (mul_ne_zero ?_ hE)) hlt
          cases b <;> simp [side]
        · exact mul_pos (h1.2 (h3.1 hgt)) hgt
      rw [F.rate_height_entry hε huw]
      have hsl := F.side_mul_endSlope huw.le (b := b)
      have hside : side b * side b = 1 := by cases b <;> simp [side]
      calc F.endSlope (z, b) u * F.endExcess (z, b) ε u * s' (F.entry z b u)
          = side b * F.endSlope (z, b) u *
              (side b * F.endExcess (z, b) ε u * s' (F.entry z b u)) := by
            linear_combination -(F.endSlope (z, b) u * F.endExcess (z, b) ε u *
              s' (F.entry z b u)) * hside
        _ < 0 := mul_neg_of_neg_of_pos hsl hsgn
  -- the zeros on the graphs
  have hzero : ∀ z b u, u = α (z, b) ∨ u = β (z, b) →
      0 < rateAlong (F.field ε) s' (F.entry z b u) ∧
        ∃ U ∈ 𝓝 (F.entry z b u), ∃ k : N → ℝ, ContinuousOn k U ∧ ∀ y ∈ U, y ∈ P.rim φ →
          0 < k y ∧ rateAlong (F.field ε) P.height y = -(k y * s' y) := fun z b u hu => by
    have hu2 : |u| < 2 * ε := by rcases hu with rfl | rfl <;> [exact hαi _; exact hβi _]
    have huw := hu2.trans (hwid z)
    have hz := (hnew huw (b := b)).2.2 hu
    have hE := (hpat (z, b) u hu2.le).2.2 hu
    have hab := hαβ (z, b)
    have hpos : ∀ r, r ∈ Ioo (α (z, b)) (β (z, b)) → 0 < s' (F.entry z b r) := fun r hr =>
      (hnew ((abs_le.2 ⟨by linarith [hr.1, hα (z, b)], by linarith [hr.2, hβ (z, b)]⟩ :
        |r| ≤ 2 * ε).trans_lt (hwid z))).1.2 hr
    obtain ⟨c, hc, hcu, hSc, hdc⟩ : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
        0 < c * deriv (fun r => s' (F.entry z b r)) u ∧ 0 < c * StripModel.speed (u / ε) ∧
          0 < c * (side b * deriv (F.endExcess (z, b) ε) u) := by
      rcases hu with rfl | rfl
      · exact ⟨1, Or.inl rfl, F.deriv_comp_entry_sign hφ hsC huw (Or.inl rfl)
          (β := β (z, b)) (by linarith) hz fun r h1 h2 => hpos r ⟨by linarith, by linarith⟩,
          by simpa using hSα (z, b), by simpa using hdα (z, b)⟩
      · exact ⟨-1, Or.inr rfl, F.deriv_comp_entry_sign hφ hsC huw (Or.inr rfl)
          (β := α (z, b)) (by linarith) hz fun r h1 h2 => hpos r ⟨by linarith, by linarith⟩,
          by simpa using hSβ (z, b), by simpa using hdβ (z, b)⟩
    have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
    refine F.exists_factor_entry hsC.contMDiff hε hu2 hz hE (hEc (z, b)) ?_ ?_
    · have h := mul_pos hcu hSc
      linear_combination h + (StripModel.speed (u / ε) *
        deriv (fun r => s' (F.entry z b r)) u) * hc2
    · have hside : side b * side b = 1 := by cases b <;> simp [side]
      have h := div_pos (mul_pos (neg_pos.2 (F.side_mul_endSlope huw.le (b := b))) hdc) hcu
      have hψ : deriv (fun r => s' (F.entry z b r)) u ≠ 0 := right_ne_zero_of_mul hcu.ne'
      have hc0 : c ≠ 0 := left_ne_zero_of_mul hcu.ne'
      refine h.trans_eq ?_
      field_simp
      linear_combination -(F.endSlope (z, b) u * deriv (F.endExcess (z, b) ε) u) * hside
  have hmid : IsClosed (⋃ i : Fin G.size × Bool,
      F.entry i.1 i.2 '' Icc (-(2 * ε)) (2 * ε)) :=
    isClosed_iUnion_of_finite fun i => (isCompact_Icc.image_of_continuousOn fun r hr =>
      (F.continuousAt_entry i.1 i.2 ((abs_le.2 hr).trans
        (hwid i.1).le)).continuousWithinAt).isClosed
  -- the other zeros
  have hfar : ∀ x ∈ P.rim φ, (∀ i, x ∉ F.zone i) →
      ∃ U ∈ 𝓝 x, ∀ y ∈ U, s' =ᶠ[𝓝 y] s ∧
        (y ∈ P.rim φ → ∀ z b u, |u| ≤ 2 * ε → y ≠ F.entry z b u) := fun x hx hz => by
    refine ⟨_, Filter.inter_mem ((hsame x hx fun i hi => hz i ((hOρ i).2.2.1 hi)
      ).eventuallyEq_nhds) (hmid.isOpen_compl.mem_nhds fun h => ?_), fun y hy => ⟨hy.1,
        fun _ z b u hu e => hy.2 (mem_iUnion.2 ⟨(z, b), u, abs_le.1 hu, e.symm⟩)⟩⟩
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 h
    exact hz i (F.entry_mem_zone ((abs_le.2 hu).trans_lt (hwid i.1)))
  obtain ⟨c, hc⟩ : ∃ c : C(N, ℝ), ∀ x,
      c x ∈ {k : ℝ | x ∈ P.rim φ → 0 < k ∧ rateAlong (F.field ε) P.height x = -(k * s' x)} := by
    refine exists_continuous_forall_mem_convex_of_local (fun x => ?_) fun x => ?_
    · intro k hk l hl a b ha hb hab hx
      obtain ⟨hk1, hk2⟩ := hk hx
      obtain ⟨hl1, hl2⟩ := hl hx
      exact ⟨convex_Ioi (0 : ℝ) hk1 hl1 ha hb hab, by
        rw [smul_eq_mul, smul_eq_mul]
        linear_combination a * hk2 + b * hl2 - rateAlong (F.field ε) P.height x * hab⟩
    by_cases hx : x ∈ P.rim φ
    swap
    · refine ⟨(P.rim φ)ᶜ, ((isClosed_eq P.isCompactSide.contMDiff.continuous
        continuous_const).inter (isClosed_eq hφ.contMDiff.continuous
          continuous_const)).isOpen_compl.mem_nhds hx, fun _ => 1, continuousOn_const,
        fun y hy h => absurd h hy⟩
    by_cases h : s' x = 0
    · by_cases hz : ∃ i, x ∈ F.zone i
      · obtain ⟨⟨z, b⟩, hz⟩ := hz
        obtain ⟨hu, e⟩ := F.eq_entry hz hx
        rw [e] at h ⊢
        obtain ⟨-, U, hU, k, hk, hkU⟩ := hzero z b _ ((hnew hu).2.1 h)
        exact ⟨U, hU, k, hk, hkU⟩
      · push Not at hz
        obtain ⟨U, hU, hUs⟩ := hfar x hx hz
        refine ⟨U, hU, c₀, hc₀.continuousOn, fun y hy hyr => ?_⟩
        rw [(hUs y hy).1.self_of_nhds]
        exact hold y hyr ((hUs y hy).2 hyr)
    · refine ⟨{y | s' y ≠ 0}, (isOpen_ne_fun hsC.contMDiff.continuous
        continuous_const).mem_nhds h, fun y => -(rateAlong (F.field ε) P.height y) / s' y,
        (contMDiff_rateAlong P.isCompactSide.contMDiff
          (F.contMDiff_field hε)).continuous.neg.continuousOn.div
            hsC.contMDiff.continuous.continuousOn fun y hy => hy, fun y hy hyr => ⟨?_, ?_⟩⟩
      · show 0 < -(rateAlong (F.field ε) P.height y) / s' y
        rw [show -(rateAlong (F.field ε) P.height y) / s' y =
          -(rateAlong (F.field ε) P.height y * s' y) / (s' y) ^ 2 by field_simp]
        exact div_pos (neg_pos.2 (hne y hyr hy)) (pow_two_pos_of_ne_zero hy)
      · show _ = -(-(rateAlong (F.field ε) P.height y) / s' y * s' y)
        rw [div_mul_cancel₀ _ hy, neg_neg]
  refine ⟨ε, hQε, hε, s', hmove.mono (subset_univ _), hall', ⟨c, c.continuous,
    fun x hx0 hx1 => hc x ⟨hx0, hx1⟩⟩, fun x hx0 hx1 h => ?_, fun z => ?_, fun z => ?_⟩
  · by_cases hz : ∃ i, x ∈ F.zone i
    · obtain ⟨⟨z, b⟩, hz⟩ := hz
      obtain ⟨hu, e⟩ := F.eq_entry hz ⟨hx0, hx1⟩
      rw [e] at h ⊢
      exact (hzero z b _ ((hnew hu).2.1 h)).1
    · push Not at hz
      obtain ⟨U, hU, hUs⟩ := hfar x ⟨hx0, hx1⟩ hz
      obtain ⟨he, hoff⟩ := hUs x (mem_of_mem_nhds hU)
      rw [rateAlong, F.field_eq_of_rim hε ⟨hx0, hx1⟩ (hoff ⟨hx0, hx1⟩), he.mfderiv_eq]
      exact G.rate_sign x hx0 hx1 (he.self_of_nhds ▸ h)
  · exact ⟨α (z, true), β (z, true), (hpt (z, true) rfl).1, hαβ _, (hpt (z, true) rfl).2,
      fun u hu => hnew (b := true) (hu.trans_lt (hwid z))⟩
  · exact ⟨α (z, false), β (z, false), (hpb (z, false) rfl).1, hαβ _, (hpb (z, false) rfl).2,
      fun u hu => hnew (b := false) (hu.trans_lt (hwid z))⟩

end StripFamily

end Canon.Sutured.SheetFlow
