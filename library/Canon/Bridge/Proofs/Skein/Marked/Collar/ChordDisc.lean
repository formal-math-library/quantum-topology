/-
The disc between an arc in the closed upper half plane and the segment between its ends.
-/
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The disc under an arc in the upper half plane

An arc in the closed upper half plane that meets the real line exactly in its two ends bounds,
together with the segment between them, a disc in the half plane.

## Main definitions

* `Skein.MarkedBridge.IsChordDisc u F`: `F` parametrises the disc under the arc `u`.

## Main results

* `Skein.MarkedBridge.exists_isChordDisc`: the disc exists.
* `Skein.MarkedBridge.IsChordDisc.not_interlaced`: an arc from below the first one to outside
  meets it.
* `Skein.MarkedBridge.IsChordDisc.disjoint_translate`: translates of the disc are disjoint if
  those of the arc and of the segment are.
-/

noncomputable section

open Set Metric Complex Canon Topology

namespace Skein.MarkedBridge

/-- The segment of the real line between two numbers, in the plane. -/
def realSegment (a b : ℝ) : Set ℂ := Complex.ofReal '' Icc a b

/-- A preconnected set that avoids the frontier of an open set and meets it lies in it. -/
lemma subset_of_disjoint_frontier {X : Type*} [TopologicalSpace X] {Ω H : Set X} (hΩ : IsOpen Ω)
    (hH : IsPreconnected H) (hd : ∀ z ∈ H, z ∉ frontier Ω) (hne : (H ∩ Ω).Nonempty) : H ⊆ Ω :=
  hH.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure)
    (fun z hz => or_iff_not_imp_left.2 fun h hc => hd z hz (hΩ.frontier_eq ▸ ⟨hc, h⟩)) hne

/-- An open bounded set with frontier in a closed half plane lies in the open half plane. -/
lemma im_pos_of_frontier {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ∀ z ∈ frontier Ω, 0 ≤ z.im) : Ω ⊆ {z | 0 < z.im} := by
  have hsub : Ω ⊆ {z | 0 ≤ z.im} := fun z hz => by
    by_contra h
    have hzlt : z.im < 0 := not_le.1 h
    have hH : {w : ℂ | w.im < 0} ⊆ Ω := subset_of_disjoint_frontier hΩ
      (convex_halfSpace_im_lt 0).isPreconnected (fun w hw hwf => (hf w hwf).not_gt hw)
      ⟨z, hzlt, hz⟩
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have hmem : (⟨|R| + 1, -1⟩ : ℂ) ∈ Ω := hH (show (-1 : ℝ) < 0 by norm_num)
    have := (abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 (hR hmem))
    simp only [abs_of_nonneg (show (0 : ℝ) ≤ |R| + 1 by positivity)] at this
    linarith [le_abs_self R]
  exact (hΩ.subset_interior_iff.2 hsub).trans (interior_setOfPred_le_im 0).subset

/-- An open bounded set with frontier below a horizontal line lies below it. -/
lemma im_lt_of_frontier {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {c : ℝ}
    (hf : ∀ z ∈ frontier Ω, z.im ≤ c) : Ω ⊆ {z | z.im < c} := by
  have hsub : Ω ⊆ {z | z.im ≤ c} := fun z hz => by
    by_contra h
    have hzlt : c < z.im := not_le.1 h
    have hH : {w : ℂ | c < w.im} ⊆ Ω := subset_of_disjoint_frontier hΩ
      (convex_halfSpace_im_gt c).isPreconnected (fun w hw hwf => (hf w hwf).not_gt hw)
      ⟨z, hzlt, hz⟩
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have hmem : (⟨|R| + 1, c + 1⟩ : ℂ) ∈ Ω := hH (show c < c + 1 by linarith)
    have := (abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 (hR hmem))
    simp only [abs_of_nonneg (show (0 : ℝ) ≤ |R| + 1 by positivity)] at this
    linarith [le_abs_self R]
  exact (hΩ.subset_interior_iff.2 hsub).trans (interior_setOfPred_im_le c).subset

/-- The map `F` parametrises by the closed unit disc the disc under the arc `u`: the upper half
of the circle runs along the arc, the lower one along the segment between its ends. -/
structure IsChordDisc (u : ℝ → ℂ) (F : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn F (closedBall 0 1)
  injOn : InjOn F (closedBall 0 1)
  upper : F '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = u '' Icc 0 1
  lower : F '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} = realSegment (u 0).re (u 1).re
  isOpen_interior : IsOpen (F '' ball 0 1)
  isBounded_interior : Bornology.IsBounded (F '' ball 0 1)
  isPreconnected_compl : IsPreconnected (F '' ball 0 1)ᶜ
  frontier_eq : frontier (F '' ball 0 1) = u '' Icc 0 1 ∪ realSegment (u 0).re (u 1).re

/-- **The disc under an arc.** An arc in the closed upper half plane that meets the real line
exactly in its ends, the first one to the left, bounds a disc with the segment between them. -/
theorem exists_isChordDisc {u : ℝ → ℂ} (hc : ContinuousOn u (Icc 0 1))
    (hi : InjOn u (Icc 0 1)) (h0 : (u 0).im = 0) (h1 : (u 1).im = 0)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (u t).im) (hlt : (u 0).re < (u 1).re) :
    ∃ F, IsChordDisc u F := by
  set a := (u 0).re
  set b := (u 1).re
  have hu0 : u 0 = (a : ℂ) := Complex.ext rfl h0
  have hu1 : u 1 = (b : ℂ) := Complex.ext rfl h1
  set B : ℝ → ℂ := fun s => ((b + s * (a - b) : ℝ) : ℂ) with hB
  have e₁ : u 1 = B 0 := by simp [hB, hu1]
  have e₂ : B 1 = u 0 := by simp [hB, hu0]
  have hBc : Continuous B := by simp only [hB]; fun_prop
  have hBi : InjOn B (Icc 0 1) := fun s _ t _ e => by
    simp only [hB, ofReal_inj, add_right_inj] at e
    exact mul_right_cancel₀ (sub_ne_zero.2 hlt.ne) e
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, B s ≠ u t := by
    intro s hs t ht e
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp only [hB, hu0, ofReal_inj] at e
      nlinarith [mul_lt_mul_of_pos_right hs.2 (sub_pos.2 hlt)]
    rcases ht.2.eq_or_lt with rfl | ht1
    · simp only [hB, hu1, ofReal_inj, add_eq_left, mul_eq_zero, sub_eq_zero] at e
      exact e.elim hs.1.ne' hlt.ne
    · have := hpos t ⟨ht0, ht1⟩
      rw [← e] at this
      simp [hB] at this
  have hBim : B '' Icc 0 1 = realSegment a b := by
    rw [realSegment, show B = Complex.ofReal ∘ fun s => b + s * (a - b) from rfl, image_comp]
    congr 1
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨s, hs, rfl⟩
      constructor <;> nlinarith [hs.1, hs.2]
    · refine ⟨(b - x) / (b - a), ⟨div_nonneg (by linarith [hx.2]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hx.1])⟩, ?_⟩
      have hne : b - a ≠ 0 := sub_ne_zero.2 hlt.ne'
      field_simp
      ring
  obtain ⟨F, hFc, hFi, hFγ, hFo, hFb, hFf⟩ := exists_jordan_disc_param
    (continuous_joinCurve e₁ e₂ hc hBc.continuousOn) (injective_joinCurve e₁ e₂ hi hBi hd)
  rw [range_joinCurve e₁ e₂, hBim] at hFf
  have hexp : ∀ x ∈ Icc (0 : ℝ) 2, F (Circle.exp (Real.pi * x)) = joinArcs u B x := fun x hx =>
    (hFγ _).trans (joinCurve_exp e₁ e₂ hx)
  have him : ∀ x : ℝ, (Circle.exp (Real.pi * x) : ℂ).im = Real.sin (Real.pi * x) := fun x => by
    rw [Circle.coe_exp, exp_ofReal_mul_I_im]
  have hsign : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (Real.pi * x) := fun x hx =>
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.1])
      (by nlinarith [Real.pi_pos, hx.2])
  have hupper : F '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = u '' Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hz, hzi⟩, rfl⟩
      obtain ⟨x, hx, hxe⟩ := exists_exp_pi_mul_eq ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
      have hxe' : (Circle.exp (Real.pi * x) : ℂ) = z := congrArg Subtype.val hxe
      rw [← hxe', hexp x ⟨hx.1, hx.2.le⟩]
      by_cases h : x ≤ 1
      · exact ⟨x, ⟨hx.1, h⟩, by simp [joinArcs, h]⟩
      · rw [← hxe', him] at hzi
        have hn := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * (x - 1))
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hx.2])
        rw [mul_sub, mul_one, Real.sin_sub_pi] at hn
        linarith
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, ⟨Circle.norm_coe _, by rw [him]; exact hsign s hs⟩,
        (hexp s ⟨hs.1, by linarith [hs.2]⟩).trans (by simp [joinArcs, hs.2])⟩
  have hlower : F '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} = realSegment a b := by
    rw [← hBim]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hz, hzi⟩, rfl⟩
      obtain ⟨x, hx, hxe⟩ := exists_exp_pi_mul_eq ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
      have hxe' : (Circle.exp (Real.pi * x) : ℂ) = z := congrArg Subtype.val hxe
      rw [← hxe', hexp x ⟨hx.1, hx.2.le⟩]
      rcases le_or_gt 1 x with h | h
      · exact ⟨x - 1, ⟨by linarith, by linarith [hx.2]⟩, by
          rw [← joinArcs_one_add e₁ (show 0 ≤ x - 1 by linarith), add_sub_cancel]⟩
      rcases hx.1.eq_or_lt with rfl | h0x
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, e₂.trans (by simp [joinArcs])⟩
      · rw [← hxe', him] at hzi
        linarith [Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * x) (by positivity)
          (by nlinarith [Real.pi_pos])]
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨_, ⟨Circle.norm_coe _, ?_⟩, (hexp (1 + s) ⟨by linarith [hs.1],
        by linarith [hs.2]⟩).trans (joinArcs_one_add e₁ hs.1)⟩
      rw [him, show Real.pi * (1 + s) = Real.pi * s + Real.pi by ring, Real.sin_add_pi]
      linarith [hsign s hs]
  refine ⟨F, hFc, hFi, hupper, hlower, hFo, hFb, ?_, hFf⟩
  have hcont := continuous_joinCurve e₁ e₂ hc hBc.continuousOn
  have hfr : frontier (F '' ball 0 1) = range (joinCurve u B) := by
    rw [hFf, range_joinCurve e₁ e₂, hBim]
  have hdisj : ∀ z ∈ F '' ball 0 1, z ∉ range (joinCurve u B) := by
    rintro _ ⟨w, hw, rfl⟩ ⟨z, hz⟩
    have := hFi (ball_subset_closedBall hw) (mem_closedBall_zero_iff.2 (Circle.norm_coe z).le)
      (hz.symm.trans (hFγ z).symm)
    rw [this, mem_ball_zero_iff, Circle.norm_coe] at hw
    exact lt_irrefl _ hw
  have hpre : IsPreconnected (F '' ball 0 1) :=
    (convex_ball _ _).isPreconnected.image _ (hFc.mono ball_subset_closedBall)
  set w := F 0
  have hw : w ∈ F '' ball 0 1 := ⟨0, by simp, rfl⟩
  rw [(hpre.subset_connectedComponentIn hw hdisj).antisymm
    (subset_of_disjoint_frontier hFo isPreconnected_connectedComponentIn
      (fun z hz hzf => connectedComponentIn_subset _ _ hz (hfr ▸ hzf))
      ⟨w, mem_connectedComponentIn (hdisj w hw), hw⟩)]
  exact isPreconnected_compl_connectedComponentIn_compl_range hcont w

namespace IsChordDisc

variable {u : ℝ → ℂ} {F : ℂ → ℂ}

/-- The whole closed disc is the closure of its interior. -/
lemma image_closedBall (h : IsChordDisc u F) :
    F '' closedBall 0 1 = closure (F '' ball 0 1) := by
  refine Subset.antisymm ?_ (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image_of_continuousOn h.continuousOn).isClosed)
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact ContinuousOn.image_closure (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact h.continuousOn)

/-- The closed disc is the interior, the arc and the segment. -/
lemma mem_image_closedBall_iff (h : IsChordDisc u F) {z : ℂ} :
    z ∈ F '' closedBall 0 1 ↔
      z ∈ F '' ball 0 1 ∨ z ∈ u '' Icc 0 1 ∨ z ∈ realSegment (u 0).re (u 1).re := by
  rw [h.image_closedBall, closure_eq_self_union_frontier, h.frontier_eq]
  simp only [mem_union]

/-- The interior of the disc lies in the open half plane. -/
lemma im_pos (h : IsChordDisc u F) (hu : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (u t).im) :
    F '' ball 0 1 ⊆ {z | 0 < z.im} :=
  im_pos_of_frontier h.isOpen_interior h.isBounded_interior fun z hz => by
    rw [h.frontier_eq] at hz
    rcases hz with ⟨t, ht, rfl⟩ | ⟨x, -, rfl⟩
    exacts [hu t ht, by simp]

/-- The interior of the disc lies below every horizontal line above the arc. -/
lemma im_lt (h : IsChordDisc u F) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, (u t).im ≤ c) : F '' ball 0 1 ⊆ {z | z.im < c} :=
  im_lt_of_frontier h.isOpen_interior h.isBounded_interior fun z hz => by
    rw [h.frontier_eq] at hz
    rcases hz with ⟨t, ht, rfl⟩ | ⟨x, -, rfl⟩
    exacts [hu t ht, by simpa using hc]

/-- Near an inner point of the segment the half plane lies in the disc. -/
lemma exists_ball_subset (h : IsChordDisc u F) (hc : ContinuousOn u (Icc 0 1))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (u t).im)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (u t).im) {x : ℝ} (hx : x ∈ Ioo (u 0).re (u 1).re) :
    ∃ ε > 0, ball (x : ℂ) ε ∩ {z | 0 < z.im} ⊆ F '' ball 0 1 ∧
      ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) ε → y ∈ Ioo (u 0).re (u 1).re := by
  have hxu : (x : ℂ) ∉ u '' Icc 0 1 := by
    rintro ⟨t, ht, e⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact hx.1.ne (by simp [e])
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact hx.2.ne (by simp [e])
    · simpa [e] using hpos t ⟨ht0, ht1⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (isCompact_Icc.image_of_continuousOn hc).isClosed.isOpen_compl _ hxu
  set ε := min δ (min (x - (u 0).re) ((u 1).re - x))
  have hε : 0 < ε := lt_min hδ (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
  refine ⟨ε, hε, subset_of_disjoint_frontier h.isOpen_interior
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected ?_ ?_, fun y hy => ?_⟩
  · rintro z ⟨hz, hzi⟩ hzf
    rw [h.frontier_eq] at hzf
    rcases hzf with hzf | ⟨y, -, rfl⟩
    · exact hball (ball_subset_ball (min_le_left _ _) hz) hzf
    · simp at hzi
  · have hxc : (x : ℂ) ∈ closure (F '' ball 0 1) :=
      frontier_subset_closure (h.frontier_eq ▸ .inr ⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩)
    obtain ⟨z, hz, hzΩ⟩ := mem_closure_iff.1 hxc _ isOpen_ball (mem_ball_self hε)
    exact ⟨z, ⟨hz, h.im_pos hu hzΩ⟩, hzΩ⟩
  · rw [mem_ball, Complex.dist_of_im_eq (by simp), ofReal_re, ofReal_re, Real.dist_eq,
      abs_lt] at hy
    have h₁ : ε ≤ x - (u 0).re := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ : ε ≤ (u 1).re - x := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- The disc without the arc is open in the closed half plane. -/
lemma exists_isOpen_inter_eq (h : IsChordDisc u F) (hc : ContinuousOn u (Icc 0 1))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (u t).im)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (u t).im) :
    ∃ U : Set ℂ, IsOpen U ∧
      U ∩ {z | 0 ≤ z.im} = F '' ball 0 1 ∪ Complex.ofReal '' Ioo (u 0).re (u 1).re := by
  choose ε hε hεΩ hεI using fun x : Ioo (u 0).re (u 1).re => h.exists_ball_subset hc hu hpos x.2
  refine ⟨F '' ball 0 1 ∪ ⋃ x : Ioo (u 0).re (u 1).re, ball ((x : ℝ) : ℂ) (ε x),
    h.isOpen_interior.union (isOpen_iUnion fun _ => isOpen_ball), ?_⟩
  ext z
  constructor
  · rintro ⟨hz | hz, hzi⟩
    · exact .inl hz
    obtain ⟨x, hx⟩ := mem_iUnion.1 hz
    rcases (show (0 : ℝ) ≤ z.im from hzi).eq_or_lt with he | hlt
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← he])
      rw [hzr] at hx
      exact .inr ⟨z.re, hεI x _ hx, hzr.symm⟩
    · exact .inl (hεΩ x ⟨hx, hlt⟩)
  · rintro (hz | ⟨x, hx, rfl⟩)
    · exact ⟨.inl hz, show 0 ≤ z.im from le_of_lt (h.im_pos hu hz)⟩
    · exact ⟨.inr (mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hε _)⟩), by simp⟩

/-- An arc from an inner point of the segment to a point of the line outside it, otherwise in
the open half plane, meets the first arc. -/
theorem not_interlaced (h : IsChordDisc u F) (hc : ContinuousOn u (Icc 0 1))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (u t).im)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (u t).im) {v : ℝ → ℂ} (hv : ContinuousOn v (Icc 0 1))
    (hv0 : v 0 ∈ Complex.ofReal '' Ioo (u 0).re (u 1).re) (hv1i : (v 1).im = 0)
    (hv1 : v 1 ∉ realSegment (u 0).re (u 1).re) (hvpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (v t).im) :
    ∃ t ∈ Icc (0 : ℝ) 1, v t ∈ u '' Icc 0 1 := by
  by_contra hne
  push Not at hne
  obtain ⟨x, hx, hxv⟩ := hv0
  obtain ⟨ε, hε, hεΩ, -⟩ := h.exists_ball_subset hc hu hpos hx
  have hsub : v '' Ioo 0 1 ⊆ F '' ball 0 1 := by
    refine subset_of_disjoint_frontier h.isOpen_interior
      (isPreconnected_Ioo.image _ (hv.mono Ioo_subset_Icc_self)) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩ hf
      rw [h.frontier_eq] at hf
      rcases hf with hf | ⟨y, -, hy⟩
      · exact hne t (Ioo_subset_Icc_self ht) hf
      · simpa [← hy] using hvpos t ht
    · have : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
      have hev : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] (0 : ℝ), v t ∈ ball (x : ℂ) ε :=
        ((hv 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).eventually_mem
          (isOpen_ball.mem_nhds (hxv ▸ mem_ball_self hε))
      obtain ⟨t, htb, ht⟩ := (hev.and self_mem_nhdsWithin).exists
      exact ⟨v t, mem_image_of_mem _ ht, hεΩ ⟨htb, hvpos t ht⟩⟩
  have h1 : v 1 ∈ closure (F '' ball 0 1) := closure_mono hsub <| by
    refine ContinuousWithinAt.mem_closure_image
      ((hv 1 (right_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self) ?_
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  rw [closure_eq_self_union_frontier, h.frontier_eq] at h1
  rcases h1 with h1 | h1 | h1
  · exact (h.im_pos hu h1).ne' hv1i
  · exact hne 1 (right_mem_Icc.2 zero_le_one) h1
  · exact hv1 h1

/-- A translate of the closed disc along the line is disjoint from it if those of the arc and of
the segment are. -/
theorem disjoint_translate (h : IsChordDisc u F)
    (h0 : (u 0).im = 0) (hle : (u 0).re ≤ (u 1).re) (hu : ContinuousOn u (Icc 0 1))
    {v : ℂ} (hv : v ≠ 0)
    (hd : ∀ z ∈ u '' Icc 0 1 ∪ realSegment (u 0).re (u 1).re,
      z + v ∉ u '' Icc 0 1 ∪ realSegment (u 0).re (u 1).re) :
    ∀ z ∈ F '' closedBall 0 1, z + v ∉ F '' closedBall 0 1 := by
  rw [h.image_closedBall]
  refine disjoint_closure_add h.isOpen_interior h.isBounded_interior
    ((convex_ball _ _).isPreconnected.image _ (h.continuousOn.mono ball_subset_closedBall))
    h.isPreconnected_compl ?_ hv (by rwa [h.frontier_eq])
  rw [h.frontier_eq]
  refine IsConnected.union ⟨u 0, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), ?_⟩
    ((isConnected_Icc zero_le_one).image _ hu)
    ((isConnected_Icc hle).image _ continuous_ofReal.continuousOn)
  exact ⟨(u 0).re, left_mem_Icc.2 hle, Complex.ext rfl (by simp [h0])⟩

end IsChordDisc

end Skein.MarkedBridge
