/-
A glued rectangle is a region of the glued diagram.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Rectangle

/-!
# The region of two rectangles joined by the neck

The glued coordinates fill an open disc off both families.  Its closure lies in the closures of
the two rectangles outside the discs of radius `1/2` and in the closed strip of the neck between
the two curves, so off the families it is closed: it is a whole region.

## Main results

* `BorderedFloer.Gluing.exists_glued_rectangle`: the region.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3

noncomputable section

namespace BorderedFloer.Gluing

variable {k : ℕ} {W : PointedMatchedCircle k} {H₁ : AnalyticBorderedDiagram W.reverse}
  {H₂ : AnalyticBorderedDiagram W}

/-- The curve of an end in the middle of the neck is in the lower family. -/
theorem neckPoint_mem_lower (q : Fin (4 * k)) {r : ℝ} (hr : r ∈ Icc (1 / 8 : ℝ) (1 / 2)) :
    neckPoint H₁ H₂ q r ∈ circleSet (lowerCircle H₁ H₂) :=
  mem_iUnion.2 ⟨.inr (W.reverse.matching q), (range_gluedArcCircle H₁ H₂ _).symm ▸
    (Or.inr ⟨q, rfl, r, hr, rfl⟩ : neckPoint H₁ H₂ q r ∈ gluedArc H₁ H₂ _)⟩

/-- **Two rectangles at the punctures and the neck between them are one region** of the glued
diagram, an open disc whose points outside the two discs are those of the rectangles. -/
theorem exists_glued_rectangle {q q' : Fin (4 * k)} (hq : q'.val = q.val + 1)
    {R₁ : Set H₁.Surface} {R₂ : Set H₂.Surface} (hr₁ : IsEndRectangle H₁ q q' R₁)
    (hr₂ : IsEndRectangle H₂ q'.rev q.rev R₂) {x₁ : H₁.Surface} {x₂ : H₂.Surface}
    (hx₁ : R₁ = connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ x₁)
    (hx₂ : R₂ = connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ x₂) :
    ∃ G : Set (GluedSurface H₁ H₂),
      (∀ p ∈ G, connectedComponentIn
        (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ p = G) ∧
      Nonempty (G ≃ₜ ball (0 : ℂ) 1) ∧
      (∀ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), (left H₁ H₂ x ∈ G ↔ x ∈ R₁)) ∧
      ∀ y ∉ H₂.endChart.symm '' ball 0 (1 / 2), (right H₁ H₂ y ∈ G ↔ y ∈ R₂) := by
  obtain ⟨h₁, hc₁, hi₁, hR₁, e₁⟩ := hr₁
  obtain ⟨h₂, hc₂, hi₂, hR₂, e₂⟩ := hr₂
  set O := (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ with hO
  set F := stripMap H₁ H₂ q q' h₁ h₂
  set D : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (1 / 16) 1 with hD
  have hF : ContinuousOn F D := continuousOn_stripMap e₁ e₂ hc₁ hc₂
  have hhom := nonempty_homeomorph_rectangle one_pos
    (by norm_num : (1 / 16 : ℝ) < 1) hF (injOn_stripMap e₁ e₂ hq hi₁ hi₂)
  set G := F '' D
  obtain ⟨hleft, hright⟩ := mem_image_stripMap_iff e₁ e₂ hR₁ hR₂
  have hGsub : G ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact stripMap_notMem e₁ e₂ hq hR₁ hR₂ (hx₁ ▸ connectedComponentIn_subset _ _)
      (hx₂ ▸ connectedComponentIn_subset _ _) hp
  have hGpre : IsPreconnected G :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hF
  -- the closure of the strip off the families
  set A := left H₁ H₂ '' (closure R₁ ∩ (H₁.endChart.symm '' ball 0 (1 / 2))ᶜ)
  set C := right H₁ H₂ '' (closure R₂ ∩ (H₂.endChart.symm '' ball 0 (1 / 2))ᶜ)
  set K := (fun p : ℝ × ℝ => neckAt H₁ H₂ p.2 (stripAngle H₁ H₂ q q' p.1 p.2)) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc (1 / 8 : ℝ) (1 / 2))
  have hdisc : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z),
      IsOpen (H.endChart.symm '' ball 0 (1 / 2)) := fun H =>
    H.endChart.isOpen_image_symm_of_subset_target isOpen_ball (by
      rw [H.endChart_spec.2.2.1]; exact ball_subset_ball (by norm_num))
  have hclosed : IsClosed (A ∪ K ∪ C) := by
    refine ((IsCompact.union (IsCompact.union ?_ ?_) ?_)).isClosed
    · exact (isClosed_closure.inter (hdisc H₁).isClosed_compl).isCompact.image_of_continuousOn
        ((left H₁ H₂).continuousOn.mono fun x hx => mem_piece H₁ H₂ hx.2)
    · refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        ((left H₁ H₂).continuousOn.comp (H₁.endChart.continuousOn_symm.comp ?_ fun p hp => ?_)
          fun p hp => neckAt_mem H₁ H₂ ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
      · exact (((Complex.continuous_ofReal.comp continuous_snd).mul
          ((Complex.continuous_ofReal.comp (((continuous_const.sub continuous_fst).mul
            ((contDiff_neckAngle H₁ H₂ q).continuous.comp continuous_snd)).add
            (continuous_fst.mul ((contDiff_neckAngle H₁ H₂ q').continuous.comp
              continuous_snd)))).mul continuous_const).cexp)).continuousOn
      · exact mem_endChart_target H₁ ((norm_neckAt (by linarith [hp.2.1])).trans_lt
          (by linarith [hp.2.2]))
    · exact (isClosed_closure.inter (hdisc H₂).isClosed_compl).isCompact.image_of_continuousOn
        ((right H₁ H₂).continuousOn.mono fun x hx => mem_piece' H₁ H₂ hx.2)
  have hcl : closure G ⊆ A ∪ K ∪ C := by
    refine closure_minimal ?_ hclosed
    rintro _ ⟨⟨s, ρ⟩, ⟨hs, hρ⟩, rfl⟩
    rcases le_or_gt (1 / 2 : ℝ) ρ with h | h
    · obtain ⟨ha, hb⟩ := e₁ s hs ρ ⟨by linarith, hρ.2⟩
      exact .inl (.inl ⟨h₁ (s, ρ),
        ⟨subset_closure (hR₁ ▸ ⟨(s, ρ), ⟨hs, by linarith, hρ.2⟩, rfl⟩),
          notMem_of_polar H₁ ha hb ⟨h, hρ.2⟩⟩,
        (stripMap_eq_left e₁ hs ⟨by linarith, hρ.2⟩).symm⟩)
    rcases le_or_gt ρ (1 / 8) with h' | h'
    · obtain ⟨h1, h2⟩ := second_param hs hρ
      obtain ⟨ha, hb⟩ := e₂ _ h1 _ h2
      exact .inr ⟨h₂ (1 - s, 1 / (16 * ρ)),
        ⟨subset_closure (hR₂ ▸ ⟨_, ⟨h1, h2⟩, rfl⟩), notMem_of_polar H₂ ha hb
          ⟨by rw [le_div_iff₀ (by linarith [hρ.1])]; linarith, h2.2⟩⟩,
        (stripMap_eq_right e₂ hs ⟨hρ.1, by linarith⟩).symm⟩
    exact .inl (.inr ⟨(s, ρ), ⟨⟨hs.1.le, hs.2.le⟩, h'.le, h.le⟩,
      (stripMap_eq_neck ⟨by linarith, by linarith⟩).symm⟩)
  have hrel : closure G ∩ O ⊆ G := by
    rintro p ⟨hp, hpO⟩
    rcases hcl hp with (⟨x, ⟨hxR, hxd⟩, rfl⟩ | ⟨⟨s, ρ⟩, ⟨hs, hρ⟩, rfl⟩) | ⟨y, ⟨hyR, hyd⟩, rfl⟩
    · refine (hleft x hxd).2 ?_
      have hoff : x ∉ H₁.alphaSet ∪ H₁.betaSet := fun h => hpO (h.imp
        (left_mem_lower_iff H₁ H₂ hxd).2 (left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ hxd)).2)
      exact hx₁ ▸ mem_region_of_mem_closure H₁ hoff (hx₁ ▸ hxR)
    · simp only at hs hρ
      rcases hs.1.eq_or_lt with h0 | h0
      · refine absurd (.inl ?_) hpO
        have he : stripAngle H₁ H₂ q q' s ρ = neckAngle H₁ H₂ q ρ := by
          simp [stripAngle, ← h0]
        simp only [he]
        exact neckPoint_mem_lower q hρ
      rcases hs.2.eq_or_lt with h1 | h1
      · refine absurd (.inl ?_) hpO
        have he : stripAngle H₁ H₂ q q' s ρ = neckAngle H₁ H₂ q' ρ := by
          simp [stripAngle, h1]
        simp only [he]
        exact neckPoint_mem_lower q' hρ
      exact ⟨(s, ρ), ⟨⟨h0, h1⟩, by linarith [hρ.1], by linarith [hρ.2]⟩,
        stripMap_eq_neck ⟨by linarith [hρ.1], by linarith [hρ.2]⟩⟩
    · refine (hright y hyd).2 ?_
      have hoff : y ∉ H₂.alphaSet ∪ H₂.betaSet := fun h => hpO (h.imp
        (right_mem_lower_iff H₁ H₂ hyd).2 (right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ hyd)).2)
      exact hx₂ ▸ mem_region_of_mem_closure H₂ hoff (hx₂ ▸ hyR)
  refine ⟨G, fun p hp => ?_, hhom.2, hleft, hright⟩
  refine subset_antisymm ?_ (hGpre.subset_connectedComponentIn hp hGsub)
  exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hhom.1
    ⟨p, mem_connectedComponentIn (hGsub hp), hp⟩ fun z hz =>
      hrel ⟨hz.1, connectedComponentIn_subset _ _ hz.2⟩

end BorderedFloer.Gluing
