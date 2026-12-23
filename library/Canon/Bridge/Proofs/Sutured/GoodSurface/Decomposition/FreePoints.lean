/-
Freeing points of a frontier of the annuli from the band.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.Picture
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.PlaneMoves

/-!
# Freeing points from the band

The band may run along the frontier of the annuli from the points where its curves end there, but
not along a whole component of it off the curves.  Sliding along the frontier frees any finite set
of its points.

## Main results

* `Sutured.GoodSurface.Picture.exists_free`
-/

open Set Function Topology Filter

noncomputable section

namespace Sutured.GoodSurface

/-- Horizontal translation of the axis of the plane inside a compact set, keeping heights. -/
theorem exists_axisMove (a b : ℝ) :
    ∃ (r : ℝ × ℝ ≃ₜ ℝ × ℝ) (C : Set (ℝ × ℝ)), IsCompact C ∧ (∀ x ∉ C, r x = x) ∧
      (∀ x, (r x).2 = x.2) ∧ r (a, 0) = (b, 0) := by
  let w : ℝ → ℝ := fun u => max 0 (1 - |u|)
  have hw : Continuous w := continuous_const.max (continuous_const.sub continuous_abs)
  have hw01 : ∀ u, w u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (abs_nonneg u))⟩
  obtain ⟨Φ, hout, hfst, -, hΦ⟩ := exists_lineMove (a := fun _ => a) (b := fun _ => a + 1)
    (a' := fun u => a + w u * (b - a)) (b' := fun u => a + w u * (b - a) + 1)
    continuous_const continuous_const (continuous_const.add (hw.mul continuous_const))
    ((continuous_const.add (hw.mul continuous_const)).add continuous_const)
    (fun _ => lt_add_one a) (fun _ => lt_add_one _) (I := Icc (-1) 1)
    (R := |a| + |b| + 2) (fun u => by
      obtain ⟨h0, h1⟩ := hw01 u
      have ha := abs_le.1 (le_refl |a|)
      have hb := abs_le.1 (le_refl |b|)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [abs_nonneg a, abs_nonneg b])
    (fun u hu => by
      have h : w u = 0 := max_eq_left (sub_nonpos.2 (not_le.1 fun h => hu (abs_le.1 h)).le)
      simp [h])
  let σ : ℝ × ℝ ≃ₜ ℝ × ℝ := Homeomorph.prodComm ℝ ℝ
  refine ⟨(σ.trans Φ).trans σ, Icc (-(|a| + |b| + 2)) (|a| + |b| + 2) ×ˢ Icc (-1) 1,
    isCompact_Icc.prod isCompact_Icc, fun x hx => ?_, fun x => ?_, ?_⟩
  · have h := hout x.swap fun h' => hx ⟨h'.2, h'.1⟩
    simp [σ, h]
  · simp [σ, hfst]
  · have hw0 : w 0 = 1 := by simp [w]
    simp [σ, (hΦ 0).1, hw0]

namespace Picture

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] (p : Picture X E)

/-- A point of a frontier of the annuli is freed from the band by a motion that rests on a closed
set off the annuli and at points freed before. -/
theorem exists_free_one (hM : p.HasModels) (hfin : (p.annuli ∩ p.curves).Finite) {W : Set X}
    (hW : IsClosed W) (hWA : Disjoint W p.annuli) {F : Set X} (hF : F.Finite)
    (hFb : ∀ y ∈ F, y ∉ range p.band) {σ : ℤˣ} {x : X} (hxA : x ∈ p.annuli) (hxσ : x ∈ p.part σ)
    (hxK : x ∉ p.curves) :
    ∃ ψ, p.Keeps ψ ∧ (∀ w ∈ W ∪ F, ψ w = w) ∧ x ∉ range (ψ ∘ p.band) := by
  by_cases hxb : x ∈ range p.band
  swap
  · exact ⟨Homeomorph.refl X, p.keeps_refl, fun _ _ => rfl, hxb⟩
  set Y : Set X := (p.annuli ∩ p.part σ) \ (p.curves ∪ F)
  have hxY : x ∈ Y := ⟨⟨hxA, hxσ⟩, fun h => h.elim hxK fun h' => hFb x h' hxb⟩
  set C := connectedComponentIn Y x
  -- models off `W`, `F`, the curves and the other part
  have hmodel : ∀ y ∈ Y, ∃ f : ℝ × ℝ → X, IsOpenEmbedding f ∧ f 0 = y ∧
      (∀ q, f q ∈ p.annuli ↔ q.2 ≤ 0) ∧ (∀ q, f q ∈ p.part σ ↔ 0 ≤ q.2) ∧
      ∀ q, f q ∉ W ∪ F ∪ p.curves ∪ p.part (-σ) := by
    rintro y ⟨⟨hyA, hyσ⟩, hy⟩
    obtain ⟨f, hf, hf0, hfA, hfσ⟩ := hM σ y hyA hyσ fun h => hy (Or.inl h)
    have hN : (W ∪ F ∪ p.curves ∪ p.part (-σ))ᶜ ∈ 𝓝 (f 0) := by
      refine (((hW.union hF.isClosed).union p.isClosed_curves).union
        (p.isClosed_part _)).isOpen_compl.mem_nhds ?_
      rw [hf0]
      rintro (((h | h) | h) | h)
      exacts [disjoint_left.1 hWA h hyA, hy (Or.inr h), hy (Or.inl h),
        hy (Or.inl (p.mem_curves hyσ h))]
    obtain ⟨δ, hδ, hemb, hsub⟩ := exists_model_in hf hN
    exact ⟨f ∘ squashPlane δ, hemb, by rw [comp_apply, squashPlane_zero, hf0],
      fun q => (hfA _).trans (squashPlane_snd_nonpos_iff hδ q),
      fun q => (hfσ _).trans (squashPlane_snd_nonneg_iff hδ q), fun q => hsub ⟨q, rfl⟩⟩
  -- points of the component are carried to each other
  let R : X → X → Prop := fun y y' => ∃ φ, p.Keeps φ ∧ (∀ w ∈ W ∪ F, φ w = w) ∧ φ y = y'
  have hR : ∀ y ∈ C, ∀ y' ∈ C, R y y' := by
    intro y hy y' hy'
    refine isPreconnected_connectedComponentIn.induction₂' R (fun a ha => ?_) ?_ hy hy'
    · obtain ⟨f, hf, hf0, hfA, hfσ, hfav⟩ := hmodel a (connectedComponentIn_subset _ _ ha)
      filter_upwards [nhdsWithin_le_nhds (hf.isOpen_range.mem_nhds ⟨0, hf0⟩),
        self_mem_nhdsWithin] with b hb hbC
      obtain ⟨⟨u, s⟩, rfl⟩ := hb
      have hbY := (connectedComponentIn_subset _ _ hbC).1
      obtain rfl : s = 0 := le_antisymm ((hfA _).1 hbY.1) ((hfσ _).1 hbY.2)
      have hmv : ∀ c d : ℝ, R (f (c, 0)) (f (d, 0)) := by
        intro c d
        obtain ⟨r, C', hC', hout, hsnd, hr⟩ := exists_axisMove c d
        obtain ⟨φ, hφ, hin, hfix⟩ := p.exists_keeps_chart hf r hC' hout
          (fun q => by rw [hfA, hfA, hsnd])
          (fun τ q => by
            by_cases hτ : τ = σ
            · subst hτ
              rw [hfσ, hfσ, hsnd]
            · rw [Int.units_ne_iff_eq_neg.1 hτ]
              exact iff_of_false (fun h => hfav _ (Or.inr h)) fun h => hfav _ (Or.inr h))
          (fun q hq => absurd (Or.inl (Or.inr hq)) (hfav q))
        refine ⟨φ, hφ, fun w hw => hfix w ?_, by rw [hin, hr]⟩
        rintro ⟨q, -, rfl⟩
        exact hfav q (Or.inl (Or.inl hw))
      rw [← hf0, show (0 : ℝ × ℝ) = (0, 0) from rfl]
      exact ⟨hmv _ _, hmv _ _⟩
    · rintro a b c - - - ⟨φ, hφ, hφW, hab⟩ ⟨φ', hφ', hφW', hbc⟩
      exact ⟨φ.trans φ', hφ.trans hφ', fun w hw => by
        show φ' (φ w) = w
        rw [hφW w hw, hφW' w hw], by
        show φ' (φ a) = c
        rw [hab, hbc]⟩
  -- some point of the component is free
  obtain ⟨y, hyC, hyb⟩ : ∃ y ∈ C, y ∉ range p.band := by
    by_contra hall
    push Not at hall
    let inv : C → ↥(p.part 1 ∩ p.part (-1)) × Icc (-1 : ℝ) 1 := fun y =>
      (hall y y.2).choose
    have hinv : ∀ y : C, p.band (inv y) = y := fun y => (hall y y.2).choose_spec
    have hinvc : Continuous inv := by
      rw [p.isEmbedding_band.isInducing.continuous_iff]
      exact continuous_subtype_val.congr fun y => (hinv y).symm
    have : PreconnectedSpace C :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    have hfinA : ∀ y : C, ((inv y).1 : X) ∈ p.annuli ∩ p.curves := fun y =>
      ⟨p.mem_annuli _ (by rw [hinv]; exact (connectedComponentIn_subset _ _ y.2).1.1), (inv y).1.2⟩
    have hone : ∀ y y' : C, ((inv y).1 : X) = (inv y').1 := fun y y' => by
      have hc : Continuous fun y : C => ((inv y).1 : X) :=
        continuous_subtype_val.comp (continuous_fst.comp hinvc)
      by_contra hne
      exact (isPreconnected_range hc).infinite_of_nontrivial
        ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, hne⟩ (hfin.subset (range_subset_iff.2 hfinA))
    let x₀ : C := ⟨x, mem_connectedComponentIn hxY⟩
    set z₀ := (inv x₀).1
    set J : Set ℝ := range fun y : C => ((inv y).2 : ℝ)
    have hz : ∀ y : C, (inv y).1 = z₀ := fun y => Subtype.ext (hone y x₀)
    have hband : ∀ y : C, p.band (z₀, (inv y).2) = y := fun y => by rw [← hz y]; exact hinv y
    have hJ0 : (0 : ℝ) ∉ J := by
      rintro ⟨y, hy⟩
      refine (connectedComponentIn_subset _ _ y.2).2 (Or.inl ?_)
      rw [← hband y, show (inv y).2 = ⟨0, by norm_num⟩ from Subtype.ext hy, p.band_zero]
      exact z₀.2
    have hJI : J ⊆ Icc (-1) 1 := range_subset_iff.2 fun y => (inv y).2.2
    have hJo : IsOpen J := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨y, rfl⟩
      obtain ⟨f, hf, hf0, hfA, hfσ, hfav⟩ := hmodel y (connectedComponentIn_subset _ _ y.2)
      have haxis : ∀ u : ℝ, f (u, 0) ∈ C := by
        have hsub : range (fun u : ℝ => f (u, 0)) ⊆ Y := by
          rintro _ ⟨u, rfl⟩
          exact ⟨⟨(hfA _).2 le_rfl, (hfσ _).2 le_rfl⟩, fun h =>
            hfav (u, 0) (Or.inl (h.elim Or.inr fun h' => Or.inl (Or.inr h')))⟩
        intro u
        rw [show C = connectedComponentIn Y (f (0, 0)) by
          rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hf0]; exact connectedComponentIn_eq y.2]
        exact (isPreconnected_range (hf.continuous.comp (continuous_id.prodMk continuous_const))
          ).subset_connectedComponentIn ⟨0, rfl⟩ hsub ⟨u, rfl⟩
      let g : ℝ → ℝ := fun u => ((inv ⟨f (u, 0), haxis u⟩).2 : ℝ)
      have hgc : Continuous g := continuous_subtype_val.comp (continuous_snd.comp
        (hinvc.comp ((hf.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)))
      have hgi : Injective g := fun u v huv => by
        have e : f (u, 0) = f (v, 0) := by
          refine (hband ⟨_, haxis u⟩).symm.trans (Eq.trans ?_ (hband ⟨_, haxis v⟩))
          exact congrArg (fun t => p.band (z₀, t)) (Subtype.ext huv)
        exact congrArg Prod.fst (hf.injective e)
      have ho := (Brouwer.isOpenEmbedding_of_injective_of_finrank_eq rfl hgc hgi).isOpen_range
      refine mem_of_superset (ho.mem_nhds ⟨0, ?_⟩) (range_subset_iff.2 fun u => ⟨_, rfl⟩)
      show ((inv ⟨f (0, 0), haxis 0⟩).2 : ℝ) = _
      refine congrArg (fun c : C => ((inv c).2 : ℝ)) (Subtype.ext ?_)
      exact hf0
    -- an end of the interval is a point of the component
    obtain ⟨m, hm, hmJ, hm0⟩ : ∃ m ∈ closure J, m ∉ J ∧ m ≠ 0 := by
      have hne : J.Nonempty := ⟨_, x₀, rfl⟩
      have hba : BddAbove J := bddAbove_Icc.mono hJI
      have hbb : BddBelow J := bddBelow_Icc.mono hJI
      by_cases hpos : ∃ t ∈ J, 0 < t
      · obtain ⟨t, ht, ht0⟩ := hpos
        refine ⟨sSup J, csSup_mem_closure hne hba, fun h => ?_,
          (ht0.trans_le (le_csSup hba ht)).ne'⟩
        obtain ⟨e, he, he'⟩ := Metric.isOpen_iff.1 hJo _ h
        have := le_csSup hba (he' (show sSup J + e / 2 ∈ Metric.ball _ e by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos he)]
          linarith))
        linarith
      · push Not at hpos
        obtain ⟨t, ht⟩ := hne
        have ht0 : t < 0 := lt_of_le_of_ne (hpos t ht) fun h => hJ0 (h ▸ ht)
        refine ⟨sInf J, csInf_mem_closure ⟨t, ht⟩ hbb, fun h => ?_,
          ((csInf_le hbb ht).trans_lt ht0).ne⟩
        obtain ⟨e, he, he'⟩ := Metric.isOpen_iff.1 hJo _ h
        have := csInf_le hbb (he' (show sInf J - e / 2 ∈ Metric.ball _ e by
          rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
            abs_of_pos (half_pos he)]
          linarith))
        linarith
    have hmI : m ∈ Icc (-1 : ℝ) 1 := closure_minimal hJI isClosed_Icc hm
    set y := p.band (z₀, ⟨m, hmI⟩)
    have hyc : y ∈ closure C := by
      obtain ⟨t, ht, htm⟩ := mem_closure_iff_seq_limit.1 hm
      choose c hc using ht
      refine mem_closure_of_tendsto (b := atTop) (f := fun n => ((c n : C) : X)) ?_
        (.of_forall fun n => (c n).2)
      have hlim : Tendsto (fun n => p.band (z₀, (inv (c n)).2)) atTop (𝓝 y) := by
        refine (p.isEmbedding_band.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ?_)
        rw [tendsto_subtype_rng]
        simpa [hc] using htm
      exact hlim.congr fun n => hband (c n)
    have hyY : y ∈ Y := by
      refine ⟨closure_minimal (fun a ha => (connectedComponentIn_subset Y x ha).1)
        (p.isClosed_annuli.inter (p.isClosed_part σ)) hyc, ?_⟩
      rintro (h | h)
      · exact hm0 (p.band_mem_curves h)
      · exact hFb y h ⟨_, rfl⟩
    have hyC : y ∈ C :=
      (isPreconnected_connectedComponentIn.subset_closure (subset_insert y C)
          (insert_subset hyc subset_closure)).subset_connectedComponentIn
        (mem_insert_of_mem _ (mem_connectedComponentIn hxY))
        (insert_subset hyY (connectedComponentIn_subset _ _)) (mem_insert _ _)
    refine hmJ ⟨⟨y, hyC⟩, ?_⟩
    have := p.isEmbedding_band.injective (hband ⟨y, hyC⟩)
    exact congrArg (fun b => (b.2 : ℝ)) this
  obtain ⟨φ, hφ, hφW, hyx⟩ := hR y hyC x (mem_connectedComponentIn hxY)
  refine ⟨φ, hφ, hφW, ?_⟩
  rintro ⟨a, ha⟩
  exact hyb ⟨a, φ.injective (ha.trans hyx.symm)⟩

/-- **Freeing points.**  Finitely many points of the frontiers of the annuli, off the curves, are
freed from the band by a motion that rests on a closed set off the annuli. -/
theorem exists_free (hM : p.HasModels) (hfin : (p.annuli ∩ p.curves).Finite) {W : Set X}
    (hW : IsClosed W) (hWA : Disjoint W p.annuli) {F : Set X} (hF : F.Finite)
    (hFA : ∀ x ∈ F, x ∈ p.annuli ∧ x ∉ p.curves ∧ ∃ σ, x ∈ p.part σ) :
    ∃ ψ, p.Keeps ψ ∧ (∀ w ∈ W, ψ w = w) ∧ ∀ x ∈ F, x ∉ range (ψ ∘ p.band) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨Homeomorph.refl X, p.keeps_refl, fun _ _ => rfl, fun x hx => hx.elim⟩
  | @insert x F hxF hF ih =>
    obtain ⟨ψ, hψ, hψW, hψF⟩ := ih fun y hy => hFA y (mem_insert_of_mem _ hy)
    obtain ⟨hxA, hxK, σ, hxσ⟩ := hFA x (mem_insert _ _)
    obtain ⟨φ, hφ, hφW, hφx⟩ := (p.map hψ).exists_free_one hM hfin hW hWA hF hψF hxA hxσ hxK
    refine ⟨ψ.trans φ, hψ.trans ⟨hφ.isPlaneMotion, hφ.mem_annuli_iff, hφ.mem_part_iff,
      hφ.apply_eq⟩, fun w hw => ?_, ?_⟩
    · show φ (ψ w) = w
      rw [hψW w hw, hφW w (Or.inl hw)]
    · rintro y (rfl | hy)
      · exact hφx
      · rintro ⟨a, ha⟩
        exact hψF y hy ⟨a, φ.injective (ha.trans (hφW y (Or.inr hy)).symm)⟩

end Picture

end Sutured.GoodSurface
