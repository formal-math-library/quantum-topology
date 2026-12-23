/-
Drawn networks with a common disc are fit to be spliced along it.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Leg
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Rim
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Basic

/-!
# Splicing drawn networks along a disc

Two networks drawn with a common disc along nets which agree near its rim are fit to be spliced
along the frontier of the region over the open disc, down to a depth beyond the coupons.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.exists_isSpliceable`: the two networks are spliceable.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- Networks agree over a set without coupons in which each ribbon point of one is one of the
other, in the same direction, framing and colour. -/
theorem Network.agreeOn_of_sameAt {h : X.carrier → ℝ} {N N' : Network X} {U : Set X.carrier}
    (hc : ∀ c, Disjoint (N.plaque c '' RibbonGraphB.unitSquare) U)
    (hc' : ∀ c, Disjoint (N'.plaque c '' RibbonGraphB.unitSquare) U)
    (hsub : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ U → ∃ ρ, ∃ t ∈ Icc (0 : ℝ) 1,
      SameAt (N.strand r) (N.framing r) s (N'.strand ρ) (N'.framing ρ) t ∧
        N'.colouring.ribbon ρ = N.colouring.ribbon r)
    (hsub' : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N'.strand r s).1 ∈ U → ∃ ρ, ∃ t ∈ Icc (0 : ℝ) 1,
      SameAt (N'.strand r) (N'.framing r) s (N.strand ρ) (N.framing ρ) t ∧
        N.colouring.ribbon ρ = N'.colouring.ribbon r) :
    AgreeOn h N N' U := by
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨r, s, hs, ht, a, ha, b, hb, c, rfl⟩, hU⟩
    obtain ⟨ρ, t, ht', hsame, hcol⟩ := hsub r s hs hU
    exact ⟨mem_strandFigure_of_sameAt ht' hsame hcol.symm ht ha hb, hU⟩
  · rintro ⟨⟨r, s, hs, ht, a, ha, b, hb, c, rfl⟩, hU⟩
    obtain ⟨ρ, t, ht', hsame, hcol⟩ := hsub' r s hs hU
    exact ⟨mem_strandFigure_of_sameAt ht' hsame hcol.symm ht ha hb, hU⟩
  · rintro ⟨⟨c, -, hsame⟩, q, hq⟩
    obtain ⟨σ, hσ, -⟩ := id hsame
    rw [hσ] at hq
    exact absurd hq ((hc c).notMem_of_mem_left (mem_image_of_mem _ (σ q).2))
  · rintro ⟨⟨c, -, hsame⟩, q, hq⟩
    obtain ⟨σ, hσ, -⟩ := id hsame
    rw [hσ] at hq
    exact absurd hq ((hc' c).notMem_of_mem_left (mem_image_of_mem _ (σ q).2))

variable {D : Double X} {P : Model D} {G V E G' V' E' : Set X.carrier}
  {disc disc' : X.carrier → Net.Disc X.carrier} {K K' : Network X}

/-- Over the collar deeper than `1/2` the zones are away. -/
theorem Model.notMem_zones_of_depth_lt (P : Model D) {x : X.carrier} (h : P.depth x < 1) :
    x ∉ P.zones := fun hz => by
  obtain ⟨b, hb⟩ := mem_iUnion.1 hz
  linarith [P.one_lt_depth_of_mem_zone ((P.zone b).openPart_subset_carrier hb)]

namespace IsDrawnAlong

/-- Near each frontier point the points of the first network are points of the second. -/
theorem sameAt_mem_interior (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K') {q : X.carrier}
    (hside : (q ∈ V ∧ q ∈ V') ∨ (q ∈ E ∧ q ∈ E')) (hd : disc' q = disc q)
    (hGG' : ∀ x ∈ (disc q).rim, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G') {c c₂ : ℝ}
    (hc : 1 / 2 < c) (hcc : c < c₂) (hc₂ : c₂ < 1)
    (hcoupon : ∀ i, K.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c₂ (disc q).openPart ∨
      Disjoint (K.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier))
    (hcoupon' : ∀ i, K'.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c₂ (disc q).openPart ∨
      Disjoint (K'.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier))
    {z : X.carrier} (hz : z ∈ frontier (P.openReach c (disc q).openPart)) :
    z ∈ interior (K.agreedPoints K') := by
  have hq : q ∈ V ∪ E := hside.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
  have hq' : q ∈ V' ∪ E' := hside.elim (fun h => Or.inl h.2) fun h => Or.inr h.2
  have hfin : (markSet X).Finite := (finite_range _).union (finite_range _)
  rw [mem_interior_iff_mem_nhds]
  rcases P.frontier_openReach_subset (hcc.trans hc₂) (disc q).isOpen_openPart hz with
    ⟨x, hx, rfl⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have hx := (disc q).frontier_openPart_subset hx
    obtain ⟨U, hU, hUs⟩ := hK.exists_sameAt_rim hK' hside hd hx (hGG' x hx)
    exact mem_of_superset hU fun y hy r s hs e => hUs r s hs (e ▸ hy)
  · have h3 := (disc q).frontier_openPart_subset h3
    have hev : ∀ᶠ y in 𝓝 z, 1 / 2 < P.depth y ∧ P.depth y < 1 ∧ P.proj y ∉ markSet X :=
      Eventually.and (P.continuous_depth.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (hc.trans_le h1)))
        (Eventually.and (P.continuous_depth.continuousAt.preimage_mem_nhds (Iio_mem_nhds h2))
          ((P.continuousAt_proj h2.le).preimage_mem_nhds
            (hfin.isClosed.isOpen_compl.mem_nhds (hK.notMem_markSet hq h3))))
    refine mem_of_superset hev fun y hy r s hs e => ?_
    subst e
    obtain ⟨b, -, hb⟩ := hK.strand_leg hs hy.1.le hy.2.1
    exact absurd (hb ▸ Or.inr (mem_range_self b)) hy.2.2
  · have hle : P.depth z ≤ 1 := h1.le.trans (hcc.trans hc₂).le
    have hnot : P.proj z ∉ markSet X \ (disc q).carrier := fun h =>
      h.2 ((disc q).closure_openPart_subset h2)
    have hev : ∀ᶠ y in 𝓝 z, P.depth y ∈ Ioo (1 / 2) c₂ ∧
        P.proj y ∉ markSet X \ (disc q).carrier :=
      Eventually.and
        (P.continuous_depth.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (h1 ▸ hc) (h1 ▸ hcc)))
        ((P.continuousAt_proj hle).preimage_mem_nhds
          ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds hnot))
    refine mem_of_superset hev fun y hy r s hs e => ?_
    subst e
    exact hK.exists_sameAt_leg hK' hq hq' hd hc₂ hcoupon hcoupon' hs (Ioo_subset_Ico_self hy.1)
      fun hm => by_contra fun hn => hy.2 ⟨hm, hn⟩

/-- **A drawn network is spliceable along a disc.** -/
theorem isSpliceable (hK : IsDrawnAlong P G V E disc K) {q : X.carrier} (hq : q ∈ V ∪ E) {c : ℝ}
    (hc : 1 / 2 < c) (hc1 : c < 1)
    (hcoupon : ∀ i, K.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
      Disjoint (K.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier))
    {U : Set X.carrier} (hU : U ⊆ P.reach P.zonesᶜ) :
    K.IsSpliceable (P.openReach c (disc q).openPart) U := by
  set O := P.openReach c (disc q).openPart with hO
  have hOo : IsOpen O := P.isOpen_openReach hc1 (disc q).isOpen_openPart
  have hcl : closure O ⊆ P.reach (disc q).carrier :=
    P.closure_openReach_openPart_subset hc.le _
  have hcont : ∀ r, ContinuousOn (fun s => (K.strand r s).1) (Icc (0 : ℝ) 1) := fun r =>
    continuous_fst.comp_continuousOn (K.strand_contMDiffOn r).continuousOn
  refine ⟨fun i => (hcoupon i).imp id fun h => h.mono_right hcl, fun r => ?_, fun r => ?_,
    fun r hne => ?_, fun r s hs h => ⟨hK.planar.slice r s hs (hU h),
      hK.planar.framing r s hs (hU h)⟩⟩
  · have hend : ∀ e, (K.strand r (RibbonGraphB.level e)).1 ∉ frontier O := fun e => by
      rcases hK.end_cases hq hcoupon (r, e) with h | h
      · exact fun hf => (hOo.frontier_eq ▸ hf).2 h
      · exact fun hf => h (hcl (frontier_subset_closure hf))
    exact ⟨hend false, hend true⟩
  · by_cases hmid : ∃ s ∈ Icc (0 : ℝ) 1,
        (K.strand r s).1 ∈ P.reach (disc q).openPart \ O
    · obtain ⟨s, hs, hin, hnO⟩ := hmid
      obtain ⟨h12, hsc⟩ : 1 / 2 ≤ P.depth (K.strand r s).1 ∧ P.depth (K.strand r s).1 ≤ c := by
        refine ⟨P.le_depth_of_mem_reach hin, not_lt.1 fun h => hnO ?_⟩
        rcases hin with h' | ⟨-, h', h''⟩
        exacts [Or.inl h', Or.inr ⟨h, h', h''⟩]
      obtain ⟨b, hb, hpb⟩ := hK.strand_leg hs h12 (hsc.trans_lt hc1)
      have hbo : X.bdryPt b ∈ (disc q).openPart :=
        hpb ▸ P.proj_mem_of_mem_reach hin (hsc.trans hc1.le)
      obtain ⟨hmono, hproj⟩ := hK.leg_line b r hb
      obtain ⟨h0, -⟩ := hK.leg_range hq hc1 hcoupon hb ((disc q).openPart_subset_carrier hbo) hs
        ⟨h12, hsc⟩
      have key : ∀ v ∈ Icc (0 : ℝ) 1,
          (K.strand r v).1 ∉ O ↔ P.depth (K.strand r v).1 ≤ c := fun v hv => by
        refine ⟨fun h => not_lt.1 fun hcv => h ?_, fun h hv' => ?_⟩
        · rcases lt_or_ge (P.depth (K.strand r v).1) 1 with h1 | h1
          · exact Or.inr ⟨hcv, h1, (hproj v hv).symm ▸ hbo⟩
          · by_contra hvO
            have hsv : s ≤ v := (hmono.le_iff_le hs hv).1 (hsc.trans hcv.le)
            have hout : (K.strand r v).1 ∉ P.reach (disc q).openPart := fun h' => by
              rcases h' with h' | ⟨-, h', -⟩
              exacts [hvO (Or.inl h'), absurd h' (not_lt.2 h1)]
            have hout0 : (K.strand r 0).1 ∉ P.reach (disc q).openPart := fun h' =>
              absurd (P.le_depth_of_mem_reach h') (not_le.2 h0)
            exact (((hK.interval q hq r).out ⟨left_mem_Icc.2 zero_le_one, hout0⟩ ⟨hv, hout⟩)
              ⟨hs.1, hsv⟩).2 hin
        · rcases hv' with ⟨y, -, e⟩ | h'
          · linarith [e ▸ P.one_le_depth_push y]
          · exact absurd h'.1 (not_lt.2 h)
      refine ⟨fun a ha b' hb' v hv => ⟨⟨ha.1.1.trans hv.1, hv.2.trans hb'.1.2⟩, ?_⟩⟩
      have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨ha.1.1.trans hv.1, hv.2.trans hb'.1.2⟩
      exact (key v hvI).2 ((hmono.monotoneOn hvI hb'.1 hv.2).trans ((key b' hb'.1).1 hb'.2))
    · push Not at hmid
      have : K.outsideTimes O r =
          {s ∈ Icc (0 : ℝ) 1 | (K.strand r s).1 ∉ P.reach (disc q).openPart} :=
        Set.ext fun s => ⟨fun h => ⟨h.1, fun h' => h.2 (by_contra fun hn => hmid s h.1 ⟨h', hn⟩)⟩,
          fun h => ⟨h.1, fun h' => h.2 (P.openReach_subset_reach hc.le _ h')⟩⟩
      rw [this]
      exact hK.interval q hq r
  · obtain ⟨s, hs, hsO⟩ := hne
    by_cases hsC : (K.strand r s).1 ∈ closure O
    swap
    · have hev : ∀ᶠ v in 𝓝[Icc 0 1] s, (K.strand r v).1 ∉ closure O :=
        (hcont r s hs).preimage_mem_nhdsWithin (isClosed_closure.isOpen_compl.mem_nhds hsC)
      have hne' : (𝓝[Icc (0 : ℝ) 1 \ {s}] s).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        refine closure_mono (s := Ioo 0 1 \ {s}) (sdiff_subset_sdiff_left Ioo_subset_Icc_self) ?_
        rcases eq_or_lt_of_le hs.1 with h | h
        · refine closure_mono (show Ioo s 1 ⊆ Ioo 0 1 \ {s} from
            fun v hv => ⟨⟨h ▸ hv.1, hv.2⟩, hv.1.ne'⟩) ?_
          rw [closure_Ioo (h ▸ zero_lt_one).ne]
          exact left_mem_Icc.2 hs.2
        · refine closure_mono (show Ioo 0 s ⊆ Ioo 0 1 \ {s} from
            fun v hv => ⟨⟨hv.1, hv.2.trans_le hs.2⟩, hv.2.ne⟩) ?_
          rw [closure_Ioo h.ne]
          exact right_mem_Icc.2 hs.1
      obtain ⟨v, hv, hvI⟩ := ((hev.filter_mono (nhdsWithin_mono _ sdiff_subset)).and
        self_mem_nhdsWithin).exists (f := 𝓝[Icc (0 : ℝ) 1 \ {s}] s)
      exact ⟨v, ⟨hvI.1, fun h => hv (subset_closure h)⟩, s, ⟨hs, hsO⟩, hvI.2⟩
    have hfr : (K.strand r s).1 ∈ frontier O := by
      rw [hOo.frontier_eq]
      exact ⟨hsC, hsO⟩
    rcases P.frontier_openReach_subset hc1 (disc q).isOpen_openPart hfr with
      ⟨x, hx, e⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · have hx := (disc q).frontier_openPart_subset hx
      obtain ⟨v, ⟨-, hv⟩, hout⟩ := hK.exists_notMem_reach hq hx hs e.symm one_pos
      refine ⟨v, ⟨hv, fun h => hout (hcl (subset_closure h))⟩, s, ⟨hs, hsO⟩, fun hvs => ?_⟩
      rw [hvs] at hout
      exact hout (hcl hsC)
    · obtain ⟨b, -, hb⟩ := hK.strand_leg hs (hc.le.trans h1) h2
      exact absurd (hb ▸ Or.inr (mem_range_self b))
        (hK.notMem_markSet hq ((disc q).frontier_openPart_subset h3))
    · obtain ⟨b, hb, hpb⟩ := hK.strand_leg hs (h1 ▸ hc.le) (h1.trans_lt hc1)
      obtain ⟨h0, -⟩ := hK.leg_range hq hc1 hcoupon hb
        (hpb ▸ (disc q).closure_openPart_subset h2) hs ⟨h1 ▸ hc.le, h1.le⟩
      refine ⟨0, ⟨left_mem_Icc.2 zero_le_one, fun h => ?_⟩, s, ⟨hs, hsO⟩, fun e => ?_⟩
      · linarith [P.le_depth_of_mem_reach (P.openReach_subset_reach hc.le _ h)]
      · rw [e] at h0
        linarith

/-- **Two drawn networks with a common disc**, along nets which agree near its rim, agree around
the frontier of the region over it and are spliceable there. -/
theorem exists_isSpliceable (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K') {q : X.carrier}
    (hside : (q ∈ V ∧ q ∈ V') ∨ (q ∈ E ∧ q ∈ E')) (hd : disc' q = disc q)
    (hGG' : ∀ x ∈ (disc q).rim, ∀ᶠ z in 𝓝 x, z ∈ G ↔ z ∈ G') :
    ∃ c ∈ Ioo (1 / 2 : ℝ) 1, ∃ U, IsOpen U ∧
      frontier (P.openReach c (disc q).openPart) ⊆ U ∧ (∀ x ∈ U, 0 < D.height x) ∧
      K.IsSpliceable (P.openReach c (disc q).openPart) U ∧
      K'.IsSpliceable (P.openReach c (disc q).openPart) U ∧
      Network.AgreeOn D.height K K' U ∧
      (∀ i, K.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
        Disjoint (K.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier)) ∧
      ∀ i, K'.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
        Disjoint (K'.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier) := by
  have hq : q ∈ V ∪ E := hside.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
  have hq' : q ∈ V' ∪ E' := hside.elim (fun h => Or.inl h.2) fun h => Or.inr h.2
  obtain ⟨a, ha, hac⟩ := hK.exists_depth hq
  obtain ⟨a', ha', hac'⟩ := hK'.exists_depth hq'
  rw [hd] at hac'
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_between (lt_min ha.1 ha'.1)
  obtain ⟨c, hc, hcc⟩ := exists_between hc₂
  have hc₂1 : c₂ < 1 := hc₂'.trans_le ((min_le_left _ _).trans ha.2)
  have h2 := fun i => hac c₂ (hc.trans hcc).le (hc₂'.trans_le (min_le_left _ _)) i
  have h2' := fun i => hac' c₂ (hc.trans hcc).le (hc₂'.trans_le (min_le_right _ _)) i
  have h1 := fun i => hac c hc.le (hcc.trans (hc₂'.trans_le (min_le_left _ _))) i
  have h1' := fun i => hac' c hc.le (hcc.trans (hc₂'.trans_le (min_le_right _ _))) i
  set O := P.openReach c (disc q).openPart with hO
  have hOo : IsOpen O := P.isOpen_openReach (hcc.trans hc₂1) (disc q).isOpen_openPart
  set Z : Set X.carrier := (⋃ b, (P.zone b).carrier) ∪
    ((⋃ i, K.plaque i '' RibbonGraphB.unitSquare) ∪
      ⋃ i, K'.plaque i '' RibbonGraphB.unitSquare) with hZ
  have hZc : IsClosed Z := (isClosed_iUnion_of_finite fun b => (P.zone b).isClosed_carrier).union
    ((isClosed_iUnion_of_finite fun i => ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (K.plaque_contMDiffOn i).continuousOn).isClosed).union
      (isClosed_iUnion_of_finite fun i => ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (K'.plaque_contMDiffOn i).continuousOn).isClosed))
  set U := (interior (K.agreedPoints K') ∩ interior (K'.agreedPoints K)) ∩
    ({x | 1 / 2 < P.depth x} ∩ Zᶜ) with hU
  have hUr : U ⊆ P.reach P.zonesᶜ := fun y hy => P.mem_reach_compl_zones (le_of_lt hy.2.1)
    fun h => hy.2.2 (Or.inl (iUnion_mono (fun b => (P.zone b).openPart_subset_carrier) h))
  have hfr : frontier O ⊆ U := by
    intro z hz
    refine ⟨⟨hK.sameAt_mem_interior hK' hside hd hGG' hc hcc hc₂1 h2 h2' hz, ?_⟩, ?_, ?_⟩
    · refine hK'.sameAt_mem_interior hK (hside.imp And.symm And.symm) hd.symm
        (fun x hx => (hGG' x (hd ▸ hx)).mono fun _ h => h.symm) hc hcc hc₂1 ?_ ?_ ?_ <;>
        rw [hd] <;> assumption
    · rcases P.frontier_openReach_subset (hcc.trans hc₂1) (disc q).isOpen_openPart hz with
        ⟨x, -, rfl⟩ | h | h
      · show 1 / 2 < P.depth (P.push x)
        linarith [P.one_le_depth_push x]
      · exact hc.trans_le h.1
      · show 1 / 2 < P.depth z
        rw [h.1]
        exact hc
    · have hzO : z ∉ O := fun h => (hOo.frontier_eq ▸ hz).2 h
      have hzc := P.closure_openReach_openPart_subset hc.le _ (frontier_subset_closure hz)
      rintro (h | h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      · rcases P.frontier_openReach_subset (hcc.trans hc₂1) (disc q).isOpen_openPart hz with
          ⟨x, hx, rfl⟩ | h' | h'
        · have hxi : x ∈ (P.zone i).carrier := P.injective_push (P.push_zone i _ hi) ▸ hi
          have hb := hK.zone_subset i hxi
          have hxr := (disc q).frontier_openPart_subset hx
          rcases eq_or_ne (X.bulkPt i) q with e | e
          · exact hzO (P.push_mem_openReach_iff.2 (e ▸ hb))
          · exact disjoint_left.1 (hK.apart _ (hK.bulkPt_mem_union i) _ hq e)
              ((disc _).openPart_subset_carrier hb) ((disc q).rim_subset_carrier hxr)
        · linarith [P.one_lt_depth_of_mem_zone hi, h'.2.1]
        · linarith [P.one_lt_depth_of_mem_zone hi, h'.1]
      · exact (h1 i).elim (fun h => hzO (h hi)) fun h => disjoint_left.1 h hi hzc
      · exact (h1' i).elim (fun h => hzO (h hi)) fun h => disjoint_left.1 h hi hzc
  have hpos : ∀ x ∈ U, 0 < D.height x := fun x hx => by
    refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg x) fun e => ?_
    have h0 := (P.isCollar.1.eq_zero_iff x).2 ((D.isBoundaryDefining.eq_zero_iff x).1 e.symm)
    linarith [show 1 / 2 < P.depth x from hx.2.1]
  refine ⟨c, ⟨hc, hcc.trans hc₂1⟩, U, (isOpen_interior.inter isOpen_interior).inter
    ((isOpen_lt continuous_const P.continuous_depth).inter hZc.isOpen_compl), hfr, hpos,
    hK.isSpliceable hq hc (hcc.trans hc₂1) h1 hUr, ?_, ?_, h1, h1'⟩
  · have := hK'.isSpliceable (q := q) hq' hc (hcc.trans hc₂1) (by rw [hd]; exact h1') hUr
    rwa [hd] at this
  · exact Network.agreeOn_of_sameAt
      (fun i => disjoint_left.2 fun y hy hyU => hyU.2.2 (Or.inr (Or.inl (mem_iUnion.2 ⟨i, hy⟩))))
      (fun i => disjoint_left.2 fun y hy hyU => hyU.2.2 (Or.inr (Or.inr (mem_iUnion.2 ⟨i, hy⟩))))
      (fun r s hs h => interior_subset h.1.1 r s hs rfl)
      fun r s hs h => interior_subset h.1.2 r s hs rfl

end IsDrawnAlong

end DefectTQFT.FRS

end
