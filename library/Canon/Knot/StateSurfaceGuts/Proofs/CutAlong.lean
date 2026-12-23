/-
A manifold cut along a surface is its space of sides.
-/
import Canon.Bridge.Proofs.Manifold3.TubularExists
import Canon.Manifold3.CutAlongSurface

/-!
# The manifold cut along a surface

A compact 3-manifold with a closed surface that has side charts is cut along the surface by its
space of sides, and every space that cuts it along the surface is homeomorphic to this one over
the manifold.

## Main results

* `SkeinStructure.StateSurface.isCutAlongSurface_proj`: existence.
* `SkeinStructure.StateSurface.exists_homeomorph_sideSpace`,
  `SkeinStructure.StateSurface.exists_homeomorph_of_isCutAlongSurface`: uniqueness.
-/

open Set Filter Topology Manifold3 Manifold3.SideSpace

noncomputable section

namespace SkeinStructure.StateSurface

variable {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M}

omit [T2Space M] in
/-- Side charts at the points of a closed set give side charts everywhere. -/
theorem exists_sideChart (hM : TopManifold.IsTopologicalManifold 3 M) (hS : IsClosed S)
    (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) (y : M) :
    ∃ e, IsSideChart S e ∧ y ∈ e.source := by
  by_cases hy : y ∈ S
  · exact hflat y hy
  · obtain ⟨e, he, hye⟩ := exists_sideChart_of_notMem hM hS hy
    exact ⟨e, he, hye.1⟩

/-- **The space of sides cuts the manifold along the surface.** -/
theorem isCutAlongSurface_proj [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : IsClosed S) (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) :
    IsCutAlongSurface S (proj : SideSpace S → M) := by
  have hch := exists_sideChart hM hS hflat
  refine ⟨compactSpace hch, isTopologicalManifold hch, continuous_proj, surjective_proj hch,
    fun F hF G _ h => eq_of_proj_eq_of_notMem h hF,
    fun F hF => (mem_boundary_iff hch F).2 (Or.inl hF), fun y hy => ?_, fun F => ?_⟩
  · obtain ⟨F, rfl⟩ := surjective_proj hch y
    obtain ⟨G, ⟨hG, hne⟩, huniq⟩ := existsUnique_other hch ⟨F, hy⟩
    refine Set.ncard_eq_two.2 ⟨F, G.1, fun h => hne (Subtype.ext h.symm), Set.ext fun H => ?_⟩
    refine ⟨fun hH => or_iff_not_imp_left.2 fun hHF => ?_,
      fun hH => hH.elim (fun h => congrArg proj h) fun h => (congrArg proj h).trans hG⟩
    have hHS : H ∈ overSurface S := show proj H ∈ S by
      rw [show proj H = proj F from hH]; exact hy
    exact congrArg Subtype.val
      (huniq ⟨H, hHS⟩ ⟨hH, fun h => hHF (congrArg Subtype.val h)⟩)
  · obtain ⟨e, he, hFe⟩ := exists_mem_ofChart hch F
    exact ⟨_, isOpen_ofChart.mem_nhds hFe, fun G hG H hH h => eq_of_mem_ofChart he hG hH h⟩

variable {X : Type*} [TopologicalSpace X] {π : X → M}

omit [T2Space M] in
/-- A point of a cut manifold has a connected neighbourhood off the surface that maps into one
side of one chart. -/
theorem exists_nhds_mapsTo_chartAbove
    (hch : ∀ y : M, ∃ e, IsSideChart S e ∧ y ∈ e.source) (hπ : IsCutAlongSurface S π) (x : X) :
    ∃ (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) (B : Set X), IsSideChart S e ∧
      IsOpen B ∧ x ∈ B ∧ MapsTo π B e.source ∧ MapsTo π (B \ π ⁻¹' S) (chartAbove e) ∧
      x ∈ closure (B \ π ⁻¹' S) := by
  obtain ⟨-, hX, hc, -, -, hsub, -, -⟩ := hπ
  obtain ⟨e, he, hy⟩ := hch (π x)
  obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart x
  have hO : IsOpen (Φ.source ∩ π ⁻¹' e.source) :=
    Φ.open_source.inter (e.open_source.preimage hc)
  have hO' := (Φ.isOpen_image_of_subset_source hO inter_subset_left).mem_nhds
    (mem_image_of_mem Φ ⟨hΦ, hy⟩)
  let : PseudoMetricSpace (EuclideanHalfSpace 3) := Subtype.pseudoMetricSpace
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hO'
  have htgt : Metric.ball (Φ x) r ⊆ Φ.target := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hball hz
    exact Φ.map_source hw.1
  -- the open half-ball
  let H : Set (EuclideanHalfSpace 3) := Metric.ball (Φ x) r ∩ {z | 0 < z.1 0}
  have hHc : IsPreconnected H := by
    have hcv : IsPreconnected (Metric.ball (Φ x).1 r ∩ {w | 0 < w 0}) :=
      ((convex_ball _ _).inter
        (convex_halfSpace_gt ⟨fun _ _ => by simp, fun _ _ => by simp⟩ 0)).isPreconnected
    convert hcv.image TopManifold.clampZeroth
      TopManifold.continuous_clampZeroth.continuousOn using 1
    refine Eq.symm ?_
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
      have e0 : (TopManifold.clampZeroth w).1 = w := PiLp.ext fun i => by
        rcases eq_or_ne i 0 with rfl | hi
        · exact (TopManifold.clampZeroth_apply_zero w).trans (max_eq_left hw0.out.le)
        · exact TopManifold.setZeroth_apply_of_ne _ _ hi
      exact ⟨by rw [Metric.mem_ball, Subtype.dist_eq, e0]; exact hw, by
        show 0 < (TopManifold.clampZeroth w).1 0
        rwa [e0]⟩
    · rintro ⟨hz, hz0⟩
      refine ⟨z.1, ⟨hz, hz0⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
      rcases eq_or_ne i 0 with rfl | hi
      · exact (TopManifold.clampZeroth_apply_zero z.1).trans (max_eq_left z.2)
      · exact TopManifold.setZeroth_apply_of_ne _ _ hi
  set B : Set X := Φ.symm '' Metric.ball (Φ x) r with hB
  have hBo : IsOpen B := Φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball htgt
  have hBsub : B ⊆ Φ.source ∩ π ⁻¹' e.source := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hball hz
    rwa [Φ.left_inv hw.1]
  have hxB : x ∈ B := ⟨Φ x, Metric.mem_ball_self hr, Φ.left_inv hΦ⟩
  have hoff : Φ.symm '' H ⊆ B \ π ⁻¹' S := by
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hz, fun hzS => ?_⟩
    have h0 := (TopManifold.mem_boundary_iff_of_mem_source Φ (Φ.map_target (htgt hz))).1 (hsub hzS)
    rw [Φ.right_inv (htgt hz)] at h0
    exact hz0.out.ne' h0
  have hdense : B ⊆ closure (Φ.symm '' H) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzc : z ∈ closure H := by
      refine mem_closure_iff_nhds.2 fun U hU => ?_
      have hUb : U ∩ Metric.ball (Φ x) r ∈ 𝓝 z :=
        inter_mem hU (Metric.isOpen_ball.mem_nhds hz)
      have hg : Continuous fun t : ℝ =>
          TopManifold.clampZeroth (z.1 + t • EuclideanSpace.single 0 1) :=
        TopManifold.continuous_clampZeroth.comp (by fun_prop)
      have h0 : TopManifold.clampZeroth (z.1 + (0 : ℝ) • EuclideanSpace.single 0 1) = z := by
        refine Subtype.ext (PiLp.ext fun i => ?_)
        rcases eq_or_ne i 0 with rfl | hi
        · rw [TopManifold.clampZeroth_apply_zero]
          simpa using z.2
        · exact (TopManifold.setZeroth_apply_of_ne _ _ hi).trans (by simp)
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), TopManifold.clampZeroth
          (z.1 + t • EuclideanSpace.single 0 1) ∈ U ∩ Metric.ball (Φ x) r :=
        nhdsWithin_le_nhds (hg.continuousAt.preimage_mem_nhds (by rwa [h0]))
      obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
      refine ⟨_, ht.1, ht.2, ?_⟩
      show 0 < (TopManifold.clampZeroth (z.1 + t • EuclideanSpace.single 0 1)).1 0
      rw [TopManifold.clampZeroth_apply_zero]
      refine lt_max_of_lt_left ?_
      have := z.2
      have : 0 < t := ht0
      simp
      linarith
    exact mem_closure_image ((Φ.continuousAt_symm (htgt hz))) hzc
  have hconn : IsPreconnected (π '' (B \ π ⁻¹' S)) := by
    refine IsPreconnected.image ?_ _ hc.continuousOn
    exact (hHc.image Φ.symm (Φ.continuousOn_symm.mono (inter_subset_left.trans htgt))
      ).subset_closure hoff (sdiff_subset.trans hdense)
  have hcov : π '' (B \ π ⁻¹' S) ⊆ chartAbove e ∪ chartAbove (chartFlip e) := by
    rintro _ ⟨w, hw, rfl⟩
    have hne : (e (π w)).1 2 ≠ 0 := fun h => hw.2 ((he _ (hBsub hw.1).2).2 h)
    rcases hne.lt_or_gt with h | h
    · exact Or.inr ⟨(hBsub hw.1).2, by simpa using h⟩
    · exact Or.inl ⟨(hBsub hw.1).2, h⟩
  have hcl : x ∈ closure (B \ π ⁻¹' S) := closure_mono hoff (hdense hxB)
  rcases isPreconnected_iff_subset_of_disjoint.1 hconn _ _ isOpen_chartAbove isOpen_chartAbove hcov
    (by rw [disjoint_chartAbove_flip.inter_eq, inter_empty]) with h | h
  · exact ⟨e, B, he, hBo, hxB, fun w hw => (hBsub hw).2, image_subset_iff.1 h, hcl⟩
  · exact ⟨chartFlip e, B, he.flip, hBo, hxB, fun w hw => (hBsub hw).2, image_subset_iff.1 h, hcl⟩

/-- **The manifold cut along a surface is unique.**  A map that cuts a compact 3-manifold along a
closed surface with side charts is the projection of the space of sides up to a homeomorphism. -/
theorem exists_homeomorph_sideSpace [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hS : IsClosed S)
    (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) (hπ : IsCutAlongSurface S π) :
    ∃ h : X ≃ₜ SideSpace S, ∀ x, proj (h x) = π x := by
  classical
  have hch := exists_sideChart hM hS hflat
  have hnear := exists_nhds_mapsTo_chartAbove hch hπ
  obtain ⟨hcpt, hX, hc, hsurj, hinj, -, htwo, -⟩ := hπ
  have : T2Space X := hX.2.1
  choose e B he hBo hxB hsrc habove hcl using hnear
  have hup : ∀ x, π x ∈ chartUpper (e x) := fun x => by
    refine mem_chartUpper_of_neBot (hsrc x (hxB x)) (mem_closure_iff_nhdsWithin_neBot.1 ?_)
    exact closure_mono (image_subset_iff.2 (habove x))
      (mem_closure_image hc.continuousAt (hcl x))
  let h : X → SideSpace S := fun x => side (he x) (π x) (hup x)
  have hproj : ∀ x, proj (h x) = π x := fun x => proj_side _ _
  -- near a point the sides are those of one chart
  have hchart : ∀ x, ∀ w ∈ B x, ∃ hw, h w = side (he x) (π w) hw := fun x w hw => by
    have hne : (𝓝[(π ⁻¹' S)ᶜ] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (closure_mono (fun z hz => hz.2) (hcl w))
    have hT : ∀ z, w ∈ B z → ∀ᶠ v in 𝓝[(π ⁻¹' S)ᶜ] w, π v ∈ chartAbove (e z) := fun z hz => by
      filter_upwards [nhdsWithin_le_nhds ((hBo z).mem_nhds hz), self_mem_nhdsWithin] with v hv hvS
      exact habove z ⟨hv, hvS⟩
    have hmem : h w ∈ ofChart S (e x) := by
      have hps : proj (h w) ∈ (e x).source := by rw [hproj]; exact hsrc x hw
      refine (mem_ofChart_or_flip (he x) hps).resolve_right fun hf => ?_
      have hf' : chartAbove (chartFlip (e x)) ∈ 𝓝[chartAbove (e w)] π w := hf.1
      have h1 : ∀ᶠ v in 𝓝[(π ⁻¹' S)ᶜ] w, π v ∈ chartAbove (chartFlip (e x)) :=
        (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto w).mono_left nhdsWithin_le_nhds,
          hT w (hxB w)⟩).eventually_mem hf'
      obtain ⟨v, hv, hv'⟩ := ((hT x hw).and h1).exists
      exact disjoint_left.1 disjoint_chartAbove_flip hv hv'
    obtain ⟨hy, heq⟩ := exists_eq_side_of_mem_ofChart (he x) hmem
    simp only [hproj] at hy heq
    exact ⟨hy, heq⟩
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun x => by
    have hwit : ∀ w : B x, π w ∈ chartUpper (e x) := fun w => (hchart x w w.2).choose
    have hcw : Continuous fun w : B x => h w :=
      ((continuous_side (he x)).comp
        ((hc.comp continuous_subtype_val).subtype_mk hwit)).congr
        fun w => (hchart x w w.2).choose_spec.symm
    exact (continuousOn_iff_continuous_domRestrict.2 hcw).continuousAt
      ((hBo x).mem_nhds (hxB x))
  -- off the surface the map is a homeomorphism
  have hopen : IsClosedMap π := hc.isClosedMap
  let g : (π ⁻¹' Sᶜ : Set X) → (Sᶜ : Set M) := Sᶜ.restrictPreimage π
  have hgi : Function.Injective g := fun a b hab =>
    Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))
  have hgc : IsClosedMap g := hopen.restrictPreimage _
  have hinjh : Function.Injective h := by
    intro a b hab
    have hπab : π a = π b := by rw [← hproj a, ← hproj b, hab]
    by_cases hS' : π a ∈ S
    swap
    · exact hinj hS' (by rwa [mem_compl_iff, mem_preimage, ← hπab]) hπab
    by_contra hne
    obtain ⟨Ua, Ub, hUa, hUb, haU, hbU, hd⟩ := t2_separation hne
    have hbe : b ∈ π ⁻¹' {π a} := hπab.symm
    have hpre : π ⁻¹' {π a} = {a, b} := by
      refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_of_ncard_ne_zero ?_)).symm
      · rintro _ (rfl | rfl)
        exacts [rfl, hbe]
      · rw [htwo _ hS', Set.ncard_pair hne]
      · rw [htwo _ hS']; norm_num
    -- a neighbourhood whose preimage is in the two separated sets
    have hO : (π '' (Ua ∪ Ub)ᶜ)ᶜ ∈ 𝓝 (π a) := by
      refine (hopen _ (hUa.union hUb).isClosed_compl).isOpen_compl.mem_nhds ?_
      rintro ⟨v, hv, hva⟩
      rcases (hpre.subset hva) with rfl | rfl
      exacts [hv (Or.inl haU), hv (Or.inr hbU)]
    obtain ⟨C, -, hC, hCsub, hCmem⟩ :=
      exists_isPreconnected_mem_nhdsWithin_above (hup a) hO
    have hCS : C ⊆ Sᶜ := fun v hv => disjoint_left.1 (he a).disjoint_chartAbove (hCsub hv).2
    have hpreC : IsPreconnected (π ⁻¹' C) := by
      have h1 : IsPreconnected (Subtype.val ⁻¹' C : Set (Sᶜ : Set M)) :=
        IsInducing.subtypeVal.isPreconnected_image.1 (by
          rwa [Subtype.image_preimage_coe, inter_eq_right.2 hCS])
      have h2 := (h1.preimage_of_isClosedMap hgi hgc fun y _ => by
        obtain ⟨v, hv⟩ := hsurj y.1
        exact ⟨⟨v, show π v ∈ Sᶜ from hv ▸ y.2⟩, Subtype.ext hv⟩).image _
          continuous_subtype_val.continuousOn
      convert h2 using 1
      ext v
      exact ⟨fun hv => ⟨⟨v, hCS hv⟩, hv, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact hw⟩
    have hsub : π ⁻¹' C ⊆ Ua ∪ Ub := fun v hv => by
      by_contra hv'
      exact (hCsub hv).1 ⟨v, hv', rfl⟩
    -- both points are limits of the preimage
    have hlim : ∀ v, h v = h a → ∀ U, IsOpen U → v ∈ U → (π ⁻¹' C ∩ U).Nonempty := by
      intro v hv U hU hvU
      have hπv : π v = π a := by rw [← hproj v, hv, hproj]
      have hCv : C ∈ 𝓝[chartAbove (e v)] π v := by
        rw [show 𝓝[chartAbove (e v)] π v = 𝓝[chartAbove (e a)] π a from congrArg Subtype.val hv]
        exact hCmem
      obtain ⟨O, hO, hvO, hOC⟩ := mem_nhdsWithin.1 hCv
      obtain ⟨w, ⟨hwU, hwO, hwB⟩, hw⟩ := mem_closure_iff.1 (hcl v) (U ∩ (π ⁻¹' O ∩ B v))
        (hU.inter ((hO.preimage hc).inter (hBo v))) ⟨hvU, hvO, hxB v⟩
      exact ⟨w, hOC ⟨hwO, habove v hw⟩, hwU⟩
    obtain ⟨v, -, hv⟩ :=
      hpreC _ _ hUa hUb hsub (hlim a rfl _ hUa haU) (hlim b hab.symm _ hUb hbU)
    exact disjoint_left.1 hd hv.1 hv.2
  have hsurjh : Function.Surjective h := fun F => by
    by_cases hF : proj F ∈ S
    swap
    · obtain ⟨x, hx⟩ := hsurj (proj F)
      exact ⟨x, eq_of_proj_eq_of_notMem (by rw [hproj, hx]) (by rwa [hproj, hx])⟩
    obtain ⟨a, b, hne, hab⟩ := Set.ncard_eq_two.1 (htwo _ hF)
    have ha : π a = proj F := hab.superset (Or.inl rfl)
    have hb : π b = proj F := hab.superset (Or.inr rfl)
    obtain ⟨G, -, huniq⟩ := existsUnique_other hch ⟨F, hF⟩
    by_contra hcon
    have key : ∀ c, π c = proj F → h c = G.1 := fun c hc' => by
      have hcS : h c ∈ overSurface S := show proj (h c) ∈ S by rwa [hproj, hc']
      exact congrArg Subtype.val (huniq ⟨h c, hcS⟩
        ⟨(hproj c).trans hc', fun e' => hcon ⟨c, congrArg Subtype.val e'⟩⟩)
    exact hne (hinjh ((key a ha).trans (key b hb).symm))
  have := SideSpace.t2Space (S := S)
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨hinjh, hsurjh⟩), hproj⟩

/-- Two ways to cut a compact 3-manifold along a surface differ by a homeomorphism over it. -/
theorem exists_homeomorph_of_isCutAlongSurface [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hS : IsClosed S)
    (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) (hπ : IsCutAlongSurface S π)
    {X' : Type*} [TopologicalSpace X'] {π' : X' → M} (hπ' : IsCutAlongSurface S π') :
    ∃ h : X ≃ₜ X', π' ∘ h = π := by
  obtain ⟨f, hf⟩ := exists_homeomorph_sideSpace hM hS hflat hπ
  obtain ⟨g, hg⟩ := exists_homeomorph_sideSpace hM hS hflat hπ'
  exact ⟨f.trans g.symm, funext fun x => by
    rw [Function.comp_apply, ← hg, Homeomorph.trans_apply, Homeomorph.apply_symm_apply, hf]⟩

end SkeinStructure.StateSurface

end
