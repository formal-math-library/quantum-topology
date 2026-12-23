/-
A circle beside a strand is rigid modulo the local relations.
-/
import Canon.Lemmas.BarNatan.DiskCob3.AddDisc
import Canon.Lemmas.BarNatan.DiskCob3.FlatRing
import Canon.Lemmas.BarNatan.DiskCob3.RadialStretch
import Canon.Lemmas.BarNatan.DiskCob3l.Plug
import Canon.Lemmas.BarNatan.DiskCob3l.Window
import Canon.Lemmas.BarNatan.Proofs.Discs

/-!
# A circle beside a strand is rigid

A homeomorphism of the disc keeps a strand and a disc beside it.  Then the trace of the boundary of
this disc, together with the strand, is the identity modulo the local relations.  For the proof the
neck relation writes the difference of the two as a composite with the birth of the circle.  The
trace keeps the death of the circle and the flat ring between the circle and a second strand, and
the birth of the circle followed by this ring is an isomorphism.

## Main results

* `BarNatan.DiskCob3.AddsDisc.map_traceIso_eq_id`: a circle beside a strand is rigid.
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

open DiskCob3l (proj)
open Jordan (IsArc)

/-- An arc from `-1` to `1` is a smoothing without circles. -/
theorem isCircleFree_of_isArc {S : DiskCob3 {-1, 1}} (h : IsArc S.curve (-1) 1) :
    S.IsCircleFree := by
  refine ⟨{S.curve}, finite_singleton _, pairwiseDisjoint_singleton _ _, (sUnion_singleton _).symm,
    ?_⟩
  rintro _ rfl
  refine ⟨-1, 1, h, by simp, by simp, fun z hz => ?_⟩
  rcases (mem_closedBall_zero_iff.1 (S.subset_closedBall hz)).lt_or_eq with h1 | h1
  · exact .inl (mem_ball_zero_iff.2 h1)
  · obtain ⟨r, hr, h2⟩ := exists_radial S
    obtain ⟨b, hb, h3⟩ := (h2 z (by linarith) h1.le).1 hz
    rw [h1, Complex.ofReal_one, one_mul] at h3
    exact .inr (h3 ▸ hb)

/-- A homeomorphism that keeps the diameter and the small disc, and fixes the points far from the
centre, has a trivial trace. -/
theorem map_traceIso_smallDisc {T : DiskCob3 {-1, 1}} (hT : AddsDisc diameter T smallDisc)
    {g : ℂ ≃ₜ ℂ} (hg : Carries g T T) (hg1 : ∀ z, 1 / 2 ≤ ‖z‖ → g z = z)
    (hgD : g '' smallDisc = smallDisc) :
    (proj {-1, 1}).map (traceIso hg).hom = 𝟙 _ := by
  have hB : ({-1, 1} : Set ℂ).Finite := (finite_singleton 1).insert _
  have hgf : g '' frontier smallDisc = frontier smallDisc := by rw [g.image_frontier, hgD]
  -- the diameter and the detour are kept
  have hgS : Carries g diameter diameter := by
    refine ⟨hg.isInner, ?_⟩
    have h1 : diameter.curve = T.curve \ frontier smallDisc := by
      rw [hT.curve_eq, union_sdiff_right]
      exact (hT.disjoint.mono_right hT.frontier_subset).sdiff_eq_left.symm
    rw [h1, image_sdiff g.injective, hg.image_eq, hgf]
  obtain ⟨J, k, hk, hJ⟩ := exists_detour
  have hgJ : Carries g J J := by
    refine ⟨hg.isInner, (image_congr fun z hz => hg1 z ?_).trans (image_id _)⟩
    by_contra! h
    have h1 := ((hJ z).1 hz).2
    rw [tent] at h1
    linarith [add_abs_lt_of_norm_lt h, le_max_right 0 (3 / 4 - |z.re|)]
  have hgim : ∀ z, (g z).im = 0 ↔ z.im = 0 := fun z => by
    rcases le_or_gt ‖z‖ 1 with h | h
    · have h1 := hgS.mem_iff (g z)
      rwa [g.symm_apply_apply, mem_diameter, mem_diameter, and_iff_right h,
        and_iff_right (hg.isInner.norm_le_one h)] at h1
    · rw [hg1 z (by linarith)]
  have hS := isCircleFree_of_isArc isArc_diameter
  have tS := hS.trace_self_hom hgS
  have tJ := (isCircleFree_of_isArc (isArc_of_forall_mem_iff hJ)).trace_self_hom hgJ
  -- the trace keeps the death and the flat surface
  have h2 : (traceIso hg).hom ≫ hT.death = hT.death := by
    have hD : ∀ {D} (h : AddsDisc diameter T D), D = smallDisc → h.death = hT.death := by
      rintro _ h rfl
      rfl
    have := traceIso_hom_comp_move hg hgS hT.death
    rwa [tS, Category.comp_id, hT.move_death, hD _ hgD] at this
  set R : T ⟶ J := homMk _ (isCobordism_ringSurface hT hJ) with hR
  have h3 : (traceIso hg).hom ≫ R = R := by
    have := traceIso_hom_comp_move hg hgJ R
    rw [tJ, Category.comp_id, hR, hg.isInner.isTrack_prod.move_homMk] at this
    simpa only [image_ringSurface hg1 hgim hgD] using this
  -- the birth and the flat surface are an isomorphism
  have h4 : hT.birth ≫ R = (traceIso hk).hom := by
    have h5 : (traceIso hk).hom = discs hB diameter J := by
      rw [← discs_comp_traceIso_hom hB hk, ← id_eq_discs hB hS, Category.id_comp]
    rw [h5, hR, AddsDisc.birth, homMk_comp_homMk, homMk_eq_discs]
    exact .of_homeomorph (nonempty_homeomorph_stack_ringSurface hT hJ).some
  -- the neck relation
  obtain ⟨a, c, hac⟩ := hT.id_eq_add ⟨0, by simp [mem_diameter]⟩
  set ε := (proj {-1, 1}).map (traceIso hg).hom - 𝟙 _ with hε
  have h5 : ε ≫ (proj {-1, 1}).map hT.death = 0 := by
    rw [hε, Preadditive.sub_comp, Category.id_comp, ← Functor.map_comp, h2, sub_self]
  have h6 : ε ≫ (proj {-1, 1}).map R = 0 := by
    rw [hε, Preadditive.sub_comp, Category.id_comp, ← Functor.map_comp, h3, sub_self]
  have h7 : ε = ε ≫ a ≫ (proj {-1, 1}).map hT.birth := by
    conv_lhs => rw [← Category.comp_id ε, hac, Preadditive.comp_add, reassoc_of% h5]
    simp
  have h8 : ε ≫ a = 0 := by
    rw [h7, Category.assoc, Category.assoc, ← Functor.map_comp, h4] at h6
    rw [← cancel_mono ((proj {-1, 1}).map (traceIso hk).hom), Category.assoc, h6, Limits.zero_comp]
  rw [← sub_eq_zero, ← hε, h7, reassoc_of% h8, Limits.zero_comp]

/-- A disc above the diameter is carried to the small disc by a homeomorphism that keeps the
diameter and carries a given smaller disc into the disc of radius `1 / 2`. -/
theorem exists_carries_smallDisc {T : DiskCob3 {-1, 1}} {D : Set ℂ} (hT : AddsDisc diameter T D)
    (hD : ∀ z ∈ D, 0 < z.im) {r : ℝ} (hr : r < 1) : ∃ h : ℂ ≃ₜ ℂ, Carries h diameter diameter ∧
      h '' D = smallDisc ∧ ∀ z, 1 / 2 ≤ ‖h z‖ → r < ‖z‖ := by
  obtain ⟨r', hr', hDr⟩ := exists_lt_subset_ball hT.isClosed hT.subset
  have hR : max r r' < 1 := max_lt hr hr'
  set σ := stretch hR with hσ
  have hσ1 : ∀ w : ℂ, ‖w‖ ≤ max r r' → σ w = (2⁻¹ : ℝ) * w := fun w hw => by
    rw [hσ, stretch_apply, stretchFactor_of_le hR (by norm_num) hw]
  have hσim : ∀ w : ℂ, (σ w).im = stretchFactor (max r r') 2⁻¹ ‖w‖ * w.im := fun w => by
    rw [hσ, stretch_apply, Complex.im_ofReal_mul]
  have hσpos : ∀ w : ℂ, 0 < stretchFactor (max r r') 2⁻¹ ‖w‖ := fun w =>
    (by norm_num : (0 : ℝ) < 2⁻¹).trans_le le_stretchFactor
  have hσi : IsInner σ := (isTrack_stretchTrack hR).isInner_right
  have hσS : Carries σ diameter diameter := by
    refine ⟨hσi, ?_⟩
    ext z
    obtain ⟨w, rfl⟩ := σ.surjective z
    rw [σ.injective.mem_set_image, mem_diameter, mem_diameter, hσim,
      mul_eq_zero_iff_left (hσpos w).ne']
    refine and_congr_left fun _ => ⟨hσi.norm_le_one, fun h => ?_⟩
    simpa using hσi.symm.norm_le_one h
  -- the shrunk disc is moved to the small disc
  set U : Set ℂ := {z | 0 < z.im} ∩ ball 0 (1 / 2) with hU
  obtain ⟨f, hf⟩ := hT.isDisc
  have h1 : (fun w : ℂ => Complex.I / 4 + (1 / 8 : ℝ) • w) '' closedBall 0 1 = smallDisc :=
    (image_image _ _ _).symm.trans (affinity_unitClosedBall (by norm_num) _)
  have h2 : (σ ∘ f) '' closedBall 0 1 = σ '' D := by rw [image_comp, hf]
  obtain ⟨m, hm, hmD⟩ := Jordan.exists_homeomorph_image_disc_eq (U := U) (γ := σ ∘ f)
    (γ' := fun w : ℂ => Complex.I / 4 + (1 / 8 : ℝ) • w)
    ((isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball)
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
    (σ.continuous.comp f.continuous).continuousOn (σ.injective.comp f.injective).injOn (by
      rw [h2]
      rintro _ ⟨z, hz, rfl⟩
      have h3 := mem_ball_zero_iff.1 (hDr hz)
      refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
      · rw [mem_ofPred_eq, hσim]
        exact mul_pos (hσpos z) (hD z hz)
      · rw [hσ1 z (h3.le.trans (le_max_right _ _)), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
        linarith) (by fun_prop) (fun w _ w' _ h => by simpa using h) (by
      rw [h1]
      intro z hz
      exact ⟨(bounds_of_mem_smallDisc hz).1, closedBall_subset_ball' (by norm_num) hz⟩)
  rw [h2, h1] at hmD
  refine ⟨σ.trans m, hσS.trans ⟨⟨1 / 2, by norm_num, fun z hz => hm z fun h => ?_⟩, ?_⟩, ?_,
    fun z hz => ?_⟩
  · linarith [mem_ball_zero_iff.1 h.2]
  · refine (image_congr fun z hz => hm z fun h => ?_).trans (image_id _)
    exact h.1.ne' hz.2
  · rw [← hmD, ← image_comp]
    rfl
  · by_contra! h
    have h3 : m (σ z) = σ z := m.injective (hm _ fun h => not_lt.2 hz (mem_ball_zero_iff.1 h.2))
    have h4 : (σ.trans m) z = (2⁻¹ : ℝ) * z := h3.trans (hσ1 z (h.trans (le_max_left _ _)))
    rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hz
    linarith

theorem traceIso_hom_eq_id {B : Set ℂ} {S : DiskCob3 B} {g : ℂ ≃ₜ ℂ} (hg : Carries g S S)
    (h : g = Homeomorph.refl ℂ) : (traceIso hg).hom = 𝟙 S := by
  subst h
  rw [traceIso_hom, move_refl]

/-- **A circle above the diameter is rigid**: a homeomorphism that keeps the diameter and the disc
has a trivial trace modulo the local relations. -/
theorem map_traceIso_of_im_pos {T : DiskCob3 {-1, 1}} {D : Set ℂ} (hT : AddsDisc diameter T D)
    (hD : ∀ z ∈ D, 0 < z.im) {g : ℂ ≃ₜ ℂ} (hg : Carries g T T) (hgD : g '' D = D) :
    (proj {-1, 1}).map (traceIso hg).hom = 𝟙 _ := by
  obtain ⟨r, hr, hgr⟩ := hg.isInner
  obtain ⟨h, hh, hhD, hhr⟩ := exists_carries_smallDisc hT hD hr
  obtain ⟨T', hT'⟩ := hh.isInner.exists_carries T
  have hA : AddsDisc diameter T' smallDisc := hhD ▸ hT.image hh hT'
  have h1 := map_traceIso_smallDisc hA ((hT'.symm.trans hg).trans hT') (fun z hz => ?_) ?_
  · have h2 : (traceIso hT').hom ≫ (traceIso hT'.symm).hom = 𝟙 T := by
      rw [traceIso_hom_comp_traceIso_hom, traceIso_hom_eq_id _ h.self_trans_symm]
    rw [← traceIso_hom_comp_traceIso_hom (hT'.symm.trans hg) hT',
      ← traceIso_hom_comp_traceIso_hom hT'.symm hg] at h1
    have h3 : (traceIso hg).hom = (traceIso hT').hom ≫
        (((traceIso hT'.symm).hom ≫ (traceIso hg).hom) ≫ (traceIso hT').hom) ≫
          (traceIso hT'.symm).hom := by
      simp only [Category.assoc, h2, Category.comp_id, reassoc_of% h2]
    rw [h3, Functor.map_comp, Functor.map_comp _ _ (traceIso hT'.symm).hom, h1, Category.id_comp,
      ← Functor.map_comp, h2, (proj {-1, 1}).map_id]
  · have h2 := hhr (h.symm z) (by rwa [h.apply_symm_apply])
    change h (g (h.symm z)) = z
    rw [hgr _ h2, h.apply_symm_apply]
  · change (h ∘ g ∘ h.symm) '' smallDisc = smallDisc
    rw [image_comp, image_comp, ← hhD, ← image_comp h.symm, h.symm_comp_self, image_id, hgD]

variable {B : Set ℂ} {S T : DiskCob3 B} {D : Set ℂ} {g k : ℂ ≃ₜ ℂ}

/-- Through a window in which it is a strand, a smoothing is the diameter plugged into the rest. -/
theorem plugs_diameter (hg : g '' closedBall 0 1 ⊆ ball 0 1)
    (hS : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ S.curve ↔ z.im = 0) :
    Plugs g (S.curve \ g '' ball 0 1) diameter S := by
  refine ⟨hg, disjoint_sdiff_left, Subset.antisymm (fun z hz => ?_) (union_subset sdiff_subset ?_)⟩
  · by_cases h : z ∈ g '' ball 0 1
    · obtain ⟨w, hw, rfl⟩ := h
      exact .inr ⟨w, ⟨(mem_ball_zero_iff.1 hw).le, (hS w (ball_subset_closedBall hw)).1 hz⟩, rfl⟩
    · exact .inl ⟨hz, h⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hS w (mem_closedBall_zero_iff.2 hw.1)).2 hw.2

theorem AddsDisc.map_traceIso_eq_id_of_im_pos (h : AddsDisc S T D)
    (hg : g '' closedBall 0 1 ⊆ ball 0 1)
    (hS : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ S.curve ↔ z.im = 0) (hD : D ⊆ g '' ball 0 1)
    (hDg : ∀ z, g z ∈ D → 0 < z.im) (hk : ∃ r < 1, ∀ z ∉ g '' closedBall 0 r, k z = z)
    (hT : Carries k T T) (hkD : k '' D = D) : (proj B).map (traceIso hT).hom = 𝟙 _ := by
  have hPS := plugs_diameter hg hS
  have hDm : ∀ {z}, z ∈ g.symm '' D ↔ g z ∈ D := fun {z} => by
    rw [g.symm.image_eq_preimage_symm]
    rfl
  obtain ⟨f, hf⟩ := h.isDisc
  have h1 : f.trans g.symm '' closedBall 0 1 = g.symm '' D := by
    rw [← hf, ← image_comp]
    rfl
  -- the strand and the circle in the standard disc
  obtain ⟨T₀, hT₀⟩ := exists_addsDisc diameter (f.trans g.symm) (by
    rw [h1]
    intro z hz
    obtain ⟨w, hw, e⟩ := hD (hDm.1 hz)
    rwa [← g.injective e]) (disjoint_left.2 fun z hz hz' =>
      (hDg z (hDm.1 (h1 ▸ hz'))).ne' hz.2)
  rw [h1] at hT₀
  have hPT : Plugs g (S.curve \ g '' ball 0 1) T₀ T := by
    refine ⟨hg, hPS.disjoint, ?_⟩
    rw [h.curve_eq, hT₀.curve_eq, image_union, g.image_frontier, ← image_comp, g.self_comp_symm,
      image_id, ← union_assoc, ← hPS.curve_eq]
  -- the homeomorphism of the standard disc
  obtain ⟨r, hr, hk⟩ := hk
  set m : ℂ ≃ₜ ℂ := (g.trans k).trans g.symm with hm
  have hgm : ∀ z, g (m z) = k (g z) := fun z => g.apply_symm_apply _
  have hm0 : conj g m = k := by
    ext z
    rw [conj_apply, hgm, g.apply_symm_apply]
  have hmr : ∀ z, r < ‖z‖ → m z = z := fun z hz => g.injective <| (hgm z).trans <| hk _ fun h => by
    rw [g.injective.mem_set_image, mem_closedBall_zero_iff] at h
    linarith
  have hmi : IsInner m := ⟨r, hr, hmr⟩
  have hmT : Carries m T₀ T₀ := by
    refine ⟨hmi, ?_⟩
    have h2 : ∀ z, ‖z‖ < 1 → (z ∈ T₀.curve ↔ g z ∈ T.curve) := fun z hz => by
      rw [hPT.mem_iff, g.symm_apply_apply]
      exact (or_iff_left fun h => h.2 (mem_image_of_mem g (mem_ball_zero_iff.2 hz))).symm
    ext w
    obtain ⟨z, rfl⟩ := m.surjective w
    rw [m.injective.mem_set_image]
    rcases lt_or_ge ‖z‖ 1 with h3 | h3
    · rw [h2 z h3, h2 _ (hmi.norm_lt_one h3), hgm, hT.mem_iff (k _), k.symm_apply_apply]
    · rw [hmr z (by linarith)]
  have h2 := map_traceIso_of_im_pos hT₀ (fun z hz => hDg z (hDm.1 hz)) hmT (by
    rw [← image_comp]
    conv_rhs => rw [← hkD, ← image_comp]
    exact image_congr fun z _ => congrArg (fun w => g.symm (k w)) (g.apply_symm_apply z))
  have h3 := plug_traceIso_hom hPT hmT hPT
  have h4 : ∀ {k'} (h : Carries k' T T), k' = k → (traceIso h).hom = (traceIso hT).hom := by
    rintro _ _ rfl
    rfl
  rw [h4 _ hm0] at h3
  rw [← h3, ← DiskCob3l.plug_map, h2, DiskCob3l.plug_id]

/-- **A circle beside a strand is rigid.**  Through a window `g` the smoothing `S` is a strand, and
the disc `D` lies in this window, off the strand.  A homeomorphism that moves only points of the
window and keeps `S` and `D` has a trivial trace modulo the local relations. -/
theorem AddsDisc.map_traceIso_eq_id (h : AddsDisc S T D) (hg : g '' closedBall 0 1 ⊆ ball 0 1)
    (hS : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ S.curve ↔ z.im = 0) (hD : D ⊆ g '' ball 0 1)
    (hk : ∃ r < 1, ∀ z ∉ g '' closedBall 0 r, k z = z) (hT : Carries k T T) (hkD : k '' D = D) :
    (proj B).map (traceIso hT).hom = 𝟙 _ := by
  have h1 : IsPreconnected (g.symm '' D) := by
    obtain ⟨f, rfl⟩ := h.isDisc
    exact ((convex_closedBall 0 1).isPreconnected.image f f.continuous.continuousOn).image g.symm
      g.symm.continuous.continuousOn
  have hDm : ∀ {z}, z ∈ g.symm '' D ↔ g z ∈ D := fun {z} => by
    rw [g.symm.image_eq_preimage_symm]
    rfl
  have h2 : ∀ z ∈ g.symm '' D, z.im ≠ 0 := fun z hz h3 => by
    obtain ⟨w, hw, e⟩ := hD (hDm.1 hz)
    rw [g.injective e] at hw
    exact disjoint_left.1 h.disjoint ((hS z (ball_subset_closedBall hw)).2 h3) (hDm.1 hz)
  by_cases h3 : ∀ z ∈ g.symm '' D, 0 < z.im
  · exact h.map_traceIso_eq_id_of_im_pos hg hS hD (fun z hz => h3 z (hDm.2 hz)) hk hT hkD
  push Not at h3
  obtain ⟨w, hw, hw0⟩ := h3
  -- the disc lies below the strand: the window is turned over
  let c : ℂ ≃ₜ ℂ := Complex.conjLIE.toHomeomorph
  have hc : ∀ r, c.trans g '' closedBall 0 r = g '' closedBall 0 r := fun r => by
    have := Complex.conjLIE.image_closedBall 0 r
    rw [map_zero] at this
    conv_rhs => rw [← this, ← image_comp]
    rfl
  have hc' : c.trans g '' ball 0 1 = g '' ball 0 1 := by
    have := Complex.conjLIE.image_ball 0 1
    rw [map_zero] at this
    conv_rhs => rw [← this, ← image_comp]
    rfl
  have hcim : ∀ z, (c z).im = -z.im := Complex.conj_im
  refine h.map_traceIso_eq_id_of_im_pos (g := c.trans g) ((hc 1).trans_subset hg) (fun z hz => ?_)
    (hc' ▸ hD) (fun z hz => ?_) (by simpa only [hc] using hk) hT hkD
  · have h4 := hS (c z) (by simpa [c] using hz)
    rwa [hcim, neg_eq_zero] at h4
  · by_contra! h4
    obtain ⟨v, hv, hv0⟩ := h1.intermediate_value hw (hDm.2 hz) Complex.continuous_im.continuousOn
      ⟨hw0, (neg_nonneg.2 h4).trans_eq (hcim z).symm⟩
    exact h2 v hv hv0

end BarNatan.DiskCob3
