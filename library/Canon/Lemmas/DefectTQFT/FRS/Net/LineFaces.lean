/-
Cutting planes along closed lines.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Jordan.SchoenfliesTheorem
import Canon.Lemmas.Jordan.Theta

/-!
# Faces cut by arcs

A line closed in the plane leaves planes: the inversion about a point of one side makes the other
side the inside of a Jordan curve.  So, if all components of the complement of a closed set are
planes, they still are after adding an arc with ends in the set and finitely many points in it
(`DefectTQFT.Net.planeFaces_union_arc`).
-/

open Set Metric Topology Filter

namespace DefectTQFT.Net

noncomputable section

/-- The inside of a Jordan curve is a plane. -/
theorem nonempty_homeomorph_inside {J : Set ℂ} (hJ : Jordan.IsJordanCurve J) :
    Nonempty (Jordan.inside J ≃ₜ ℂ) := by
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  have hball : Ψ '' Jordan.inside J = ball 0 1 := by
    rw [← Jordan.inside_image, hΨ, Jordan.inside_sphere one_pos]
  exact ⟨((Ψ.image _).trans (Homeomorph.setCongr hball)).trans Homeomorph.unitBall.symm⟩

/-- A line through the plane, read about a point off it, with the point at infinity, is a Jordan
curve. -/
theorem isJordanCurve_line {f : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Ioo a b))
    (hinj : InjOn f (Ioo a b)) (hproper : ∀ K, IsCompact K → IsCompact (Ioo a b ∩ f ⁻¹' K))
    {q : ℂ} (hq : q ∉ f '' Ioo a b) :
    Jordan.IsJordanCurve (insert 0 ((fun z => (z - q)⁻¹) '' (f '' Ioo a b))) := by
  classical
  set g : ℝ → ℂ := fun t => if t ∈ Ioo a b then (f t - q)⁻¹ else 0
  have hin : ∀ t ∈ Ioo a b, g t = (f t - q)⁻¹ := fun t ht => if_pos ht
  have hout : ∀ t ∉ Ioo a b, g t = 0 := fun t ht => if_neg ht
  have hne : ∀ t ∈ Ioo a b, f t - q ≠ 0 := fun t ht h => hq ⟨t, ht, sub_eq_zero.1 h⟩
  have hgc : ContinuousOn g (Icc a b) := by
    intro t ht
    by_cases hto : t ∈ Ioo a b
    · refine ((((hf.continuousAt (isOpen_Ioo.mem_nhds hto)).sub continuousAt_const).inv₀
        (hne t hto)).congr ?_).continuousWithinAt
      filter_upwards [isOpen_Ioo.mem_nhds hto] with s hs
      exact (hin s hs).symm
    · rw [ContinuousWithinAt, hout t hto, Metric.tendsto_nhds]
      intro ε hε
      set C := Ioo a b ∩ f ⁻¹' closedBall q ε⁻¹
      have hC : IsClosed C := (hproper _ (isCompact_closedBall q ε⁻¹)).isClosed
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (hC.isOpen_compl.mem_nhds fun h => hto h.1)] with s hs
      by_cases hso : s ∈ Ioo a b
      · rw [hin s hso, dist_zero_right, norm_inv]
        refine inv_lt_of_inv_lt₀ hε (not_le.1 fun h => hs ⟨hso, ?_⟩)
        rwa [mem_preimage, mem_closedBall, dist_eq_norm]
      · rw [hout s hso, dist_self]
        exact hε
  have hga : g a = 0 := hout a fun h => lt_irrefl _ h.1
  have hgb : g b = 0 := hout b fun h => lt_irrefl _ h.2
  have hab' : a + (b - a) = b := by ring
  have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  have hgi : InjOn g (Ico a b) := by
    intro s hs t ht e
    rcases hs.1.eq_or_lt with rfl | hs1 <;> rcases ht.1.eq_or_lt with rfl | ht1
    · rfl
    · rw [hga, hin t ⟨ht1, ht.2⟩, eq_comm, inv_eq_zero] at e
      exact absurd e (hne t ⟨ht1, ht.2⟩)
    · rw [hga, hin s ⟨hs1, hs.2⟩, inv_eq_zero] at e
      exact absurd e (hne s ⟨hs1, hs.2⟩)
    · rw [hin s ⟨hs1, hs.2⟩, hin t ⟨ht1, ht.2⟩] at e
      exact hinj ⟨hs1, hs.2⟩ ⟨ht1, ht.2⟩ (sub_left_injective (inv_injective e))
  set F : AddCircle (b - a) → ℂ := AddCircle.liftIco (b - a) a g with hF
  have hcoe : ∀ t ∈ Ico a b, F (t : AddCircle (b - a)) = g t := fun t ht =>
    AddCircle.liftIco_coe_apply (by rwa [hab'])
  have hsurj : ∀ x : AddCircle (b - a), ∃ t ∈ Ico a b, (t : AddCircle (b - a)) = x := fun x => by
    have := Set.eq_univ_iff_forall.1 (AddCircle.coe_image_Ico_eq (b - a) a) x
    rwa [hab'] at this
  refine ⟨F ∘ (AddCircle.homeomorphCircle (sub_pos.2 hab).ne').symm, ?_, ?_, ?_⟩
  · exact (AddCircle.liftIco_continuous (by rw [hab', hga, hgb]) (by rwa [hab'])).comp
      (Homeomorph.continuous _)
  · refine Function.Injective.comp (fun x y e => ?_) (Homeomorph.injective _)
    obtain ⟨s, hs, rfl⟩ := hsurj x
    obtain ⟨t, ht, rfl⟩ := hsurj y
    rw [hcoe s hs, hcoe t ht] at e
    rw [hgi hs ht e]
  · rw [range_comp, (Homeomorph.surjective _).range_eq, image_univ]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hsurj x
      rw [hcoe t ht]
      by_cases h : t ∈ Ioo a b
      · exact Or.inr ⟨f t, mem_image_of_mem f h, (hin t h).symm⟩
      · exact Or.inl (hout t h)
    · rintro w (rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
      · exact ⟨_, (hcoe a ⟨le_rfl, hab⟩).trans hga⟩
      · exact ⟨_, (hcoe t ⟨ht.1.le, ht.2⟩).trans (hin t ht)⟩

/-- **A closed line leaves planes.** -/
theorem nonempty_homeomorph_compl_line {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioo a b)) (hinj : InjOn f (Ioo a b))
    (hproper : ∀ K, IsCompact K → IsCompact (Ioo a b ∩ f ⁻¹' K)) {x : ℂ}
    (hx : x ∉ f '' Ioo a b) :
    Nonempty (connectedComponentIn (f '' Ioo a b)ᶜ x ≃ₜ ℂ) := by
  set L := f '' Ioo a b
  set κ : ℂ → ℂ → ℂ := fun q w => q + w⁻¹
  have hκc : ∀ q (S : Set ℂ), (0 : ℂ) ∉ S → ContinuousOn (κ q) S := fun q S h =>
    continuousOn_const.add (continuousOn_id.inv₀ fun w hw (he : w = 0) => h (he ▸ hw))
  have hκL : ∀ q w, w ≠ 0 → w ∉ insert 0 ((fun z => (z - q)⁻¹) '' L) → κ q w ∉ L :=
    fun q w hw hwJ hL => hwJ (Or.inr ⟨_, hL, by simp [κ]⟩)
  have hJ : ∀ q, q ∉ L → Jordan.IsJordanCurve (insert 0 ((fun z => (z - q)⁻¹) '' L)) :=
    fun q hq => isJordanCurve_line hab hf hinj hproper hq
  have h0 : ∀ q, (0 : ℂ) ∈ insert 0 ((fun z => (z - q)⁻¹) '' L) := fun q => mem_insert _ _
  -- the large points are outside
  have hlarge : ∀ q, q ∉ L → ∃ R > 0, ∀ w : ℂ, R < ‖w‖ →
      w ∈ Jordan.outside (insert 0 ((fun z => (z - q)⁻¹) '' L)) := fun q hq => by
    obtain ⟨R, hR⟩ := (hJ q hq).isCompact.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max R 1, lt_max_of_lt_right one_pos, fun w hw =>
      Jordan.compl_closedBall_subset_outside hR ?_⟩
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    exact (le_max_left _ _).trans_lt hw
  -- a point on the other side of `x`
  obtain ⟨q, hqL, hqx⟩ : ∃ q ∉ L, q ∉ connectedComponentIn Lᶜ x := by
    set J := insert 0 ((fun z => (z - x)⁻¹) '' L)
    obtain ⟨w, hw⟩ := (hJ x hx).isConnected_inside.nonempty
    have hw0 : w ≠ 0 := fun h => hw.1 (h ▸ h0 x)
    refine ⟨κ x w, hκL x w hw0 hw.1, fun hmem => ?_⟩
    set A := {z : ℂ | z ≠ x ∧ (z - x)⁻¹ ∈ Jordan.inside J}
    set B := {z : ℂ | z ≠ x → (z - x)⁻¹ ∈ Jordan.outside J}
    have hinv : ContinuousOn (fun z => (z - x)⁻¹) {x}ᶜ :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.2 hz
    have hA : IsOpen A :=
      hinv.isOpen_inter_preimage isOpen_compl_singleton (hJ x hx).isOpen_inside
    have hB : IsOpen B := by
      refine isOpen_iff_mem_nhds.2 fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx
        obtain ⟨R, hR, hRo⟩ := hlarge z hx
        refine mem_of_superset (ball_mem_nhds z (inv_pos.2 hR)) fun y hy hyz => hRo _ ?_
        rw [norm_inv, lt_inv_comm₀ hR (norm_pos_iff.2 (sub_ne_zero.2 hyz)), ← dist_eq_norm]
        exact hy
      · refine mem_of_superset ((hinv.isOpen_inter_preimage isOpen_compl_singleton
          (hJ x hx).isOpen_outside).mem_nhds ⟨hzx, hz hzx⟩) fun y hy _ => hy.2
    have hAB : Disjoint A B := disjoint_left.2 fun z hzA hzB =>
      (Jordan.disjoint_inside_outside J).notMem_of_mem_left hzA.2 (hzB hzA.1)
    have hcov : connectedComponentIn Lᶜ x ⊆ A ∪ B := fun z hz => by
      by_cases hzx : z = x
      · exact Or.inr fun h => absurd hzx h
      have hzJ : (z - x)⁻¹ ∉ J := by
        rintro (h | ⟨y, hy, he⟩)
        · exact hzx (sub_eq_zero.1 (inv_eq_zero.1 h))
        · exact connectedComponentIn_subset _ _ hz
            (sub_left_injective (inv_injective he) ▸ hy)
      rcases Jordan.mem_inside_or_mem_outside hzJ with h | h
      exacts [Or.inl ⟨hzx, h⟩, Or.inr fun _ => h]
    have hsub := isPreconnected_connectedComponentIn.subset_right_of_subset_union hA hB hAB hcov
      ⟨x, mem_connectedComponentIn hx, fun h => absurd rfl h⟩ hmem
    have hκne : κ x w ≠ x := by simp [κ, hw0]
    exact (Jordan.disjoint_inside_outside J).notMem_of_mem_left hw
      (by simpa [κ] using hsub hκne)
  set C := connectedComponentIn Lᶜ x with hC
  set J := insert 0 ((fun z => (z - q)⁻¹) '' L) with hJdef
  have hCne : ∀ z ∈ C, z - q ≠ 0 := fun z hz h => hqx (sub_eq_zero.1 h ▸ hz)
  have hιc : ContinuousOn (fun z => (z - q)⁻¹) C :=
    (continuousOn_id.sub continuousOn_const).inv₀ hCne
  have hCJ : Disjoint ((fun z => (z - q)⁻¹) '' C) J := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ (h | ⟨y, hy, he⟩)
    · exact hCne z hz (inv_eq_zero.1 h)
    · exact connectedComponentIn_subset _ _ hz (sub_left_injective (inv_injective he) ▸ hy)
  have hCc : IsPreconnected ((fun z => (z - q)⁻¹) '' C) :=
    isPreconnected_connectedComponentIn.image _ hιc
  -- it is not outside, where `q` is adherent
  have hin : (fun z => (z - q)⁻¹) '' C ⊆ Jordan.inside J := by
    have hxC : (x - q)⁻¹ ∈ (fun z => (z - q)⁻¹) '' C :=
      ⟨x, mem_connectedComponentIn hx, rfl⟩
    rcases Jordan.mem_inside_or_mem_outside (hCJ.notMem_of_mem_left hxC) with h | h
    · exact Jordan.subset_inside_of_isPreconnected hCc hCJ hxC h
    exfalso
    set S := κ q '' Jordan.outside J
    have hSc : IsPreconnected S :=
      (hJ q hqL).isConnected_outside.isPreconnected.image _
        (hκc q _ fun h0' => h0'.1 (h0 q))
    have hqS : q ∈ closure S := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨R, hR, hRo⟩ := hlarge q hqL
      set w : ℂ := ((R + ε⁻¹ + 1 : ℝ) : ℂ)
      have hε' := inv_pos.2 hε
      have hw : ‖w‖ = R + ε⁻¹ + 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine ⟨κ q w, ⟨w, hRo w (by rw [hw]; linarith), rfl⟩, ?_⟩
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_inv, hw]
      exact inv_lt_of_inv_lt₀ hε (by linarith)
    have hS : insert q S ⊆ Lᶜ := by
      rintro z (rfl | ⟨w, hw, rfl⟩)
      exacts [hqL, hκL q w (fun h' => hw.1 (h' ▸ h0 q)) hw.1]
    have hxS : x ∈ insert q S := Or.inr ⟨_, h, by simp [κ]⟩
    exact hqx ((hSc.subset_closure (subset_insert _ _)
      (insert_subset_iff.2 ⟨hqS, subset_closure⟩)).subset_connectedComponentIn hxS hS
      (mem_insert _ _))
  have hback : MapsTo (κ q) (Jordan.inside J) C := by
    intro w hw
    refine ((hJ q hqL).isConnected_inside.isPreconnected.image (κ q)
      (hκc q _ fun h => h.1 (h0 q))).subset_connectedComponentIn
      ⟨(x - q)⁻¹, hin ⟨x, mem_connectedComponentIn hx, rfl⟩, by simp [κ]⟩ ?_
      (mem_image_of_mem _ hw)
    rintro _ ⟨v, hv, rfl⟩
    exact hκL q v (fun h => hv.1 (h ▸ h0 q)) hv.1
  let e : C ≃ₜ Jordan.inside J :=
    { toFun := fun z => ⟨((z : ℂ) - q)⁻¹, hin ⟨z, z.2, rfl⟩⟩
      invFun := fun w => ⟨κ q w, hback w.2⟩
      left_inv := fun z => Subtype.ext (by simp [κ])
      right_inv := fun w => Subtype.ext (by simp [κ])
      continuous_toFun := (hιc.domRestrict).subtype_mk _
      continuous_invFun := ((hκc q _ fun h => h.1 (h0 q)).domRestrict).subtype_mk _ }
  exact ⟨e.trans (nonempty_homeomorph_inside (hJ q hqL)).some⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A face cut by one arc with its ends in the set and the rest off it leaves planes. -/
theorem planeFaces_union_crosscut {G : Set X}
    (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) {α : ℝ → X} {a b : ℝ}
    (hab : a < b) (hα : ContinuousOn α (Icc a b)) (hinj : InjOn α (Ioo a b)) (ha : α a ∈ G)
    (hb : α b ∈ G) (hout : MapsTo α (Ioo a b) Gᶜ) :
    ∀ x ∉ G ∪ α '' Icc a b,
      Nonempty (connectedComponentIn (G ∪ α '' Icc a b)ᶜ x ≃ₜ ℝ × ℝ) := by
  classical
  intro x hx
  set F := connectedComponentIn Gᶜ x
  set G' := G ∪ α '' Icc a b
  have hxG : x ∉ G := fun h => hx (Or.inl h)
  have hsubF : connectedComponentIn G'ᶜ x ⊆ F :=
    connectedComponentIn_mono x (compl_subset_compl.2 subset_union_left)
  have hG' : ∀ y ∈ F, y ∈ G' → y ∈ α '' Ioo a b := by
    rintro y hy (h | ⟨t, ht, rfl⟩)
    · exact absurd h (connectedComponentIn_subset _ _ hy)
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact absurd ha (connectedComponentIn_subset _ _ hy)
    · exact absurd hb (connectedComponentIn_subset _ _ hy)
    · exact mem_image_of_mem α ht'
  by_cases hmeet : (α '' Ioo a b ∩ F).Nonempty
  swap
  · have heq : connectedComponentIn G'ᶜ x = F := Subset.antisymm hsubF
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hxG) fun y hy hy' => hmeet ⟨y, hG' y hy hy', hy⟩)
    rw [heq]
    exact hfaces x hxG
  obtain ⟨h₀⟩ := hfaces x hxG
  set h : F ≃ₜ ℂ := h₀.trans Complex.equivRealProdCLM.toHomeomorph.symm
  have hαF : MapsTo α (Ioo a b) F := by
    obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := hmeet
    intro s hs
    show α s ∈ F
    rw [show F = connectedComponentIn Gᶜ (α t) from connectedComponentIn_eq hy]
    exact (isPreconnected_Ioo.image α (hα.mono Ioo_subset_Icc_self)).subset_connectedComponentIn
      (mem_image_of_mem α ht) hout.image_subset (mem_image_of_mem α hs)
  set f : ℝ → ℂ := fun t => if ht : t ∈ Ioo a b then h ⟨α t, hαF ht⟩ else 0
  have hf : ∀ t (ht : t ∈ Ioo a b), f t = h ⟨α t, hαF ht⟩ := fun t ht => dif_pos ht
  have hfc : ContinuousOn f (Ioo a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (h.continuous.comp (Continuous.subtype_mk
      ((hα.mono Ioo_subset_Icc_self).domRestrict) fun t => hαF t.2)).congr fun t => ?_
    exact (hf t t.2).symm
  have hfi : InjOn f (Ioo a b) := fun s hs t ht e => by
    rw [hf s hs, hf t ht] at e
    exact hinj hs ht (Subtype.mk.inj (h.injective e))
  have hproper : ∀ K, IsCompact K → IsCompact (Ioo a b ∩ f ⁻¹' K) := by
    intro K hK
    set K' : Set X := (fun w => (h.symm w : X)) '' K
    have hK' : IsCompact K' := hK.image (continuous_subtype_val.comp h.symm.continuous)
    have heq : Ioo a b ∩ f ⁻¹' K = Icc a b ∩ α ⁻¹' K' := by
      ext t
      constructor
      · rintro ⟨ht, htK⟩
        exact ⟨Ioo_subset_Icc_self ht, f t, htK, by simp [hf t ht]⟩
      · rintro ⟨ht, w, hw, hwe⟩
        have hG : α t ∉ G :=
          fun hh => connectedComponentIn_subset _ _ (h.symm w).2 (by rwa [← hwe] at hh)
        have ht' : t ∈ Ioo a b := ⟨ht.1.lt_of_ne fun e => hG (e ▸ ha),
          ht.2.lt_of_ne fun e => hG (e ▸ hb)⟩
        refine ⟨ht', show f t ∈ K from ?_⟩
        have h2 : (⟨α t, hαF ht'⟩ : F) = h.symm w := Subtype.ext hwe.symm
        rwa [hf t ht', h2, h.apply_symm_apply]
    rw [heq]
    exact isCompact_Icc.of_isClosed_subset
      (hα.preimage_isClosed_of_isClosed isClosed_Icc hK'.isClosed) inter_subset_left
  set v : ℂ := h ⟨x, mem_connectedComponentIn hxG⟩
  have hv : v ∉ f '' Ioo a b := by
    rintro ⟨t, ht, e⟩
    rw [hf t ht] at e
    exact hx (Or.inr ⟨t, Ioo_subset_Icc_self ht, congrArg Subtype.val (h.injective e)⟩)
  set C := connectedComponentIn (f '' Ioo a b)ᶜ v
  have heq : connectedComponentIn G'ᶜ x = (fun w => (h.symm w : X)) '' C := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · set P : Set F := (↑) ⁻¹' connectedComponentIn G'ᶜ x
      have hP : IsPreconnected P := by
        refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
        rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_self_of_subset_left hsubF]
        exact isPreconnected_connectedComponentIn
      refine ⟨h ⟨y, hsubF hy⟩, (hP.image h h.continuous.continuousOn).subset_connectedComponentIn
        (show v ∈ h '' P from mem_image_of_mem h (mem_connectedComponentIn hx)) ?_
        (mem_image_of_mem h hy), by simp⟩
      rintro _ ⟨p, hp, rfl⟩ ⟨t, ht, e⟩
      rw [hf t ht] at e
      exact connectedComponentIn_subset _ _ hp
        (Or.inr ⟨t, Ioo_subset_Icc_self ht, congrArg Subtype.val (h.injective e)⟩)
    · refine (isPreconnected_connectedComponentIn.image _
        (continuous_subtype_val.comp h.symm.continuous).continuousOn).subset_connectedComponentIn
        ⟨v, mem_connectedComponentIn hv, by simp [v]⟩ ?_
      rintro _ ⟨w, hw, rfl⟩ hwG
      obtain ⟨t, ht, e⟩ := hG' _ (h.symm w).2 hwG
      have h2 : (⟨α t, hαF ht⟩ : F) = h.symm w := Subtype.ext e
      exact connectedComponentIn_subset _ _ hw ⟨t, ht, by rw [hf t ht, h2, h.apply_symm_apply]⟩
  rw [heq]
  obtain ⟨e⟩ := nonempty_homeomorph_compl_line hab hfc hfi hproper hv
  exact ⟨((((IsEmbedding.subtypeVal.comp h.symm.isEmbedding).homeomorphImage C).symm.trans
    e)).trans Complex.equivRealProdCLM.toHomeomorph⟩

/-- **Faces cut by an arc.** A curve, injective between its ends in `G`, with finitely many
parameters in `G`, cuts planes into planes. -/
theorem planeFaces_union_arc {G : Set X}
    (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) {α : ℝ → X} {a b : ℝ}
    (hab : a < b) (hα : ContinuousOn α (Icc a b)) (hinj : InjOn α (Ioo a b)) (ha : α a ∈ G)
    (hb : α b ∈ G) (hfin : (Ioo a b ∩ α ⁻¹' G).Finite) :
    ∀ x ∉ G ∪ α '' Icc a b,
      Nonempty (connectedComponentIn (G ∪ α '' Icc a b)ᶜ x ≃ₜ ℝ × ℝ) := by
  induction hn : hfin.toFinset.card using Nat.strong_induction_on generalizing a b G with
  | _ n ih =>
    by_cases hne : (Ioo a b ∩ α ⁻¹' G).Nonempty
    swap
    · exact planeFaces_union_crosscut hfaces hab hα hinj ha hb fun t ht h => hne ⟨t, ht, h⟩
    obtain ⟨t, ht, htG⟩ := hne
    have hl : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo le_rfl ht.2.le
    have hr : Ioo t b ⊆ Ioo a b := Ioo_subset_Ioo ht.1.le le_rfl
    have hlt : ∀ {s : Set ℝ} (hs : s.Finite), s ⊆ Ioo a b ∩ α ⁻¹' G → t ∉ s →
        hs.toFinset.card < n := fun hs hsub hts => hn ▸ Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (Set.Finite.toFinset_subset_toFinset.2 hsub)).2
        ⟨t, hfin.mem_toFinset.2 ⟨ht, htG⟩, fun e => hts (hs.mem_toFinset.1 e)⟩)
    have hleft : (Ioo a t ∩ α ⁻¹' G).Finite := hfin.subset (inter_subset_inter_left _ hl)
    have h₁ := ih _ (hlt hleft (inter_subset_inter_left _ hl) fun e => lt_irrefl _ e.1.2) hfaces
      ht.1 (hα.mono (Icc_subset_Icc le_rfl ht.2.le)) (hinj.mono hl) ha htG hleft rfl
    have hsame : Ioo t b ∩ α ⁻¹' (G ∪ α '' Icc a t) ⊆ Ioo t b ∩ α ⁻¹' G := by
      rintro s ⟨hs, hsG | ⟨u, hu, hus⟩⟩
      · exact ⟨hs, hsG⟩
      · refine ⟨hs, show α s ∈ G from ?_⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
        · exact hus ▸ ha
        · exact hus ▸ htG
        · linarith [hinj (hl hu') (hr hs) hus, hu'.2, hs.1]
    have hright : (Ioo t b ∩ α ⁻¹' (G ∪ α '' Icc a t)).Finite :=
      (hfin.subset (inter_subset_inter_left _ hr)).subset hsame
    have h₂ := ih _ (hlt hright (hsame.trans (inter_subset_inter_left _ hr))
      fun e => lt_irrefl _ e.1.1) h₁ ht.2 (hα.mono (Icc_subset_Icc ht.1.le le_rfl))
      (hinj.mono hr) (Or.inl htG) (Or.inl hb) hright rfl
    intro x hx
    rw [← Icc_union_Icc_eq_Icc ht.1.le ht.2.le, image_union, ← union_assoc] at hx ⊢
    exact h₂ x hx

end

end DefectTQFT.Net
