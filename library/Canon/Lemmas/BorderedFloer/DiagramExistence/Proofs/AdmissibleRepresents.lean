/-
An admissible diagram of the bordered manifold of a diagram.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Admissibility
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.Manifold3.Hierarchy.BoundaryIsotopy

/-!
# Represented manifolds under isotopies of the β-circles

An isotopy of the surface of a diagram that fixes a disc at the puncture moves the boundary of
the β-handlebody; extended into the handlebody it carries the discs of the β-circles to discs of
the moved circles.  So every bordered manifold with a diagram has an admissible one.

## Main results

* `BorderedFloer.exists_homeomorph_extend_handlebody`: isotopies of the frontier extend.
* `BorderedFloer.AnalyticBorderedDiagram.Represents.withBeta`: the moved diagram represents the
  same manifold.
* `BorderedFloer.AnalyticBorderedDiagram.exists_isAdmissible_represents`: admissible diagrams.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Metric HeegaardFloer

noncomputable section

universe u

namespace BorderedFloer

/-- An isotopy of the part of a space that corresponds to the frontier of a handlebody extends to
a homeomorphism of the space, which keeps that part. -/
theorem exists_homeomorph_extend_handlebody {T : Type*} [TopologicalSpace T] {g : ℕ}
    (f : T ≃ₜ Manifold3.handlebody g) {S : Set T}
    (hS : ∀ x, x ∈ S ↔ (f x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)) (G : I → S ≃ₜ S)
    (hG : Continuous fun p : I × S => G p.1 p.2) (hG0 : ∀ x, G 0 x = x) :
    ∃ ψ : T ≃ₜ T, (∀ x : S, ψ x = G 1 x) ∧ ∀ x, ψ x ∈ S ↔ x ∈ S := by
  have : CompactSpace (Manifold3.handlebody g) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody g)
  have : CompactSpace T := f.symm.compactSpace
  have : T2Space T := f.symm.t2Space
  have hbd : TopManifold.boundary 3 T = S := by
    ext x
    rw [hS, ← TopManifold.mem_boundary_iff_of_mem_openPartialHomeomorph_source
      f.toOpenPartialHomeomorph (mem_univ x), Manifold3.boundary_handlebody]
    rfl
  subst hbd
  obtain ⟨ψ, hψ, -⟩ := TopManifold.exists_homeomorph_of_boundary_isotopy
    (TopManifold.isTopologicalManifold_of_compactSpace
      (Manifold3.exists_halfSpaceChart_of_homeomorph_handlebody f)) G hG hG0 isOpen_univ
    (subset_univ _)
  exact ⟨ψ, hψ, fun x =>
    TopManifold.mem_boundary_iff_of_mem_openPartialHomeomorph_source
      ψ.toOpenPartialHomeomorph (mem_univ x)⟩

namespace AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- An isotopy of the surface that fixes a disc at the puncture, carried to the frontier of the
β-handlebody. -/
theorem exists_homeomorph_ambient {Y : Type*} [TopologicalSpace Y] [T2Space Y] {T : Set Y}
    (hT : IsCompact T) {R : Set Y} (hR : IsClosed R) {i : H.Surface → Y}
    (hi : Topology.IsEmbedding (({H.puncture}ᶜ : Set H.Surface).domRestrict i))
    (hiR : ∀ x, x ≠ H.puncture → i x ∈ T ∧ i x ∉ R) (hTR : T ⊆ i '' {H.puncture}ᶜ ∪ R)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {e : I → H.Surface ≃ₜ H.Surface}
    (he : Continuous fun p : I × H.Surface => e p.1 p.2) (he0 : ∀ x, e 0 x = x)
    (hefix : ∀ t, ∀ x ∈ closure (H.endChart.symm '' ball (0 : ℂ) r), e t x = x) :
    ∃ G : I → T ≃ₜ T, (Continuous fun p : I × T => G p.1 p.2) ∧ (∀ y, G 0 y = y) ∧
      ∀ t (y : T) x, x ≠ H.puncture → (y : Y) = i x → (G t y : Y) = i (e t x) := by
  classical
  obtain ⟨hp, hp0, htgt, -, -⟩ := H.endChart_spec
  set V : Set H.Surface := H.endChart.symm '' ball (0 : ℂ) r
  have hVo : IsOpen V := H.endChart.isOpen_image_symm_of_subset_target isOpen_ball
    (htgt ▸ ball_subset_ball hr.2)
  have hpV : H.puncture ∈ V := ⟨0, mem_ball_self hr.1, by rw [← hp0, H.endChart.left_inv hp]⟩
  have hne : ∀ t {x}, x ≠ H.puncture → e t x ≠ H.puncture := fun t x hx h =>
    hx ((e t).injective (h.trans (hefix t _ (subset_closure hpV)).symm))
  have hinj : InjOn i {H.puncture}ᶜ := fun x hx y hy h => by
    have := hi.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h
    exact congrArg Subtype.val this
  have : Nonempty H.Surface := ⟨H.puncture⟩
  set g : I → Y → Y := fun t y =>
    if y ∈ i '' {H.puncture}ᶜ then i (e t (Function.invFunOn i {H.puncture}ᶜ y)) else y with hg
  have hgi : ∀ t {x}, x ≠ H.puncture → g t (i x) = i (e t x) := fun t x hx => by
    show ite _ _ _ = _
    rw [if_pos (mem_image_of_mem i (show x ∈ ({H.puncture}ᶜ : Set _) from hx)),
      hinj.leftInvOn_invFunOn hx]
  have hgR : ∀ t {y}, y ∉ i '' {H.puncture}ᶜ → g t y = y := fun t y hy => if_neg hy
  have hgT : ∀ t {y}, y ∈ T → g t y ∈ T := fun t y hy => by
    by_cases h : y ∈ i '' {H.puncture}ᶜ
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hgi t hx]
      exact (hiR _ (hne t hx)).1
    · rwa [hgR t h]
  -- the compact part that may move and its complement
  set C : Set H.Surface := Vᶜ
  have hCc : IsCompact C := hVo.isClosed_compl.isCompact
  have hCp : C ⊆ {H.puncture}ᶜ := compl_subset_compl.2 (singleton_subset_iff.2 hpV)
  have hcont_i : ContinuousOn i {H.puncture}ᶜ :=
    continuousOn_iff_continuous_domRestrict.2 hi.continuous
  have hiC : IsClosed (i '' C) := (hCc.image_of_continuousOn (hcont_i.mono hCp)).isClosed
  have hfix : ∀ t, ∀ y ∈ closure (T \ i '' C), g t y = y := fun t y hy => by
    by_cases h : y ∈ i '' {H.puncture}ᶜ
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hgi t hx, hefix t x]
      have hsub : T \ i '' C ⊆ i '' (V ∩ {H.puncture}ᶜ) ∪ R := by
        rintro y ⟨hyT, hyC⟩
        rcases hTR hyT with ⟨z, hz, rfl⟩ | h
        · exact Or.inl ⟨z, ⟨by_contra fun hzV => hyC (mem_image_of_mem i hzV), hz⟩, rfl⟩
        · exact Or.inr h
      have hy' := closure_mono hsub hy
      rw [closure_union, hR.closure_eq] at hy'
      have hy'' : i x ∈ closure (i '' (V ∩ {H.puncture}ᶜ)) :=
        hy'.resolve_right (hiR x hx).2
      have : (⟨x, hx⟩ : ({H.puncture}ᶜ : Set H.Surface)) ∈ closure (Subtype.val ⁻¹' V) := by
        rw [hi.closure_eq_preimage_closure_image, mem_preimage]
        refine closure_mono ?_ hy''
        rintro _ ⟨z, ⟨hzV, hz⟩, rfl⟩
        exact ⟨⟨z, hz⟩, hzV, rfl⟩
      exact continuous_subtype_val.closure_preimage_subset _ this
    · exact hgR t h
  have hgc : ContinuousOn (fun p : I × Y => g p.1 p.2) (univ ×ˢ T) := by
    have hcover : univ ×ˢ T ⊆ (univ : Set I) ×ˢ (i '' C) ∪ univ ×ˢ closure (T \ i '' C) := by
      rintro ⟨t, y⟩ ⟨-, hy⟩
      by_cases h : y ∈ i '' C
      exacts [Or.inl ⟨mem_univ _, h⟩, Or.inr ⟨mem_univ _, subset_closure ⟨hy, h⟩⟩]
    refine (ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hiC)
      (isClosed_univ.prod isClosed_closure)).mono hcover
    · have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
      set q : I × C → ↥((univ : Set I) ×ˢ (i '' C)) :=
        fun p => ⟨(p.1, i p.2), mem_univ _, mem_image_of_mem i p.2.2⟩
      have hiCc : Continuous fun x : C => i x := (hcont_i.mono hCp).domRestrict
      have hq : Continuous q :=
        (continuous_fst.prodMk (hiCc.comp continuous_snd)).subtype_mk _
      have hqs : Function.Surjective q := by
        rintro ⟨⟨t, y⟩, hty⟩
        obtain ⟨x, hx, rfl⟩ := hty.2
        exact ⟨(t, ⟨x, hx⟩), rfl⟩
      rw [continuousOn_iff_continuous_domRestrict,
        (Topology.IsQuotientMap.of_surjective_continuous hqs hq).continuous_iff]
      have : Continuous fun p : I × C => i (e p.1 p.2) := hcont_i.comp_continuous
        (he.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
        fun p => hne p.1 (hCp p.2.2)
      refine this.congr fun p => ?_
      show i (e p.1 p.2) = g p.1 (i p.2)
      rw [hgi _ (hCp p.2.2)]
    · exact continuous_snd.continuousOn.congr fun p hp => hfix p.1 p.2 hp.2
  have hginj : ∀ t, InjOn (g t) T := fun t y _ z _ h => by
    by_cases hy : y ∈ i '' {H.puncture}ᶜ <;> by_cases hz : z ∈ i '' {H.puncture}ᶜ
    · obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨b, hb, rfl⟩ := hz
      rw [hgi t ha, hgi t hb] at h
      rw [(e t).injective (hinj (hne t ha) (hne t hb) h)]
    · obtain ⟨a, ha, rfl⟩ := hy
      rw [hgi t ha, hgR t hz] at h
      exact absurd ⟨_, hne t ha, h⟩ hz
    · obtain ⟨b, hb, rfl⟩ := hz
      rw [hgi t hb, hgR t hy] at h
      exact absurd ⟨_, hne t hb, h.symm⟩ hy
    · rwa [hgR t hy, hgR t hz] at h
  have hgsurj : ∀ t, SurjOn (g t) T T := fun t y hy => by
    by_cases h : y ∈ i '' {H.puncture}ᶜ
    · obtain ⟨x, hx, rfl⟩ := h
      have hx' : (e t).symm x ≠ H.puncture := fun h' => hx (by
        rw [mem_singleton_iff, ← (e t).apply_symm_apply x, h', hefix t _ (subset_closure hpV)])
      exact ⟨i ((e t).symm x), (hiR _ hx').1, by rw [hgi t hx', (e t).apply_symm_apply]⟩
    · exact ⟨y, hy, hgR t h⟩
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  let G : I → T ≃ₜ T := fun t =>
    Continuous.homeoOfEquivCompactToT2
      (f := BijOn.equiv (g t) ⟨fun _ hy => hgT t hy, hginj t, hgsurj t⟩)
      ((hgc.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun y => ⟨mem_univ t, y.2⟩).subtype_mk _)
  refine ⟨G, (hgc.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp
    continuous_snd)) fun p => ⟨mem_univ _, p.2.2⟩).subtype_mk _, fun y => Subtype.ext ?_,
    fun t y x hx h => ?_⟩
  · show g 0 y = y
    by_cases h : (y : Y) ∈ i '' {H.puncture}ᶜ
    · obtain ⟨x, hx, h⟩ := h
      rw [← h, hgi 0 hx, he0]
    · exact hgR 0 h
  · show g t y = _
    rw [h, hgi t hx]

/-- **The moved diagram represents the same manifold.** -/
theorem Represents.withBeta {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y} (h : H.Represents o φ)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {b : Fin H.genus → Circle → H.Surface}
    (hb : (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j) ∧
        Disjoint (range (b j)) (H.endChart.symm '' ball 0 r)) ∧
      Pairwise fun j j' => Disjoint (range (b j)) (range (b j')))
    (ht : (∀ i j s t, H.alpha i s = b j t →
        ((starRingEnd ℂ) (velocity (H.alpha i) s) * velocity (b j) t).im ≠ 0) ∧
      ∀ i j s t, H.arc i s = b j t →
        ((starRingEnd ℂ) (velocity (H.arc i) s) * velocity (b j) t).im ≠ 0)
    (hc : IsConnected ({H.puncture} ∪ ⋃ j, range (b j))ᶜ)
    {e : I → H.Surface ≃ₜ H.Surface} (he : Continuous fun p : I × H.Surface => e p.1 p.2)
    (he0 : ∀ x, e 0 x = x)
    (hefix : ∀ t, ∀ x ∈ closure (H.endChart.symm '' ball (0 : ℂ) r), e t x = x)
    (he1 : ∀ j, e 1 '' range (H.beta j) = range (b j)) :
    (H.withBeta hr b hb ht hc).Represents o φ := by
  obtain ⟨hφ, i, Hα, Hβ, turn, hreg, hemb, hturn, hcont, hun, hint, ⟨hαb, hβb⟩, ⟨fβ, hfβ⟩,
    hfα, hdβ, hdα, hdarc, hco⟩ := h
  set S : Set Y := i '' {H.puncture}ᶜ ∪
    range fun t => φ (PointedMatchedCircle.Surface.markedCircle Z t)
  set disc : Set Y := φ '' PointedMatchedCircle.Surface.markedDisc Z
  have hsub : S ∪ disc ⊆ Hβ :=
    union_subset (fun y hy => (hint.ge hy).2) fun y hy => (hβb.ge hy).1
  set T : Set Hβ := {y | (y : Y) ∈ S ∪ disc}
  have hTc : IsCompact (S ∪ disc) := by
    have : CompactSpace (Manifold3.handlebody H.genus) :=
      isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody _)
    have hT : IsClosed T := by
      rw [show T = fβ ⁻¹' (Subtype.val ⁻¹' frontier (Manifold3.handlebody H.genus)) from
        Set.ext hfβ]
      exact (isClosed_frontier.preimage continuous_subtype_val).preimage fβ.continuous
    have : CompactSpace Hβ := fβ.symm.compactSpace
    have := hT.isCompact.image continuous_subtype_val
    rwa [show Subtype.val '' T = S ∪ disc from
      (Subtype.image_preimage_coe Hβ _).trans (inter_eq_right.2 hsub)] at this
  have hR : IsClosed (range φ) := by
    rw [hφ.isEmbedding_boundary.2]
    exact (𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)
  have hiR : ∀ x, x ≠ H.puncture → i x ∈ S ∪ disc ∧ i x ∉ range φ := fun x hx =>
    ⟨Or.inl (Or.inl (mem_image_of_mem i hx)), fun h' => by
      rw [hφ.isEmbedding_boundary.2] at h'
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hreg x hx).1 h'⟩
  have hTR : S ∪ disc ⊆ i '' {H.puncture}ᶜ ∪ range φ :=
    union_subset (union_subset_union_right _ (range_subset_iff.2 fun t => mem_range_self _))
      ((image_subset_range _ _).trans subset_union_right)
  obtain ⟨G, hG, hG0, hGi⟩ := exists_homeomorph_ambient hTc hR hemb hiR hTR hr he he0 hefix
  let c : T ≃ₜ ↥(S ∪ disc) :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, hsub y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨ψ, hψ, hψT⟩ := exists_homeomorph_extend_handlebody fβ hfβ
    (fun t => c.trans ((G t).trans c.symm))
    (c.symm.continuous.comp (hG.comp (continuous_fst.prodMk (c.continuous.comp continuous_snd))))
    (fun y => by simp [hG0])
  have hne : ∀ j, ∀ x ∈ range (H.beta j), x ≠ H.puncture := fun j x hx h' =>
    disjoint_left.1 (H.circle_spec.1 j).2 hx (h' ▸ H.endChart_spec.1)
  refine ⟨hφ, i, Hα, Hβ, turn, hreg, hemb, hturn, ?_, hun, hint, ⟨hαb, hβb⟩, ⟨fβ, hfβ⟩, hfα,
    fun j => ?_, hdα, hdarc, hco⟩
  · have hmaps : MapsTo (fun v : ℝ × ℝ => (v.1, r * v.2)) (Icc 0 1 ×ˢ Ico 0 1)
        (Icc 0 1 ×ˢ Ico 0 1) := fun v hv =>
      ⟨hv.1, mul_nonneg hr.1.le hv.2.1, (mul_le_of_le_one_left hv.2.1 hr.2).trans_lt hv.2.2⟩
    refine (hcont.comp (by fun_prop) hmaps).congr fun v _ => ?_
    show _ = (if r * v.2 = 0 then _ else _)
    simp only [mul_eq_zero, hr.1.ne', false_or, Complex.ofReal_mul, mul_assoc]
    split_ifs
    · rfl
    · exact congrArg i (H.shrunkChart_symm_apply hr.1.ne' _)
  · obtain ⟨F, hF, hFr, hFm, hFb⟩ := hdβ j
    let F' : closedBall (0 : ℂ) 1 → Hβ := fun z => ψ ⟨F z, hFr (mem_range_self z)⟩
    have hcirc : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∀ x ∈ range (H.beta j), F z = i x →
        (F' z : Y) = i (e 1 x) := fun z hz x hx hzx => by
      let y : T := ⟨⟨F z, hFr (mem_range_self z)⟩, (hFm z).2 hz⟩
      show ((ψ (y : Hβ) : Hβ) : Y) = _
      rw [hψ y]
      exact hGi 1 (c y) x (hne j x hx) hzx
    refine ⟨fun z => F' z, Topology.IsEmbedding.subtypeVal.comp
      (ψ.isEmbedding.comp (hF.codRestrict Hβ fun z => hFr (mem_range_self z))),
      range_subset_iff.2 fun z => (F' z).2, fun z => (hψT _).trans (hFm z), ?_⟩
    show _ = i '' range (b j)
    rw [← he1 j, ← image_comp]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hxz⟩ := hFb.subset (mem_image_of_mem F hz)
      exact ⟨x, hx, (hcirc z hz x hx hxz.symm).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hFb.ge (mem_image_of_mem i hx)
      exact ⟨z, hz, hcirc z hz x hx hzx⟩

/-- **Admissible diagrams.**  For every diagram there is an admissible one that represents every
bordered manifold it represents. -/
theorem exists_isAdmissible_represents (H : AnalyticBorderedDiagram Z) :
    ∃ H' : AnalyticBorderedDiagram Z, H'.IsAdmissible ∧
      ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
        [IsManifold (𝓡∂ 3) ∞ Y] (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y),
        H.Represents o φ → H'.Represents o φ := by
  obtain ⟨b, e, hb, ht, hc, he, he0, hefix, he1, hadm⟩ := H.exists_isotopy_isAdmissible
  refine ⟨_, hadm, fun Y _ _ _ _ o φ h => h.withBeta _ hb ht hc he he0 (fun t x hx => ?_) he1⟩
  exact hefix t x (closure_minimal (image_mono ball_subset_closedBall)
    (H.isClosed_image_closedBall one_half_lt_one) hx)

end AnalyticBorderedDiagram

end BorderedFloer

end
