import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Inversion
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Tree

/-!
# Embeddings of a connected figure extend to the sphere

A continuous injection of a connected figure into a sphere is the restriction of a homeomorphism:
it is one on the disc made of the nodes and a tree of bands, and the other bands are crosscuts of
the outside of this disc.

Route: the sources draw the figures; here the extension is the theorem of Schoenflies with
crosscuts.

## Main results

* `Canon.ShadowRow.RibbonFigure.exists_homeomorph_of_injOn`: the extension.
-/

open Set Metric Topology
open Jordan MarkedSurface OnePoint

noncomputable section

namespace Canon.ShadowRow

namespace RibbonFigure

variable {N B : Type*} [Finite N] [Finite B]

/-- The extension for figures in the plane. -/
theorem exists_sphereHomeomorph_of_injOn (F : RibbonFigure ℂ N B) (hF : F.Connected) (n₀ : N)
    {f : ℂ → ℂ} (hc : ContinuousOn f F.support) (hi : InjOn f F.support) :
    ∃ H : OnePoint ℂ ≃ₜ OnePoint ℂ, ∀ z ∈ F.support, H z = (f z : OnePoint ℂ) := by
  classical
  obtain ⟨P, hT⟩ := F.exists_tree hF n₀
  set T := F.partSupport univ P
  have hTs : T ⊆ F.support := by
    refine union_subset_union (fun z hz => ?_) fun z hz => ?_
    · simp only [mem_iUnion] at hz ⊢
      obtain ⟨n, -, hz⟩ := hz
      exact ⟨n, hz⟩
    · simp only [mem_iUnion] at hz ⊢
      obtain ⟨e, -, hz⟩ := hz
      exact ⟨e, hz⟩
  have hball : F.node n₀ '' ball 0 1 ⊆ T := fun z hz =>
    .inl (mem_iUnion₂.2 ⟨n₀, mem_univ _, image_mono ball_subset_closedBall hz⟩)
  have hball' : f '' (F.node n₀ '' ball 0 1) ⊆ f '' T := image_mono hball
  set o := F.node n₀ 0
  have hnode := (F.continuousOn_node n₀).mono (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
  have hnodei := (F.injOn_node n₀).mono (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
  have ho : o ∈ interior T := mem_interior.2 ⟨_, hball,
    Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball hnode hnodei,
    0, mem_ball_self one_pos, rfl⟩
  have ho' : f o ∈ interior (f '' T) := mem_interior.2 ⟨_, hball', by
    rw [← image_comp]
    exact Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball
      (hc.comp hnode fun z hz => hTs (hball ⟨z, hz, rfl⟩))
      (hi.comp hnodei fun z hz => hTs (hball ⟨z, hz, rfl⟩)),
    o, ⟨0, mem_ball_self one_pos, rfl⟩, rfl⟩
  obtain ⟨hT', hfr⟩ := hT.image (hc.mono hTs) (hi.mono hTs)
  obtain ⟨hJ, hJc⟩ := hT.cell_inversion ho
  obtain ⟨hJ', hJc'⟩ := hT'.cell_inversion ho'
  set J := inversionAt o '' frontier T
  set J' := inversionAt (f o) '' frontier (f '' T)
  -- the boundary map
  set g : ℂ → ℂ := fun w => o + w⁻¹
  have hg : ∀ z, g (inversionAt o z) = z := fun z => inversionAt_symm
  have hofr : f o ∉ frontier (f '' T) := fun h => h.2 ho'
  have hfT : frontier T ⊆ F.support := hT.frontier_subset.trans hTs
  let h₀ : ℂ → ℂ := fun w => inversionAt (f o) (f (g w))
  have hh₀ : ∀ z, h₀ (inversionAt o z) = inversionAt (f o) (f z) := fun z => by simp only [h₀, hg]
  have h₀c : ContinuousOn h₀ J := by
    refine (continuousOn_inversionAt hofr).comp (hc.comp (ContinuousOn.add continuousOn_const
      (continuousOn_id.inv₀ ?_)) ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      simp only [id, inversionAt, ne_eq, inv_eq_zero, sub_eq_zero]
      exact fun e => (e ▸ hz).2 ho
    · rintro _ ⟨z, hz, rfl⟩
      exact hfT (show g (inversionAt o z) ∈ frontier T by rwa [hg])
    · rintro _ ⟨z, hz, rfl⟩
      rw [hfr]
      exact ⟨z, hz, congrArg f (hg z).symm⟩
  have h₀i : InjOn h₀ J := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hh₀, hh₀] at h
    rw [hi (hfT hz) (hfT hw) (injective_inversionAt _ h)]
  have h₀img : h₀ '' J = J' := by
    rw [show J' = inversionAt (f o) '' (f '' frontier T) from by simp only [J', hfr],
      ← image_comp,
      ← image_comp]
    exact image_congr fun z _ => hh₀ z
  -- the other bands
  have hband : ∀ e : {e : B // e ∉ P}, ∀ x ∈ bandDomain, F.band e x ∉ interior T ∧
      (F.band e x ∈ frontier T ↔ x.1 = 0 ∨ x.1 = 1) := by
    intro e x hx
    have hin : F.band e x ∈ T → x.1 = 0 ∨ x.1 = 1 := fun h => by
      obtain ⟨b, hb, -⟩ := F.band_mem_partSupport e.2 hx h
      cases b
      exacts [.inl hb, .inr hb]
    have hend : (x.1 = 0 ∨ x.1 = 1) → F.band e x ∈ frontier T := by
      intro h
      obtain ⟨b, hb⟩ : ∃ b, x.1 = endTime b := h.elim (⟨false, ·⟩) (⟨true, ·⟩)
      rw [show x = (endTime b, x.2) from Prod.ext hb rfl, frontier_eq_closure_inter_closure]
      refine ⟨subset_closure (.inl (mem_iUnion₂.2 ⟨_, mem_univ _, F.end_mem_node e b hx.2⟩)), ?_⟩
      refine F.mem_closure_inner b hx.2 fun s hs hsT => ?_
      obtain ⟨c, hc', -⟩ := F.band_mem_partSupport e.2 (x := (s, x.2))
        ⟨Ioo_subset_Icc_self hs, hx.2⟩ hsT
      cases c <;> simp [endTime] at hc' <;> simp [hc'] at hs
    refine ⟨fun h => ?_, fun h => hin (hT.frontier_subset h), hend⟩
    exact (hend (hin (interior_subset h))).2 h
  let r : {e : B // e ∉ P} → ℝ × ℝ → ℂ := fun e => inversionAt o ∘ F.band e
  let r' : {e : B // e ∉ P} → ℝ × ℝ → ℂ := fun e => inversionAt (f o) ∘ f ∘ F.band e
  have hbs : ∀ e : {e : B // e ∉ P}, MapsTo (F.band e) bandDomain F.support :=
    fun e x hx => F.band_mem_support hx
  have hne : ∀ e : {e : B // e ∉ P}, o ∉ F.band e '' bandDomain := fun e ⟨x, hx, h⟩ =>
    (hband e x hx).1 (h ▸ ho)
  have hband' : ∀ e : {e : B // e ∉ P}, ∀ x ∈ bandDomain, f (F.band e x) ∉ interior (f '' T) ∧
      (f (F.band e x) ∈ frontier (f '' T) ↔ x.1 = 0 ∨ x.1 = 1) := by
    intro e x hx
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨z, hz, hzx⟩ := interior_subset h
      rw [hi (hTs hz) (hbs e hx) hzx] at hz
      have hfz : f (F.band e x) ∈ frontier (f '' T) := hfr.symm.subset
        ⟨_, ⟨subset_closure hz, (hband e x hx).1⟩, rfl⟩
      exact hfz.2 h
    · rw [← (hband e x hx).2, hfr]
      exact ⟨fun ⟨z, hz, hzx⟩ => hi (hfT hz) (hbs e hx) hzx ▸ hz, fun h => ⟨_, h, rfl⟩⟩
  have hne' : ∀ e : {e : B // e ∉ P}, f o ∉ f ∘ F.band e '' bandDomain := fun e ⟨x, hx, h⟩ =>
    (hband' e x hx).1 (by simp only [Function.comp_apply] at h; rw [h]; exact ho')
  have hdisj : ∀ (u : ℂ → ℂ), InjOn u F.support →
      Pairwise fun e e' : {e : B // e ∉ P} =>
        Disjoint ((u ∘ F.band e) '' bandDomain) ((u ∘ F.band e') '' bandDomain) := by
    intro u hu e e' h
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact disjoint_left.1 (F.disjoint_band fun he => h (Subtype.ext he)) ⟨x, hx, rfl⟩
      ⟨y, hy, hu (hbs e' hy) (hbs e hx) hxy⟩
  obtain ⟨K, hKc, hKi, hKimg, hKJ, hKr⟩ := exists_homeomorph_cell_of_bands hJ hJ' h₀c h₀i h₀img
    (r := r) (r' := r')
    (fun e => ⟨(continuousOn_inversionAt (hne e)).comp (F.continuousOn_band e) (mapsTo_image _ _),
      (injective_inversionAt o).comp_injOn (F.injOn_band e)⟩)
    (fun e => ⟨(continuousOn_inversionAt (hne' e)).comp (hc.comp (F.continuousOn_band e) (hbs e))
      (mapsTo_image _ _), (injective_inversionAt _).comp_injOn (hi.comp (F.injOn_band e) (hbs e))⟩)
    (hdisj _ ((injective_inversionAt o).injOn))
    (by
      have := hdisj _ ((injective_inversionAt (f o)).comp_injOn hi)
      simpa [r', Function.comp_assoc] using this)
    (fun e x hx => ⟨hJc.symm.subset (mem_insert_of_mem _ ⟨_, (hband e x hx).1, rfl⟩),
      (injective_inversionAt o).mem_set_image.trans (hband e x hx).2⟩)
    (fun e x hx => ⟨hJc'.symm.subset (mem_insert_of_mem _ ⟨_, (hband' e x hx).1, rfl⟩),
      (injective_inversionAt _).mem_set_image.trans (hband' e x hx).2⟩)
    (fun e x _ _ => hh₀ _)
  obtain ⟨H, hHT, hHC⟩ := hT.exists_sphereHomeomorph ho (hc.mono hTs) (hi.mono hTs) ho' hKc hKi
    hKimg fun z hz => (hKJ ⟨z, hz, rfl⟩).trans (hh₀ z)
  refine ⟨H, fun z hz => ?_⟩
  by_cases hzT : z ∈ T
  · exact hHT z hzT
  obtain ⟨e, x, hx, rfl⟩ : ∃ e : {e : B // e ∉ P}, ∃ x ∈ bandDomain, F.band e x = z := by
    rcases hz with h | h
    · obtain ⟨n, hn⟩ := mem_iUnion.1 h
      exact absurd (.inl (mem_iUnion₂.2 ⟨n, mem_univ _, hn⟩)) hzT
    · obtain ⟨e, x, hx, rfl⟩ := mem_iUnion.1 h
      exact ⟨⟨e, fun he => hzT (.inr (mem_iUnion₂.2 ⟨e, he, x, hx, rfl⟩))⟩, x, hx, rfl⟩
  refine (sphereInversion (f o)).injective ?_
  rw [hHC _ (hband e x hx).1, show inversionAt o (F.band e x) = r e x from rfl, hKr e x hx,
    sphereInversion_coe (z := f (F.band e x)) fun h => hne' e ⟨x, hx, h⟩]
  rfl

end RibbonFigure

/-- The sphere does not inject continuously into the plane. -/
theorem not_injective_of_continuous {g : OnePoint ℂ → ℂ} (hg : Continuous g) :
    ¬Function.Injective g := by
  intro hi
  have h₁ : IsOpen (g '' range ((↑) : ℂ → OnePoint ℂ)) := by
    rw [← range_comp, ← image_univ]
    exact Complex.isOpen_image_of_continuousOn_of_injOn isOpen_univ
      (hg.comp continuous_coe).continuousOn (hi.comp coe_injective).injOn
  have h₂ : IsOpen (g '' (sphereInv '' range ((↑) : ℂ → OnePoint ℂ))) := by
    rw [← image_comp, ← range_comp, ← image_univ]
    exact Complex.isOpen_image_of_continuousOn_of_injOn isOpen_univ
      ((hg.comp sphereInv.continuous).comp continuous_coe).continuousOn
      ((hi.comp sphereInv.injective).comp coe_injective).injOn
  have hopen : IsOpen (range g) := by
    convert h₁.union h₂
    rw [← image_union, ← image_univ]
    congr 1
    refine (eq_univ_of_forall fun x => ?_).symm
    induction x using OnePoint.rec with
    | infty => exact .inr ⟨_, ⟨0, rfl⟩, sphereInv_zero⟩
    | coe z => exact .inl ⟨z, rfl⟩
  exact noncompact_univ ℂ (IsClopen.eq_univ ⟨(isCompact_range hg).isClosed, hopen⟩
    (range_nonempty g) ▸ isCompact_range hg)

/-- A point is put at infinity. -/
theorem exists_homeomorph_infty {X : Type*} [TopologicalSpace X] (e : X ≃ₜ OnePoint ℂ) (q : X) :
    ∃ e' : X ≃ₜ OnePoint ℂ, e' q = ∞ := by
  rcases h : e q with _ | o
  · exact ⟨e, h⟩
  · refine ⟨e.trans (sphereInversion o), ?_⟩
    simp only [Homeomorph.trans_apply, h]
    show sphereInv ((o + -o : ℂ) : OnePoint ℂ) = ∞
    rw [add_neg_cancel, sphereInv_zero]

/-- Off the point at infinity the finite chart is an injection into the plane. -/
theorem continuousOn_injOn_chart {X : Type*} [TopologicalSpace X] (e : X ≃ₜ OnePoint ℂ)
    {S : Set X} (hS : ∀ x ∈ S, e x ≠ ∞) :
    ContinuousOn (finiteChart ∘ e) S ∧ InjOn (finiteChart ∘ e) S ∧
      ∀ x ∈ S, ((finiteChart (e x) : ℂ) : OnePoint ℂ) = e x := by
  have hsrc : ∀ x ∈ S, e x ∈ finiteChart.source := fun x hx => by
    rw [finiteChart_source]
    exact ne_infty_iff_exists.1 (hS x hx)
  refine ⟨finiteChart.continuousOn.comp e.continuous.continuousOn hsrc,
    fun x hx y hy h => e.injective (finiteChart.injOn (hsrc x hx) (hsrc y hy) h), fun x hx => ?_⟩
  obtain ⟨z, hz⟩ := exists_coe_of_mem_finiteChart_source (hsrc x hx)
  rw [← hz, finiteChart_coe]

namespace RibbonFigure

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {N B : Type*} [Finite N]
  [Finite B]

/-- **Embeddings of a connected figure extend.**  A continuous injection of a figure, short of
the whole sphere, into a sphere is the restriction of a homeomorphism. -/
theorem exists_homeomorph_of_injOn (e₁ : X ≃ₜ OnePoint ℂ) (e₂ : X' ≃ₜ OnePoint ℂ)
    (F : RibbonFigure X N B) (hF : F.Connected) (hfree : F.support ≠ univ) {f : X → X'}
    (hc : ContinuousOn f F.support) (hi : InjOn f F.support) :
    ∃ H : X ≃ₜ X', EqOn H f F.support := by
  rcases isEmpty_or_nonempty N with hN | ⟨⟨n₀⟩⟩
  · have : IsEmpty B := ⟨fun e => hN.false (F.ends e true)⟩
    exact ⟨e₁.trans e₂.symm, fun z hz => by simp [RibbonFigure.support] at hz⟩
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 hfree
  obtain ⟨e, he⟩ := exists_homeomorph_infty e₁ q
  obtain ⟨hec, hei, hee⟩ := continuousOn_injOn_chart e (S := F.support) fun x hx h =>
    hq (e.injective (h.trans he.symm) ▸ hx)
  obtain ⟨q', hq'⟩ : ∃ q', q' ∉ f '' F.support := by
    by_contra! h
    have := isCompact_iff_compactSpace.1 F.isCompact_support
    have hbij : Function.Bijective fun x : F.support => f x :=
      ⟨fun x y hxy => Subtype.ext (hi x.2 y.2 hxy), fun y => by
        obtain ⟨x, hx, rfl⟩ := h y
        exact ⟨⟨x, hx⟩, rfl⟩⟩
    have : T2Space X' := e₂.symm.t2Space
    let φ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
      (continuousOn_iff_continuous_domRestrict.1 hc)
    exact not_injective_of_continuous
      ((continuousOn_iff_continuous_domRestrict.1 hec).comp (φ.symm.continuous.comp
        e₂.symm.continuous))
      ((injOn_iff_injective.1 hei).comp (φ.symm.injective.comp e₂.symm.injective))
  obtain ⟨e', he'⟩ := exists_homeomorph_infty e₂ q'
  obtain ⟨hec', hei', hee'⟩ := continuousOn_injOn_chart e' (S := f '' F.support)
    fun x hx h => hq' (e'.injective (h.trans he'.symm) ▸ hx)
  set G := F.map _ hec hei
  have hGs : ∀ z ∈ G.support, e.symm (z : OnePoint ℂ) ∈ F.support := by
    rintro z (h | h) <;> simp only [mem_iUnion] at h <;> obtain ⟨i, w, hw, rfl⟩ := h
    all_goals simp only [G, RibbonFigure.map_node, RibbonFigure.map_band, Function.comp_apply]
    · rw [hee _ (F.node_mem_support hw), e.symm_apply_apply]
      exact F.node_mem_support hw
    · rw [hee _ (F.band_mem_support hw), e.symm_apply_apply]
      exact F.band_mem_support hw
  have hG : G.Connected := hF
  obtain ⟨H, hH⟩ := G.exists_sphereHomeomorph_of_injOn hG n₀
    (f := fun z => finiteChart (e' (f (e.symm (z : OnePoint ℂ)))))
    (hec'.comp (hc.comp (e.symm.continuous.comp continuous_coe).continuousOn hGs)
      fun z hz => mem_image_of_mem f (hGs z hz))
    (fun z hz w hw h => coe_injective (e.symm.injective (hi (hGs z hz) (hGs w hw)
      (hei' ⟨_, hGs z hz, rfl⟩ ⟨_, hGs w hw, rfl⟩ h))))
  refine ⟨(e.trans H).trans e'.symm, fun x hx => ?_⟩
  have hGx : finiteChart (e x) ∈ G.support := by
    rcases hx with h | h <;> simp only [mem_iUnion] at h <;> obtain ⟨i, w, hw, rfl⟩ := h
    · exact G.node_mem_support (n := i) hw
    · exact G.band_mem_support (e := i) hw
  simp only [Homeomorph.trans_apply]
  rw [← hee x hx, hH _ hGx, hee x hx, e.symm_apply_apply, hee' _ (mem_image_of_mem f hx),
    e'.symm_apply_apply]

end RibbonFigure

end Canon.ShadowRow

end
