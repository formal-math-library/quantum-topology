/-
Homeomorphisms and markings of a piece and of its model.
-/
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceTransfer
import Canon.Lemmas.BordismPresentation.GenusZero.ChartMarking
import Canon.Lemmas.Surface.Annulus

/-!
# Homeomorphisms and markings of a piece and of its model

A homeomorphism of a model which fixes the boundary pointwise extends by the identity to the
surface, and so does an isotopy through such homeomorphisms.  Hence isotopic markings of the
model give isotopic markings of the surface.  A standard marking which agrees outside the piece
with the given one is carried from a standard marking of the model.

## Main results

* `BordismPresentation.Markings.IsInnerModel.extend`: the extension of a homeomorphism.
* `BordismPresentation.Markings.IsInnerModel.isImage_push`
* `BordismPresentation.Markings.IsInnerModel.toClass_push`
* `BordismPresentation.Markings.IsInnerModel.exists_push_eq`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Surface Surface.Planar

noncomputable section

namespace BordismPresentation.Markings.IsInnerModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
  {X : ESurface I S} {Z : ESurface I' Y}
  {M N : Marking X} {U : Set S} {π : Y → S} {R R' : Marking Z}
  (hπ : IsInnerModel Z M U π)

/-! ### Extension of homeomorphisms -/

open Classical in
/-- A map of the model carried to the piece, and the identity outside. -/
def extendMap (U : Set S) (π : Y → S) (g : Y → Y) (x : S) : S :=
  if h : ∃ y, π y = x ∧ x ∈ U then π (g h.choose) else x

omit [TopologicalSpace S] [TopologicalSpace Y] in
/-- Outside the piece the carried map is the identity. -/
theorem extendMap_of_notMem (g : Y → Y) {x : S} (hx : x ∉ U) : extendMap U π g x = x :=
  dif_neg fun ⟨_, _, h⟩ => hx h

include hπ

/-- Over the model the carried map is the given one. -/
theorem extendMap_apply {g : Y → Y} (hg : ∀ y ∈ I'.boundary Y, g y = y) (y : Y) :
    extendMap U π g (π y) = π (g y) := by
  by_cases hy : y ∈ I'.boundary Y
  · rw [extendMap_of_notMem (U := U) g fun h => hπ.preimage_eq.subset h hy, hg y hy]
  · have h : ∃ y', π y' = π y ∧ π y ∈ U := ⟨y, rfl, hπ.mapsTo_interior hy⟩
    rw [extendMap, dif_pos h]
    exact congrArg (fun z => π (g z)) (hπ.eq_of_apply_eq hy h.choose_spec.1.symm).symm

/-- A family of maps of the model fixed on the boundary is carried to a family continuous in the
parameter and the point. -/
theorem continuous_extendMap {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {F : T → Y → Y} (hF : Continuous fun p : T × Y => F p.1 p.2)
    (hfix : ∀ t, ∀ y ∈ I'.boundary Y, F t y = y) :
    Continuous fun p : T × S => extendMap U π (F p.1) p.2 := by
  have := X.t2Space
  have := Z.compactSpace
  have hcl : IsClosedMap fun p : T × Y => (p.1, π p.2) :=
    (continuous_fst.prodMk (hπ.model.continuous.comp continuous_snd)).isClosedMap
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have he : (fun p : T × S => extendMap U π (F p.1) p.2) ⁻¹' C =
      (fun p : T × Y => (p.1, π p.2)) '' ((fun p : T × Y => π (F p.1 p.2)) ⁻¹' C) ∪
        (Prod.snd ⁻¹' (C ∩ Uᶜ)) := by
    ext ⟨t, x⟩
    constructor
    · intro h
      by_cases hx : x ∈ U
      · obtain ⟨y, -, rfl⟩ := hπ.image_eq.symm.subset hx
        refine Or.inl ⟨(t, y), ?_, rfl⟩
        rwa [mem_preimage, hπ.extendMap_apply (hfix t)] at h
      · refine Or.inr ⟨?_, hx⟩
        rwa [mem_preimage, extendMap_of_notMem _ hx] at h
    · rintro (⟨⟨t', y⟩, hy, e⟩ | ⟨hxC, hx⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
        rw [mem_preimage, hπ.extendMap_apply (hfix t')]
        exact hy
      · rw [mem_preimage, extendMap_of_notMem _ hx]
        exact hxC
  rw [he]
  exact (hcl _ (hC.preimage (hπ.model.continuous.comp hF))).union
    ((hC.inter (isOpen_of_isAdapted hπ.isAdapted).isClosed_compl).preimage continuous_snd)

/-- One map fixed on the boundary is carried to a continuous map. -/
theorem continuous_extendMap_one {g : Y → Y} (hg : Continuous g)
    (hfix : ∀ y ∈ I'.boundary Y, g y = y) : Continuous (extendMap U π g) :=
  (hπ.continuous_extendMap (T := Unit) (F := fun _ => g) (hg.comp continuous_snd)
    fun _ => hfix).comp ((continuous_const (y := ())).prodMk continuous_id)

/-- The inverse of a homeomorphism is carried to the inverse. -/
theorem extendMap_symm {g : Y ≃ₜ Y} (hg : g ∈ Homeomorph.fixing (I'.boundary Y)) (x : S) :
    extendMap U π g.symm (extendMap U π g x) = x := by
  have hg' : ∀ y ∈ I'.boundary Y, g.symm y = y := fun y hy => by
    conv_lhs => rw [← hg y hy]
    exact g.symm_apply_apply y
  by_cases hx : x ∈ U
  · obtain ⟨y, -, rfl⟩ := hπ.image_eq.symm.subset hx
    rw [hπ.extendMap_apply hg, hπ.extendMap_apply hg', g.symm_apply_apply]
  · rw [extendMap_of_notMem _ hx, extendMap_of_notMem _ hx]

/-- **The extension of a homeomorphism of the model** by the identity. -/
def extend (g : Y ≃ₜ Y) (hg : g ∈ Homeomorph.fixing (I'.boundary Y)) : S ≃ₜ S where
  toFun := extendMap U π g
  invFun := extendMap U π g.symm
  left_inv := hπ.extendMap_symm hg
  right_inv := hπ.extendMap_symm (Subgroup.inv_mem _ hg)
  continuous_toFun := hπ.continuous_extendMap_one g.continuous hg
  continuous_invFun := hπ.continuous_extendMap_one g.symm.continuous (Subgroup.inv_mem _ hg)

/-- The extension fixes the boundary of the surface. -/
theorem extend_mem_fixing (g : Y ≃ₜ Y) (hg : g ∈ Homeomorph.fixing (I'.boundary Y)) :
    hπ.extend g hg ∈ Homeomorph.fixing (I.boundary S) :=
  fun _ hx => extendMap_of_notMem _ fun hU => notMem_boundary_of_isAdapted hπ.isAdapted hU hx

/-! ### Images and classes -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- A homeomorphism of the surface which is `g` over the model and the identity outside the piece
carries the markings of `R` to those of its image under `g`. -/
theorem isImage_push {t : S ≃ₜ S} {g : Y ≃ₜ Y} (ht : ∀ y, t (π y) = π (g y))
    (ht' : ∀ x ∉ U, t x = x) (h : Marking.IsImage g R R') :
    Marking.IsImage t (hπ.push R) (hπ.push R') := by
  have hfix : ∀ A : Set S, Disjoint A U → t '' A = A := fun A hA => by
    conv_rhs => rw [← image_id A]
    exact image_congr fun x hx => ht' x (disjoint_left.1 hA hx)
  have himg : ∀ A : Set Y, t '' (π '' A) = π '' (g '' A) := fun A => by
    rw [image_image, image_image]
    exact image_congr fun y _ => ht y
  refine ⟨?_, ?_, ?_⟩
  · show pushCurves M U π R'.curves = (fun c => t '' c) '' pushCurves M U π R.curves
    rw [h.1, pushCurves, pushCurves, image_union, image_image, image_image]
    simp only [himg]
    congr 1
    conv_lhs => rw [← image_id (outer M U)]
    exact image_congr fun c hc => (hfix c (hπ.disjoint_outer hc)).symm
  · show pushPoints M U π R'.points = t '' pushPoints M U π R.points
    rw [h.2.1, pushPoints, pushPoints, image_union, himg, hfix _ disjoint_sdiff_left]
  · show pushSeams M U π R'.seams = (fun A => t '' A) '' pushSeams M U π R.seams
    rw [h.2.2, pushSeams, pushSeams, image_union, image_image, image_image]
    simp only [himg]
    congr 1
    conv_lhs => rw [← image_id (M.seams \ seamsIn M.seams U)]
    exact image_congr fun A hA => (hfix A (disjoint_left.2 fun x hxA hxU =>
      hA.2 ⟨hA.1, x, hxA, hxU⟩)).symm

/-- **Isotopic markings of the model give isotopic markings of the surface.** -/
theorem toClass_push (h : R.toClass = R'.toClass) :
    (hπ.push R).toClass = (hπ.push R').toClass := by
  obtain ⟨g, hg, hi⟩ := (Quotient.exact h : Marking.Isotopic R R')
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 hg)
  choose l hl hlF using hF
  have hval : ∀ x, hπ.extend (g : Y ≃ₜ Y) g.2 x = extendMap U π g x := fun _ => rfl
  refine Quotient.sound ⟨⟨hπ.extend g g.2, hπ.extend_mem_fixing g g.2⟩, ?_,
    hπ.isImage_push (fun y => hπ.extendMap_apply g.2 y)
      (fun _ hx => extendMap_of_notMem _ hx) hi⟩
  have hl' : ∀ t y, y ∈ I'.boundary Y → F (t, y) = y := fun t y hy =>
    (hlF t y).symm.trans (hl t y hy)
  refine Homeomorph.mem_isotopicToOne.2 (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => extendMap U π (fun y => F (p.1, y)) p.2,
      hπ.continuous_extendMap (F := fun t y => F (t, y)) F.continuous fun t y hy => hl' t y hy⟩,
    fun x => ?_, fun x => ?_, fun t => ⟨hπ.extend (l t) (hl t),
      hπ.extend_mem_fixing _ _, fun x => ?_⟩⟩)
  · show extendMap U π (fun y => F (0, y)) x = extendMap U π g x
    congr 1
    exact funext h0
  · show extendMap U π (fun y => F (1, y)) x = x
    by_cases hx : x ∈ U
    · obtain ⟨y, -, rfl⟩ := hπ.image_eq.symm.subset hx
      rw [hπ.extendMap_apply fun y hy => hl' 1 y hy, h1]
      rfl
    · exact extendMap_of_notMem _ hx
  · show extendMap U π (l t) x = extendMap U π (fun y => F (t, y)) x
    congr 1
    exact funext (hlF t)

/-! ### Markings of the model from markings of the surface -/

omit hπ [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The part of a marking inside the piece avoids the curves which cut it off, and these are
those of the given marking. -/
theorem curves_cases (hN : Marking.AgreeOutside U M N) {c : Set S} (hc : c ∈ N.curves) :
    (c ⊆ U ∧ c ∉ outer M U) ∨ (c ∈ outer M U ∧ Disjoint c U) := by
  rcases curve_subset_or_disjoint hN.2.1 hc with h | h
  · exact Or.inl ⟨h, fun h' => h'.2 h⟩
  · obtain ⟨p, hp⟩ := curve_nonempty N hc
    exact Or.inr ⟨hN.2.2.1.symm.subset ⟨hc, fun hs => disjoint_left.1 h hp (hs hp)⟩, h⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A curve inside the piece is the image of its preimage. -/
theorem image_preimage_curve {c : Set S} (hc : c ⊆ U) : π '' (π ⁻¹' c) = c :=
  image_preimage_eq_of_subset fun _ hx =>
    image_subset_range π _ (hπ.image_eq.symm.subset (hc hx))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A curve inside the piece has a curve as preimage. -/
theorem isSimpleClosedCurve_preimage {c : Set S} (hc : IsSimpleClosedCurve c) (hcU : c ⊆ U) :
    IsSimpleClosedCurve (π ⁻¹' c) := by
  have := X.t2Space
  have := Z.t2Space
  have := Z.compactSpace
  obtain ⟨γ, hγ, rfl⟩ := hc
  choose l hl using fun u => hπ.image_eq.symm.subset (hcU (mem_range_self u))
  have hlc : Continuous l := by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have he : l ⁻¹' C = γ ⁻¹' (π '' C) := by
      ext u
      exact ⟨fun hu => ⟨l u, hu, (hl u).2⟩, fun ⟨y, hy, e⟩ =>
        show l u ∈ C from hπ.eq_of_apply_eq (hl u).1 ((hl u).2.trans e.symm) ▸ hy⟩
    rw [he]
    exact (hπ.model.continuous.isClosedMap C hC).preimage hγ.continuous
  refine ⟨l, (hlc.isClosedEmbedding fun u v e => hγ.injective ?_).isEmbedding, ?_⟩
  · rw [← (hl u).2, ← (hl v).2, e]
  · ext y
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨u, ?_⟩⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, (hl u).2.symm⟩
    · exact hπ.eq_of_apply_eq (hl u).1 ((hl u).2.trans hu)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A point of the boundary of the model over a distinguished point of a marking agreeing outside
is a marked point. -/
theorem mem_markedPoints_of_apply (hN : Marking.AgreeOutside U M N) {v : Y}
    (hv : v ∈ I'.boundary Y) (hp : π v ∈ N.points ∪ X.markedPoints) : v ∈ Z.markedPoints := by
  set d := connectedComponentIn (I'.boundary Y) v with hd
  have hdc : IsBoundaryCircle I' d := ⟨v, hv, rfl⟩
  have hvd : v ∈ d := mem_connectedComponentIn hv
  obtain ⟨m, ⟨hm, hmd⟩, -⟩ := Z.existsUnique_markedPoint v hv
  suffices h : π m = π v from hπ.model.injOn_circle d hdc hmd hvd h ▸ hm
  have hpm := hπ.model.mapsTo hm
  have hmem : ∀ w ∈ d, π w ∈ π '' d := fun w hw => mem_image_of_mem π hw
  rcases hπ.model.image_circle d hdc with he | ⟨x, hx, he⟩
  · have heN : π '' d ∈ N.curves := (hN.2.2.1.subset he).1
    have hnb : ∀ w ∈ d, π w ∉ I.boundary S := fun w hw =>
      disjoint_left.1 (N.disjoint_boundary _ heN) (hmem w hw)
    have hmN : π m ∈ N.points := by
      rcases hpm with h | h
      · exact (hN.2.2.2.1.subset ⟨h, disjoint_left.1 (hπ.disjoint_outer he) (hmem m hmd)⟩).1
      · exact absurd (X.markedPoints_subset h) (hnb m hmd)
    exact (N.existsUnique_point _ heN).unique ⟨hmN, hmem m hmd⟩
      ⟨hp.resolve_right fun h => hnb v hvd (X.markedPoints_subset h), hmem v hvd⟩
  · have hb : ∀ w ∈ d, π w ∈ connectedComponentIn (I.boundary S) x := fun w hw =>
      he.subset (hmem w hw)
    have hnp : ∀ (K : Marking X) (w : Y), w ∈ d → π w ∈ K.points ∪ X.markedPoints →
        π w ∈ X.markedPoints := fun K w hw h => h.resolve_left fun h' => by
      obtain ⟨c, hc, hwc⟩ := K.points_subset h'
      exact disjoint_left.1 (K.disjoint_boundary c hc) hwc
        (connectedComponentIn_subset _ _ (hb w hw))
    exact (X.existsUnique_markedPoint x hx).unique ⟨hnp M m hmd hpm, hb m hmd⟩
      ⟨hnp N v hvd hp, hb v hvd⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The preimages of the curves inside cut the interior of the model as the curves cut the
piece. -/
theorem region_preimage (hN : Marking.AgreeOutside U M N) :
    region I' ((fun c => π ⁻¹' c) '' {c ∈ N.curves | c ⊆ U}) =
      (I'.boundary Y)ᶜ ∩ π ⁻¹' region I N.curves := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyb, hyc⟩ := mem_region.1 hy
    have hyU := hπ.mapsTo_interior hyb
    refine ⟨hyb, ?_⟩
    show π y ∈ region I N.curves
    refine mem_region.2
      ⟨notMem_boundary_of_isAdapted hπ.isAdapted hyU, fun c hc hyc' => ?_⟩
    rcases curves_cases hN hc with ⟨hcU, -⟩ | ⟨-, hd⟩
    · exact hyc _ ⟨c, ⟨hc, hcU⟩, rfl⟩ hyc'
    · exact disjoint_left.1 hd hyc' hyU
  · rintro ⟨hyb, hy⟩
    refine mem_region.2 ⟨hyb, ?_⟩
    rintro _ ⟨c, hc, rfl⟩ hyc
    exact (mem_region.1 (show π y ∈ region I N.curves from hy)).2 c hc.1 hyc

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The preimage of a pair of pants inside is a piece of the model. -/
theorem isCutComponent_preimage (hN : Marking.AgreeOutside U M N) {P : Set S} (hP : IsPants N P)
    (hPU : P ⊆ U) :
    IsCutComponent I' ((fun c => π ⁻¹' c) '' {c ∈ N.curves | c ⊆ U}) (π ⁻¹' P) := by
  have hpre := hπ.isPreconnected_preimage (isConnected_of_isCutComponent hP).isPreconnected hPU
  have hin : π ⁻¹' P ⊆ region I' ((fun c => π ⁻¹' c) '' {c ∈ N.curves | c ⊆ U}) :=
    (hπ.region_preimage hN).symm ▸ fun y hy =>
      ⟨hπ.preimage_eq.subset (hPU hy), subset_region hP hy⟩
  obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hP).nonempty
  obtain ⟨y, -, rfl⟩ := hπ.image_eq.symm.subset (hPU hx)
  refine ⟨y, hin hx, Subset.antisymm (hpre.subset_connectedComponentIn hx hin) fun w hw => ?_⟩
  refine subset_of_isPreconnected hP (isPreconnected_connectedComponentIn.image π
    hπ.model.continuous.continuousOn) ?_ ⟨π y, mem_image_of_mem π
      (mem_connectedComponentIn (hin hx)), hx⟩ (mem_image_of_mem π hw)
  rintro _ ⟨v, hv, rfl⟩
  exact ((hπ.region_preimage hN).subset (connectedComponentIn_subset _ _ hv)).2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A lift of a chart carries a circle onto the preimage of a curve inside or onto a boundary
circle. -/
theorem circle_lift (hN : Marking.AgreeOutside U M N) {φ : ℂ → S} {ψ : ℂ → Y} {C : Set ℂ}
    (hC : IsSimpleClosedCurve C) (hψ : ContinuousOn ψ C) (he : EqOn (π ∘ ψ) φ C)
    (hi : InjOn ψ C) (hφ : φ '' C ∈ N.curves ∨ IsBoundaryCircle I (φ '' C)) :
    ψ '' C ∈ (fun c => π ⁻¹' c) '' {c ∈ N.curves | c ⊆ U} ∨ IsBoundaryCircle I' (ψ '' C) := by
  have himg : π '' (ψ '' C) = φ '' C := (image_comp π ψ C).symm.trans (image_congr he)
  by_cases hU : φ '' C ⊆ U
  · have hc : φ '' C ∈ N.curves := hφ.resolve_right fun hb => by
      obtain ⟨x, hx, e⟩ := hb
      exact notMem_boundary_of_isAdapted hπ.isAdapted
        (hU (e.symm.subset (mem_connectedComponentIn hx))) hx
    refine Or.inl ⟨_, ⟨hc, hU⟩, Subset.antisymm (fun y hy => ?_) ?_⟩
    · obtain ⟨z, hz, e⟩ : π y ∈ π '' (ψ '' C) := himg.symm.subset hy
      exact hπ.eq_of_apply_eq (hπ.preimage_eq.subset (hU hy)) e.symm ▸ hz
    · exact fun y hy => himg.subset (mem_image_of_mem π hy)
  · have hbd : ψ '' C ⊆ I'.boundary Y := by
      rintro _ ⟨z, hz, rfl⟩
      by_contra hzb
      refine hU ?_
      have hzU : φ z ∈ U := he hz ▸ hπ.mapsTo_interior hzb
      rcases hφ with hc | ⟨x, hx, e⟩
      · exact (curves_cases hN hc).elim And.left fun h =>
          absurd hzU (disjoint_left.1 h.2 (mem_image_of_mem _ hz))
      · exact absurd (connectedComponentIn_subset _ _ (e.subset (mem_image_of_mem _ hz)))
          (notMem_boundary_of_isAdapted hπ.isAdapted hzU)
    obtain ⟨z₀, hz₀⟩ := hC.isConnected.nonempty
    have hy₀ := hbd (mem_image_of_mem ψ hz₀)
    refine Or.inr ⟨ψ z₀, hy₀, ?_⟩
    have := Z.t2Space
    obtain ⟨γ, hγ, hr⟩ := hC
    have hγC : ∀ u, γ u ∈ C := fun u => hr ▸ mem_range_self u
    have hsc : IsSimpleClosedCurve (ψ '' C) := by
      refine ⟨ψ ∘ γ, ((hψ.comp_continuous hγ.continuous hγC).isClosedEmbedding fun u v e =>
        hγ.injective (hi (hγC u) (hγC v) e)).isEmbedding, ?_⟩
      rw [range_comp, hr]
    refine Surface.Annulus.eq_of_subset ?_ hsc
      (hsc.isConnected.isPreconnected.subset_connectedComponentIn (mem_image_of_mem _ hz₀) hbd)
    exact hπ.model.isSimpleClosedCurve _ ⟨ψ z₀, hy₀, rfl⟩

/-- A standard chart inside lifts to a chart of the model. -/
theorem exists_chart_lift (hN : Marking.AgreeOutside U M N) {φ : ℂ → S}
    (hφ : N.IsStandardChart φ) (hU : φ '' openHoledDisc 2 pantsHoles ⊆ U) :
    ∃ ψ : ℂ → Y, IsPieceChart Z ((fun c => π ⁻¹' c) '' {c ∈ N.curves | c ⊆ U})
        (π ⁻¹' (N.points ∩ U) ∪ Z.markedPoints) 2 pantsHoles ψ ∧
      ψ '' openHoledDisc 2 pantsHoles = π ⁻¹' (φ '' openHoledDisc 2 pantsHoles) ∧
      EqOn (π ∘ ψ) φ (holedDisc 2 pantsHoles) := by
  obtain ⟨ψ, hψc, hψφ, hψm, hψi, hψo, hψC⟩ :=
    hπ.model.exists_lift hφ.1 (hU.trans hπ.image_eq.symm.subset)
  have hsub := openHoledDisc_subset 2 pantsHoles
  have hopen : ψ '' openHoledDisc 2 pantsHoles = π ⁻¹' (φ '' openHoledDisc 2 pantsHoles) := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hψφ (hsub hz)).symm⟩
    · obtain ⟨z, hz, e⟩ := (show π y ∈ φ '' openHoledDisc 2 pantsHoles from hy)
      exact ⟨z, hz, hπ.eq_of_apply_eq (hψm hz) ((hψφ (hsub hz)).trans e)⟩
  obtain ⟨-, -, hφcut, -, hφC, hφv⟩ := hφ.1
  refine ⟨ψ, ⟨hψc, hψi, ?_, hψo, fun C hC => ⟨hψC C hC, ?_⟩, fun v hv => ?_⟩, hopen, hψφ⟩
  · rw [hopen]
    exact hπ.isCutComponent_preimage hN hφcut hU
  · obtain ⟨k, rfl⟩ := PantsModel.circles_eq ▸ hC
    have hs := PantsModel.carrier_eq ▸ PantsModel.pants.sphere_subset_carrier k
    exact hπ.circle_lift hN (isSimpleClosedCurve_sphere _ (PantsModel.pants.radius_pos k))
      (hψc.mono hs) (hψφ.mono hs) (hψC _ hC) (hφC _ hC).2
  · have hvc : v ∈ holedDisc 2 pantsHoles :=
      PantsModel.carrier_eq ▸ (PantsModel.vertices_subset hv).1
    have hp : π (ψ v) ∈ N.points ∪ X.markedPoints := by
      rw [show π (ψ v) = φ v from hψφ hvc]
      exact hφv hv
    by_cases hyb : ψ v ∈ I'.boundary Y
    · exact Or.inr (hπ.mem_markedPoints_of_apply hN hyb hp)
    · have hyU := hπ.mapsTo_interior hyb
      exact Or.inl ⟨hp.resolve_right fun h => notMem_boundary_of_isAdapted hπ.isAdapted hyU
        (X.markedPoints_subset h), hyU⟩

/-- **Markings agreeing outside come from the model.**  A standard marking which agrees with the
given one outside the piece is carried from a standard marking of the model. -/
theorem exists_push_eq (hN : Marking.AgreeOutside U M N) (hNs : N.IsStandard) :
    ∃ R : Marking Z, R.IsStandard ∧ hπ.push R = N := by
  classical
  have hexP : ∀ P : {P : Set S // IsPants N P ∧ P ⊆ U}, ∃ φ : ℂ → S,
      N.IsStandardChart φ ∧ φ '' openHoledDisc 2 pantsHoles = P.1 := by
    rintro ⟨P, hP, -⟩
    obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hP).nonempty
    obtain ⟨φ, hφ, hxφ⟩ := hNs x (subset_region hP hx)
    exact ⟨φ, hφ, (eq_or_disjoint hP hφ.1.2.2.1).resolve_right fun hd =>
      disjoint_left.1 hd hxφ hx⟩
  choose φ hφ hφP using hexP
  choose ψ hchart hopen' hlift using fun P =>
    hπ.exists_chart_lift hN (hφ P) ((hφP P).trans_subset P.2.2)
  have hsC : ∀ P, ∀ s ∈ standardSeams, π '' (ψ P '' s) = φ P '' s := fun P s hs =>
    (image_comp π (ψ P) s).symm.trans <| image_congr fun z hz => hlift P <|
      PantsModel.carrier_eq ▸ (PantsModel.seams_subset isPantsSeams_standardSeams hs).1 hz
  have hopenψ : ∀ P, ψ P '' openHoledDisc 2 pantsHoles = π ⁻¹' P.1 := fun P => by
    rw [hopen' P, hφP P]
  set D : Set (Set Y) := (fun c => π ⁻¹' c) '' {c ∈ N.curves | c ⊆ U} with hDdef
  have hreg : region I' D = (I'.boundary Y)ᶜ ∩ π ⁻¹' region I N.curves := hπ.region_preimage hN
  let data : PantsChartData Z :=
    { curves := D
      points := π ⁻¹' (N.points ∩ U)
      charts := range ψ
      finite_curves := (N.finite_curves.subset fun _ h => h.1).image _
      isSimpleClosedCurve := by
        rintro _ ⟨c, hc, rfl⟩
        exact hπ.isSimpleClosedCurve_preimage (N.isSimpleClosedCurve c hc.1) hc.2
      pairwise_disjoint := by
        rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne
        exact (N.pairwise_disjoint hc.1 hd.1 fun e => hne (e ▸ rfl)).preimage π
      disjoint_boundary := by
        rintro _ ⟨c, hc, rfl⟩
        exact disjoint_left.2 fun y hy => hπ.preimage_eq.subset (hc.2 hy)
      points_subset := by
        rintro y ⟨hy, hyU⟩
        obtain ⟨c, hc, hyc⟩ := N.points_subset hy
        exact ⟨_, ⟨c, ⟨hc, (curve_subset_or_disjoint hN.2.1 hc).resolve_right
          fun h => disjoint_left.1 h hyc hyU⟩, rfl⟩, hyc⟩
      existsUnique_point := by
        rintro _ ⟨c, hc, rfl⟩
        obtain ⟨p, ⟨hp, hpc⟩, hu⟩ := N.existsUnique_point c hc.1
        obtain ⟨y, hy, rfl⟩ := hπ.image_eq.symm.subset (hc.2 hpc)
        refine ⟨y, ⟨⟨hp, hc.2 hpc⟩, hpc⟩, ?_⟩
        rintro w ⟨⟨hw, -⟩, hwc⟩
        exact (hπ.eq_of_apply_eq hy (hu _ ⟨hw, hwc⟩).symm).symm
      isPieceChart := by
        rintro _ ⟨P, rfl⟩
        exact hchart P
      eq_of_inter_nonempty := by
        rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩ ⟨y, hyP, hyQ⟩
        rw [hopenψ] at hyP hyQ
        have e : P = Q := Subtype.ext
          ((eq_or_disjoint Q.2.1 P.2.1).resolve_right fun hd => disjoint_left.1 hd hyP hyQ)
        rw [e]
      cover := fun y hy => by
        obtain ⟨hyb, hyN⟩ := hreg.subset (show y ∈ region I' D from hy)
        obtain ⟨Q, hQ, hyQ⟩ := exists_isPants_mem N hyN
        have hQU := (hQ.subset_or_disjoint hN.2.1).resolve_right
          fun hd => disjoint_left.1 hd hyQ (hπ.mapsTo_interior hyb)
        exact ⟨_, ⟨⟨Q, hQ, hQU⟩, rfl⟩, (hopenψ ⟨Q, hQ, hQU⟩).symm.subset hyQ⟩ }
  refine ⟨data.marking, data.isStandard, Marking.ext ?_ ?_ ?_⟩
  · show pushCurves M U π D = N.curves
    ext c
    constructor
    · rintro (hc | ⟨_, ⟨d, hd, rfl⟩, rfl⟩)
      · exact (hN.2.2.1.subset hc).1
      · show π '' (π ⁻¹' d) ∈ N.curves
        rw [hπ.image_preimage_curve hd.2]
        exact hd.1
    · intro hc
      rcases curves_cases hN hc with ⟨hcU, -⟩ | ⟨hco, -⟩
      · exact Or.inr ⟨_, ⟨c, ⟨hc, hcU⟩, rfl⟩, hπ.image_preimage_curve hcU⟩
      · exact Or.inl hco
  · show pushPoints M U π (π ⁻¹' (N.points ∩ U)) = N.points
    rw [pushPoints, hπ.image_preimage_curve inter_subset_right, hN.2.2.2.1, sdiff_union_inter]
  · show pushSeams M U π data.seams = N.seams
    ext A
    constructor
    · rintro (hA | ⟨B, hB, rfl⟩)
      · exact (hN.2.2.2.2.subset hA).1
      · obtain ⟨_, ⟨P, rfl⟩, s, hs, rfl⟩ := mem_iUnion₂.1 hB
        show π '' (ψ P '' s) ∈ N.seams
        rw [hsC P s hs]
        exact ((hφ P).2.symm.subset (mem_image_of_mem _ hs)).1
    · intro hA
      by_cases hAU : A ∈ seamsIn N.seams U
      · obtain ⟨P, hP, hPU, hAP⟩ := (mem_seamsIn_iff_exists_isPants hN.2.1).1 hAU
        obtain ⟨s, hs, rfl⟩ : A ∈ (fun s => φ ⟨P, hP, hPU⟩ '' s) '' standardSeams := by
          rw [← (hφ ⟨P, hP, hPU⟩).2, hφP]
          exact hAP
        exact Or.inr ⟨ψ ⟨P, hP, hPU⟩ '' s,
          mem_iUnion₂.2 ⟨_, ⟨_, rfl⟩, mem_image_of_mem _ hs⟩, hsC _ s hs⟩
      · exact Or.inl (hN.2.2.2.2.symm.subset ⟨hA, hAU⟩)

end BordismPresentation.Markings.IsInnerModel
