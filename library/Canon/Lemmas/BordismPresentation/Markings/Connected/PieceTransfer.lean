/-
Markings of a model of a piece carried onto the piece.
-/
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceModel
import Canon.Lemmas.BordismPresentation.Markings.Splice
import Canon.Surface.LegoGraph

/-!
# Markings of a model inside a piece

Let a compact surface be a model of an adapted piece `U` of a marking `M`.  A marking of the
model, carried by the model map into `U` and completed by `M` outside, is a marking which agrees
with `M` outside `U`.  Standard markings give standard markings, charts of pieces give charts of
pieces, and braiding and fusion moves give moves of the same kind.

## Main definitions

* `BordismPresentation.Markings.IsInnerModel Z M U π`: the model of the piece of a marking.
* `BordismPresentation.Markings.IsInnerModel.push`: the marking of `X` of a marking of the model.

## Main results

* `BordismPresentation.Markings.IsInnerModel.isPieceChart_comp`
* `BordismPresentation.Markings.IsInnerModel.isStandard_push`
* `BordismPresentation.Markings.IsInnerModel.isBraidingMove_push`, `isFusionMove_push`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Surface Surface.Planar

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
  {X : ESurface I S} {Z : ESurface I' Y}

/-- The map `π` is a model of the piece `U` of the marking `M`: the piece is cut off by the
curves of `M` not inside it, and distinguished points go to those of `M`. -/
structure IsInnerModel (Z : ESurface I' Y) (M : Marking X) (U : Set S) (π : Y → S) : Prop where
  /-- It is a model of a piece of the surface cut along the curves not inside `U`. -/
  model : IsPieceModel Z X (outer M U) (M.points ∪ X.markedPoints) π
  /-- The piece is `U`. -/
  image_eq : π '' (I'.boundary Y)ᶜ = U

namespace IsInnerModel

variable {M : Marking X} {U : Set S} {π : Y → S} {R R' : Marking Z}
  (hπ : IsInnerModel Z M U π)

include hπ

/-- The piece is cut off by the outer curves. -/
theorem isCutComponent : IsCutComponent I (outer M U) U := by
  have h := hπ.model.isCutComponent
  rwa [hπ.image_eq] at h

/-- The piece is adapted. -/
theorem isAdapted : M.IsAdapted U :=
  ⟨outer M U, fun _ hc => hc.1, hπ.isCutComponent⟩

/-- A curve of the marking outside the piece avoids it. -/
theorem disjoint_outer {c : Set S} (hc : c ∈ outer M U) : Disjoint c U :=
  (curve_subset_or_disjoint hπ.isAdapted hc.1).resolve_left hc.2

/-- The interior of the model is the preimage of the piece. -/
theorem preimage_eq : π ⁻¹' U = (I'.boundary Y)ᶜ := by
  rw [← hπ.image_eq]
  exact hπ.model.preimage_image

/-- Interior points go into the piece. -/
theorem mapsTo_interior : MapsTo π (I'.boundary Y)ᶜ U :=
  fun _ hy => hπ.preimage_eq.symm.subset hy

/-- A point of the interior is the only one over its image. -/
theorem eq_of_apply_eq {y y' : Y} (hy : y ∉ I'.boundary Y) (h : π y = π y') : y = y' :=
  hπ.model.injOn hy (hπ.preimage_eq.subset
    (show π y' ∈ U from h ▸ hπ.mapsTo_interior hy)) h

/-- A set of the interior is the whole preimage of its image. -/
theorem apply_mem_image_iff {A : Set Y} (hA : A ⊆ (I'.boundary Y)ᶜ) {y : Y} :
    π y ∈ π '' A ↔ y ∈ A :=
  ⟨fun ⟨_, ha, e⟩ => hπ.eq_of_apply_eq (hA ha) e ▸ ha, mem_image_of_mem π⟩

/-- Open sets of the interior have open images. -/
theorem isOpen_image {O : Set Y} (hO : IsOpen O) (hOb : O ⊆ (I'.boundary Y)ᶜ) :
    IsOpen (π '' O) := by
  have := X.t2Space
  have := Z.compactSpace
  have he : π '' O = U \ π '' Oᶜ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨o, ho, rfl⟩
      exact ⟨hπ.mapsTo_interior (hOb ho), fun ⟨o', ho', e⟩ =>
        ho' (hπ.eq_of_apply_eq (hOb ho) e.symm ▸ ho)⟩
    · rintro x ⟨hxU, hx⟩
      obtain ⟨y, -, rfl⟩ := hπ.image_eq.symm.subset hxU
      exact mem_image_of_mem π (not_not.1 fun h => hx ⟨y, h, rfl⟩)
  rw [he]
  exact (isOpen_of_isAdapted hπ.isAdapted).sdiff
    (hπ.model.continuous.isClosedMap _ hO.isClosed_compl)

/-- A preconnected part of the piece has a preconnected preimage. -/
theorem isPreconnected_preimage {W : Set S} (hW : IsPreconnected W) (hWU : W ⊆ U) :
    IsPreconnected (π ⁻¹' W) := by
  have hbd : IsClosed (I'.boundary Y) :=
    ModelWithCorners.isClosed_boundary (I := I') (M := Y) (n := ∞) (by simp)
  let g : ((I'.boundary Y)ᶜ : Set Y) → S := fun y => π y
  have hg : Topology.IsOpenEmbedding g := by
    refine .of_continuous_injective_isOpenMap
      (hπ.model.continuous.comp continuous_subtype_val)
      (fun a b e => Subtype.ext (hπ.model.injOn a.2 b.2 e)) fun O hO => ?_
    have h := hπ.isOpen_image (hbd.isOpen_compl.isOpenMap_subtype_val _ hO) (by
      rintro _ ⟨y, -, rfl⟩
      exact y.2)
    rwa [← image_comp] at h
  have hval : π ⁻¹' W = Subtype.val '' (g ⁻¹' W) := by
    ext y
    exact ⟨fun hy => ⟨⟨y, hπ.preimage_eq.subset (hWU hy)⟩, hy, rfl⟩,
      fun ⟨a, ha, e⟩ => e ▸ ha⟩
  rw [hval]
  refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
  rw [← hg.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
  · exact hW
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hπ.image_eq.symm.subset (hWU hx)
    exact ⟨⟨y, hy⟩, rfl⟩

omit hπ in
/-- The curves of a marking of the model are interior. -/
theorem curve_subset (R : Marking Z) {c : Set Y} (hc : c ∈ R.curves) :
    c ⊆ (I'.boundary Y)ᶜ :=
  fun _ hy => disjoint_left.1 (R.disjoint_boundary c hc) hy

omit hπ in
/-- The carried curves: those of `M` outside the piece and the images of those of the model. -/
def pushCurves (M : Marking X) (U : Set S) (π : Y → S) (D : Set (Set Y)) : Set (Set S) :=
  outer M U ∪ (fun c => π '' c) '' D

omit hπ in
/-- The carried points. -/
def pushPoints (M : Marking X) (U : Set S) (π : Y → S) (P : Set Y) : Set S :=
  (M.points \ U) ∪ π '' P

omit hπ in
/-- The carried seams. -/
def pushSeams (M : Marking X) (U : Set S) (π : Y → S) (G : Set (Set Y)) : Set (Set S) :=
  (M.seams \ seamsIn M.seams U) ∪ (fun A => π '' A) '' G

variable {D : Set (Set Y)}

/-- Inside the piece the region of the carried curves is that of the model, outside it is that of
the marking. -/
theorem mem_region_pushCurves (hD : D ⊆ R.curves) {x : S} :
    x ∈ region I (pushCurves M U π D) ↔
      x ∈ π '' region I' D ∨ (x ∉ U ∧ x ∈ region I M.curves) := by
  simp only [mem_region]
  constructor
  · rintro ⟨hb, hc⟩
    by_cases hx : x ∈ U
    · obtain ⟨y, hy, rfl⟩ := hπ.image_eq.symm.subset hx
      exact Or.inl ⟨y, mem_region.2 ⟨hy, fun c hcD hyc =>
        hc _ (Or.inr (mem_image_of_mem _ hcD)) (mem_image_of_mem π hyc)⟩, rfl⟩
    · refine Or.inr ⟨hx, hb, fun c hcM hxc => ?_⟩
      exact hc c (Or.inl ⟨hcM, fun hs => hx (hs hxc)⟩) hxc
  · rintro (⟨y, hy, rfl⟩ | ⟨hx, hb, hc⟩)
    · obtain ⟨hyb, hyc⟩ := mem_region.1 hy
      have hU : π y ∈ U := hπ.mapsTo_interior hyb
      refine ⟨notMem_boundary_of_isAdapted hπ.isAdapted hU, ?_⟩
      rintro _ (hc | ⟨c, hc, rfl⟩) hyc'
      · exact disjoint_left.1 (hπ.disjoint_outer hc) hyc' hU
      · exact hyc c hc ((hπ.apply_mem_image_iff (curve_subset R (hD hc))).1 hyc')
    · refine ⟨hb, ?_⟩
      rintro _ (hc' | ⟨c, hc', rfl⟩) hxc
      · exact hc _ hc'.1 hxc
      · obtain ⟨y, hy, rfl⟩ := hxc
        exact hx (hπ.mapsTo_interior (curve_subset R (hD hc') hy))

/-- The image of a piece of the model is a piece. -/
theorem isCutComponent_image (hD : D ⊆ R.curves) {Q : Set Y} (hQ : IsCutComponent I' D Q) :
    IsCutComponent I (pushCurves M U π D) (π '' Q) := by
  obtain ⟨q, hq⟩ := (isConnected_of_isCutComponent hQ).nonempty
  have hQr := subset_region hQ
  have hsub : π '' Q ⊆ region I (pushCurves M U π D) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hπ.mem_region_pushCurves hD).2 (Or.inl (mem_image_of_mem π (hQr hy)))
  have hqx : π q ∈ π '' Q := mem_image_of_mem π hq
  refine ⟨π q, hsub hqx, Subset.antisymm
    (((isConnected_of_isCutComponent hQ).isPreconnected.image π
      hπ.model.continuous.continuousOn).subset_connectedComponentIn hqx hsub) ?_⟩
  set C := connectedComponentIn (region I (pushCurves M U π D)) (π q) with hC
  have hCU : C ⊆ U := subset_of_isPreconnected hπ.isCutComponent
    isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans
      (region_anti subset_union_left))
    ⟨π q, mem_connectedComponentIn (hsub hqx), hπ.mapsTo_interior (mem_region.1 (hQr hq)).1⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hπ.image_eq.symm.subset (hCU hx)
  refine mem_image_of_mem π (subset_of_isPreconnected hQ
    (hπ.isPreconnected_preimage isPreconnected_connectedComponentIn hCU) (fun w hw => ?_)
    ⟨q, mem_connectedComponentIn (hsub hqx), hq⟩ hx)
  obtain ⟨v, hv, e⟩ := ((hπ.mem_region_pushCurves hD).1
    (connectedComponentIn_subset _ _ hw)).resolve_right fun h => h.1 (hCU hw)
  exact hπ.eq_of_apply_eq (mem_region.1 hv).1 e ▸ hv

/-- A pair of pants of the marking outside the piece is a piece of the carried curves. -/
theorem isCutComponent_outside (hD : D ⊆ R.curves) {P : Set S} (hP : IsPants M P)
    (hPU : Disjoint P U) : IsCutComponent I (pushCurves M U π D) P := by
  have hsub : P ⊆ region I (pushCurves M U π D) := fun x hx =>
    (hπ.mem_region_pushCurves hD).2 (Or.inr ⟨disjoint_left.1 hPU hx, subset_region hP hx⟩)
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
  refine ⟨y, hsub hy, Subset.antisymm ((isConnected_of_isCutComponent hP).isPreconnected
    |>.subset_connectedComponentIn hy hsub) ?_⟩
  set C := connectedComponentIn (region I (pushCurves M U π D)) y with hC
  have hCU : ∀ x ∈ C, x ∉ U := fun x hx hxU =>
    disjoint_left.1 hPU hy (subset_of_isPreconnected hπ.isCutComponent
      isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans
        (region_anti subset_union_left)) ⟨x, hx, hxU⟩ (mem_connectedComponentIn (hsub hy)))
  refine subset_of_isPreconnected hP isPreconnected_connectedComponentIn (fun x hx => ?_)
    ⟨y, mem_connectedComponentIn (hsub hy), hy⟩
  refine (((hπ.mem_region_pushCurves hD).1 (connectedComponentIn_subset _ _ hx)).resolve_left
    ?_).2
  rintro ⟨w, hw, rfl⟩
  exact hCU _ hx (hπ.mapsTo_interior (mem_region.1 hw).1)

/-- The model map carries distinguished points to carried ones. -/
theorem mapsTo_points {P : Set Y} :
    MapsTo π (P ∪ Z.markedPoints) (pushPoints M U π P ∪ X.markedPoints) := by
  rintro y (hy | hy)
  · exact Or.inl (Or.inr (mem_image_of_mem π hy))
  · refine (hπ.model.mapsTo hy).imp_left fun h => Or.inl ⟨h, fun hU => ?_⟩
    exact hπ.preimage_eq.subset hU (Z.markedPoints_subset hy)

/-- **A chart of a piece of the model, followed by the model map, is a chart of a piece.** -/
theorem isPieceChart_comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (hD : D ⊆ R.curves)
    {P : Set Y} {r : ℝ} {a : Finset ℂ} {φ : ℂ → Y}
    (hφ : IsPieceChart Z D (P ∪ Z.markedPoints) r a φ) :
    IsPieceChart X (pushCurves M U π D) (pushPoints M U π P ∪ X.markedPoints) r a (π ∘ φ) := by
  obtain ⟨hc, hi, hcut, ho, hC, hv⟩ := hφ
  have hint : MapsTo φ (openHoledDisc r a) (I'.boundary Y)ᶜ := fun z hz =>
    (mem_region.1 (subset_region hcut (mem_image_of_mem φ hz))).1
  have hopen : IsOpen (openHoledDisc r a) := isOpen_openHoledDisc r a
  have hco : ContinuousOn φ (openHoledDisc r a) := hc.mono (openHoledDisc_subset r a)
  refine ⟨hπ.model.continuous.comp_continuousOn hc, hπ.model.injOn.comp hi hint, ?_,
    fun z hz => (hπ.model.preserves_comp_iff hopen hco hi hz (hint hz)).2 (ho z hz),
    fun C hC' => ?_, hπ.mapsTo_points.comp hv⟩
  · rw [image_comp]
    exact hπ.isCutComponent_image hD hcut
  · obtain ⟨hCi, hCD⟩ := hC C hC'
    rw [image_comp]
    rcases hCD with hCD | hd
    · exact ⟨(hπ.model.injOn.mono (curve_subset R (hD hCD))).comp hCi (mapsTo_image φ C),
        Or.inl (Or.inr (mem_image_of_mem _ hCD))⟩
    · exact ⟨(hπ.model.injOn_circle _ hd).comp hCi (mapsTo_image φ C),
        (hπ.model.image_circle _ hd).imp_left Or.inl⟩

/-- A chart of a pair of pants outside, read for the carried curves and points. -/
theorem isPieceChart_outside (hD : D ⊆ R.curves) {P₀ : Set Y} {P : Set S} (hP : IsPants M P)
    (hPU : Disjoint P U) {φ : ℂ → S} {T : Set (Set ℂ)}
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ)
    (hφP : φ '' openHoledDisc 2 pantsHoles = P) (hT : IsPantsSeams T) :
    IsPieceChart X (pushCurves M U π D) (pushPoints M U π P₀ ∪ X.markedPoints) 2 pantsHoles
      φ := by
  have key : ∀ p ∈ closure P, p ∉ U := fun p hpP hpU => by
    obtain ⟨z, hzU, hzP⟩ := mem_closure_iff_nhds.1 hpP U
      ((isOpen_of_isAdapted hπ.isAdapted).mem_nhds hpU)
    exact disjoint_left.1 hPU hzP hzU
  refine ⟨hφ.1, hφ.2.1, hφP ▸ hπ.isCutComponent_outside hD hP hPU, hφ.2.2.2.1,
    fun C hC => ⟨(hφ.2.2.2.2.1 C hC).1, ?_⟩, fun v hv => ?_⟩
  · rcases (hφ.2.2.2.2.1 C hC).2 with hc | hb
    · obtain ⟨p, hp, -, hpP⟩ := exists_point_of_circle hφ hφP hT hC hc
      exact Or.inl (Or.inl ⟨hc, fun hs => key p hpP (hs hp)⟩)
    · exact Or.inr hb
  · exact (hφ.2.2.2.2.2 hv).imp_left fun hp =>
      Or.inl ⟨hp, key _ (vertex_mem_closure_of_chart hφ hφP hT hv)⟩

/-- The carried seams of a marking of the model which meet the image of a part of the interior
are the images of those meeting the part. -/
theorem seamsIn_pushSeams {Q : Set Y} (hQ : Q ⊆ (I'.boundary Y)ᶜ) (G : Set (Set Y)) :
    seamsIn (pushSeams M U π G) (π '' Q) = (fun A => π '' A) '' seamsIn G Q := by
  ext A
  constructor
  · rintro ⟨hA, x, hxA, y, hy, rfl⟩
    rcases hA with hA | ⟨B, hB, rfl⟩
    · exact absurd ⟨hA.1, _, hxA, hπ.mapsTo_interior (hQ hy)⟩ hA.2
    · obtain ⟨b, hb, e⟩ := hxA
      exact ⟨B, ⟨hB, b, hb, hπ.eq_of_apply_eq (hQ hy) e.symm ▸ hy⟩, rfl⟩
  · rintro ⟨B, ⟨hB, b, hb, hbQ⟩, rfl⟩
    exact ⟨Or.inr ⟨B, hB, rfl⟩, π b, mem_image_of_mem π hb, mem_image_of_mem π hbQ⟩

/-- The carried seams in a pair of pants outside are those of the marking. -/
theorem seamsIn_pushSeams_outside (R : Marking Z) {P : Set S} (hP : IsPants M P)
    (hPU : Disjoint P U) :
    seamsIn (pushSeams M U π R.seams) P = seamsIn M.seams P := by
  ext A
  constructor
  · rintro ⟨hA | ⟨B, hB, rfl⟩, x, hxA, hxP⟩
    · exact ⟨hA.1, x, hxA, hxP⟩
    · exfalso
      obtain ⟨Q, ⟨hQ, hne⟩, -⟩ := existsUnique_pants_of_seam R hB
      obtain ⟨b, hb, rfl⟩ := hxA
      rcases (seam_pants hQ ⟨hB, hne⟩).1 hb with h | h
      · exact disjoint_left.1 hPU hxP (hπ.mapsTo_interior (mem_region.1 (subset_region hQ h)).1)
      rcases h with h | h
      · obtain ⟨c, hc, hbc⟩ := R.points_subset h
        exact disjoint_left.1 hPU hxP (hπ.mapsTo_interior (curve_subset R hc hbc))
      · exact notMem_region_of_mem_vertices M (hπ.model.mapsTo h) (subset_region hP hxP)
  · rintro ⟨hA, hne⟩
    refine ⟨Or.inl ⟨hA, fun hAU => ?_⟩, hne⟩
    obtain ⟨Q, hQ, hQU, hAQ⟩ := (mem_seamsIn_iff_exists_isPants hπ.isAdapted).1 hAU
    obtain ⟨P', -, hu⟩ := existsUnique_pants_of_seam M hA
    obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
    have he : P = Q := (hu P ⟨hP, hne⟩).trans (hu Q ⟨hQ, hAQ.2⟩).symm
    exact disjoint_left.1 hPU hy (hQU (he ▸ hy))

/-- The marking of the surface which is the given one outside the piece and the marking of the
model inside. -/
def push [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (R : Marking Z) : Marking X where
  curves := pushCurves M U π R.curves
  points := pushPoints M U π R.points
  seams := pushSeams M U π R.seams
  finite_curves := (M.finite_curves.subset fun _ hc => hc.1).union (R.finite_curves.image _)
  isSimpleClosedCurve := by
    rintro _ (hc | ⟨c, hc, rfl⟩)
    · exact M.isSimpleClosedCurve _ hc.1
    · have := X.t2Space
      obtain ⟨γ, hγ, hr⟩ := R.isSimpleClosedCurve c hc
      refine ⟨π ∘ γ, ((hπ.model.continuous.comp hγ.continuous).isClosedEmbedding fun u v e =>
        hγ.injective (hπ.model.injOn (curve_subset R hc (hr ▸ mem_range_self u))
          (curve_subset R hc (hr ▸ mem_range_self v)) e)).isEmbedding, ?_⟩
      rw [range_comp, hr]
  pairwise_disjoint := by
    have hmix : ∀ c ∈ outer M U, ∀ d ∈ R.curves, Disjoint c (π '' d) := fun c hc d hd =>
      (hπ.disjoint_outer hc).mono_right
        (image_subset_iff.2 fun y hy => hπ.mapsTo_interior (curve_subset R hd hy))
    rintro _ (hc | ⟨c, hc, rfl⟩) _ (hd | ⟨d, hd, rfl⟩) hne
    · exact M.pairwise_disjoint hc.1 hd.1 hne
    · exact hmix _ hc d hd
    · exact (hmix _ hd c hc).symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ h
      exact disjoint_left.1 (R.pairwise_disjoint hc hd fun e => hne (e ▸ rfl)) hy
        ((hπ.apply_mem_image_iff (curve_subset R hd)).1 h)
  disjoint_boundary := by
    rintro _ (hc | ⟨c, hc, rfl⟩)
    · exact M.disjoint_boundary _ hc.1
    · refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      exact notMem_boundary_of_isAdapted hπ.isAdapted (hπ.mapsTo_interior (curve_subset R hc hy))
  points_subset := by
    rintro x (⟨hx, hxU⟩ | ⟨y, hy, rfl⟩)
    · obtain ⟨c, hc, hxc⟩ := M.points_subset hx
      exact ⟨c, Or.inl ⟨hc, fun hs => hxU (hs hxc)⟩, hxc⟩
    · obtain ⟨c, hc, hyc⟩ := R.points_subset hy
      exact ⟨_, Or.inr (mem_image_of_mem _ hc), mem_image_of_mem π hyc⟩
  existsUnique_point := by
    rintro _ (hc | ⟨c, hc, rfl⟩)
    · obtain ⟨p, ⟨hp, hpc⟩, hu⟩ := M.existsUnique_point _ hc.1
      refine ⟨p, ⟨Or.inl ⟨hp, disjoint_left.1 (hπ.disjoint_outer hc) hpc⟩, hpc⟩, ?_⟩
      rintro q ⟨hq | ⟨y, hy, rfl⟩, hqc⟩
      · exact hu q ⟨hq.1, hqc⟩
      · obtain ⟨d, hd, hyd⟩ := R.points_subset hy
        exact absurd (hπ.mapsTo_interior (curve_subset R hd hyd))
          (disjoint_left.1 (hπ.disjoint_outer hc) hqc)
    · obtain ⟨p, ⟨hp, hpc⟩, hu⟩ := R.existsUnique_point c hc
      refine ⟨π p, ⟨Or.inr (mem_image_of_mem π hp), mem_image_of_mem π hpc⟩, ?_⟩
      rintro q ⟨hq | ⟨y, hy, rfl⟩, hqc⟩
      · obtain ⟨y, hy, rfl⟩ := hqc
        exact absurd (hπ.mapsTo_interior (curve_subset R hc hy)) hq.2
      · exact congrArg π (hu y ⟨hy, (hπ.apply_mem_image_iff (curve_subset R hc)).1 hqc⟩)
  exists_pants := by
    intro x hx
    rcases (hπ.mem_region_pushCurves Subset.rfl).1 hx with ⟨y, hy, rfl⟩ | ⟨hxU, hxM⟩
    · obtain ⟨φ, T, hφ, hyφ, hT, hs⟩ := R.exists_pants y hy
      refine ⟨π ∘ φ, T, hπ.isPieceChart_comp Subset.rfl hφ, ?_, hT, ?_⟩
      · rw [image_comp]
        exact mem_image_of_mem π hyφ
      · rw [image_comp, hπ.seamsIn_pushSeams
          (fun w hw => (mem_region.1 (subset_region hφ.2.2.1 hw)).1), hs, image_image]
        exact image_congr fun s _ => (image_comp π φ s).symm
    · obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M hxM
      have hPU : Disjoint P U := (hP.subset_or_disjoint hπ.isAdapted).resolve_left
        fun hs => hxU (hs hxP)
      obtain ⟨φ, T, hφ, hφP, hT, hs⟩ := hP.exists_chart
      refine ⟨φ, T, hπ.isPieceChart_outside Subset.rfl hP hPU hφ hφP hT, hφP.symm ▸ hxP, hT, ?_⟩
      rw [hφP, hπ.seamsIn_pushSeams_outside R hP hPU, hs]
  seam_meets := by
    rintro A (hA | ⟨B, hB, rfl⟩)
    · obtain ⟨P, ⟨hP, x, hxA, hxP⟩, -⟩ := existsUnique_pants_of_seam M hA.1
      exact ⟨x, hxA, (hπ.mem_region_pushCurves Subset.rfl).2
        (Or.inr ⟨fun hxU => hA.2 ⟨hA.1, x, hxA, hxU⟩, subset_region hP hxP⟩)⟩
    · obtain ⟨y, hyB, hy⟩ := R.seam_meets B hB
      exact ⟨π y, mem_image_of_mem π hyB, (hπ.mem_region_pushCurves Subset.rfl).2
        (Or.inl (mem_image_of_mem π (show y ∈ region I' R.curves from hy)))⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- A standard chart of the marking of the model gives one of the carried marking. -/
theorem isStandardChart_comp {φ : ℂ → Y} (hφ : R.IsStandardChart φ) :
    (hπ.push R).IsStandardChart (π ∘ φ) := by
  refine ⟨hπ.isPieceChart_comp Subset.rfl hφ.1, ?_⟩
  rw [image_comp]
  refine (hπ.seamsIn_pushSeams
    (fun w hw => (mem_region.1 (subset_region hφ.1.2.2.1 hw)).1) R.seams).trans ?_
  rw [hφ.2, image_image]
  exact image_congr fun s _ => (image_comp π φ s).symm

/-- Standard markings give standard markings. -/
theorem isStandard_push (hM : M.IsStandard) (hR : R.IsStandard) : (hπ.push R).IsStandard := by
  intro x hx
  rcases (hπ.mem_region_pushCurves Subset.rfl).1 hx with ⟨y, hy, rfl⟩ | ⟨hxU, hxM⟩
  · obtain ⟨φ, hφ, hyφ⟩ := hR y hy
    exact ⟨π ∘ φ, hπ.isStandardChart_comp hφ, image_comp _ _ _ ▸ mem_image_of_mem π hyφ⟩
  · obtain ⟨φ, hφ, hxφ⟩ := hM x hxM
    have hP : IsPants M (φ '' openHoledDisc 2 pantsHoles) := hφ.1.2.2.1
    have hPU := (hP.subset_or_disjoint hπ.isAdapted).resolve_left fun hs => hxU (hs hxφ)
    refine ⟨φ, ⟨hπ.isPieceChart_outside Subset.rfl hP hPU hφ.1 rfl
      isPantsSeams_standardSeams, ?_⟩, hxφ⟩
    exact (hπ.seamsIn_pushSeams_outside R hP hPU).trans hφ.2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The carried seams after seams of one piece are replaced. -/
theorem pushSeams_replace {Q : Set Y} (hQ : Q ⊆ (I'.boundary Y)ᶜ) (G K : Set (Set Y)) :
    pushSeams M U π ((G \ seamsIn G Q) ∪ K) =
      (pushSeams M U π G \ seamsIn (pushSeams M U π G) (π '' Q)) ∪ (fun A => π '' A) '' K := by
  rw [hπ.seamsIn_pushSeams hQ]
  ext A
  constructor
  · rintro (hA | ⟨B, hB | hB, rfl⟩)
    · refine Or.inl ⟨Or.inl hA, ?_⟩
      rintro ⟨B, ⟨hB, y, hyB, hyQ⟩, rfl⟩
      exact hA.2 ⟨hA.1, π y, mem_image_of_mem π hyB, hπ.mapsTo_interior (hQ hyQ)⟩
    · refine Or.inl ⟨Or.inr ⟨B, hB.1, rfl⟩, ?_⟩
      rintro ⟨B', ⟨-, y, hyB', hyQ⟩, e⟩
      obtain ⟨b, hb, e'⟩ := e.subset (mem_image_of_mem π hyB')
      exact hB.2 ⟨hB.1, b, hb, hπ.eq_of_apply_eq (hQ hyQ) e'.symm ▸ hyQ⟩
    · exact Or.inr ⟨B, hB, rfl⟩
  · rintro (⟨hA | ⟨B, hB, rfl⟩, hA'⟩ | ⟨B, hB, rfl⟩)
    · exact Or.inl hA
    · exact Or.inr ⟨B, Or.inl ⟨hB, fun h => hA' ⟨B, h, rfl⟩⟩, rfl⟩
    · exact Or.inr ⟨B, Or.inr hB, rfl⟩

/-- A braiding move gives a braiding move. -/
theorem isBraidingMove_push (h : R.IsBraidingMove R') :
    (hπ.push R).IsBraidingMove (hπ.push R') := by
  obtain ⟨φ, hφ, hc, hp, hs⟩ := h
  refine ⟨π ∘ φ, hπ.isStandardChart_comp hφ, ?_, ?_, ?_⟩
  · show pushCurves M U π R.curves = _
    rw [hc]
    rfl
  · show pushPoints M U π R.points = _
    rw [hp]
    rfl
  · show pushSeams M U π R.seams = _
    rw [hs, hπ.pushSeams_replace
      (fun w hw => (mem_region.1 (subset_region hφ.1.2.2.1 hw)).1) R'.seams,
      ← image_comp π φ, image_image]
    refine congrArg₂ (· ∪ ·) rfl (image_congr fun s _ => ?_)
    simp only [image_image, Function.comp_apply]

/-- A fusion move gives a fusion move. -/
theorem isFusionMove_push (h : R.IsFusionMove R') :
    (hπ.push R).IsFusionMove (hπ.push R') := by
  obtain ⟨c, hc, φ, hφ, hφc, hpt, hs, hc', hp', hs'⟩ := h
  have hcs : c ⊆ (I'.boundary Y)ᶜ := curve_subset R hc
  have hne : ∀ d ∈ outer M U, d ≠ π '' c := fun d hd e => hd.2
    (e ▸ image_subset_iff.2 fun y hy => hπ.mapsTo_interior (hcs hy))
  have hcurves : (hπ.push R).curves \ {π '' c} = pushCurves M U π (R.curves \ {c}) := by
    ext d
    constructor
    · rintro ⟨hd | ⟨e, he, rfl⟩, hdc⟩
      · exact Or.inl hd
      · exact Or.inr ⟨e, ⟨he, fun h => hdc (h ▸ rfl)⟩, rfl⟩
    · rintro (hd | ⟨e, ⟨he, hec⟩, rfl⟩)
      · exact ⟨Or.inl hd, hne d hd⟩
      · refine ⟨Or.inr ⟨e, he, rfl⟩, fun h => hec ?_⟩
        refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
        · exact (hπ.apply_mem_image_iff hcs).1
            ((show π '' e = π '' c from h) ▸ mem_image_of_mem π hy)
        · exact (hπ.apply_mem_image_iff (curve_subset R he)).1
            ((show π '' e = π '' c from h).symm ▸ mem_image_of_mem π hy)
  refine ⟨π '' c, Or.inr ⟨c, hc, rfl⟩, π ∘ φ, ?_, by rw [image_comp, hφc], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcurves]
    exact hπ.isPieceChart_comp sdiff_subset hφ
  · exact Or.inr (mem_image_of_mem π hpt)
  · rw [image_comp]
    refine (hπ.seamsIn_pushSeams
      (fun w hw => (mem_region.1 (subset_region hφ.2.2.1 hw)).1) R.seams).trans ?_
    rw [hs, image_image]
    exact image_congr fun s _ => (image_comp π φ s).symm
  · show pushCurves M U π R'.curves = _
    rw [hcurves, hc', pushCurves, pushCurves, image_insert_eq, union_insert, image_comp]
  · show pushPoints M U π R'.points = _
    rw [hp', pushPoints, image_insert_eq, union_insert]
    congr 1
    show M.points \ U ∪ π '' (R.points \ c) = (M.points \ U ∪ π '' R.points) \ π '' c
    ext x
    constructor
    · rintro (hx | ⟨y, ⟨hy, hyc⟩, rfl⟩)
      · refine ⟨Or.inl hx, ?_⟩
        rintro ⟨y, hy, rfl⟩
        exact hx.2 (hπ.mapsTo_interior (hcs hy))
      · exact ⟨Or.inr (mem_image_of_mem π hy), fun h => hyc ((hπ.apply_mem_image_iff hcs).1 h)⟩
    · rintro ⟨hx | ⟨y, hy, rfl⟩, hxc⟩
      · exact Or.inl hx
      · exact Or.inr ⟨y, ⟨hy, fun h => hxc (mem_image_of_mem π h)⟩, rfl⟩
  · show pushSeams M U π R'.seams = _
    rw [hs', hπ.pushSeams_replace
      (fun w hw => (mem_region.1 (subset_region hφ.2.2.1 hw)).1) R.seams,
      ← image_comp π φ, image_image]
    refine congrArg₂ (· ∪ ·) rfl (image_congr fun s _ => ?_)
    simp only [image_image, Function.comp_apply]

end IsInnerModel

end BordismPresentation.Markings
