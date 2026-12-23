/-
The graph of a cobordism of the other part of the library as a drawn graph of this library.
-/
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Class
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Diagram
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.Skein.WideStrip

/-!
# A cobordism read in space as a drawn graph

A reading of a cobordism of the other part of the library with adapted collars gives a ribbon graph of this
library in the same bordism: the diagram of the reading, and as embedding the inverse of the
reading on the interior points of its domain.

## Main definitions

* `CGP.FaceReading.cobordismGraph`: the graph.

## Main results

* `CGP.FaceReading.support_cobordismGraph`: it has the same points.
* `CGP.FaceReading.chart_strand`: the embedding on the strands.
* `CGP.FaceReading.mfderiv_inverse`: the differential of the embedding.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.EmbeddedRibbonGraph (readVec)
open RibbonGraphB (level unitSquare openCube)
open QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP.FaceReading

open Canon (collarModel differential)

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [r.AtLeastTwo] {S S' : DecoratedSurface r}
  {W : Canon.DecoratedCobordism S.toOther S'.toOther} (F : FaceReading W)

/-- The interior points of the domain of the reading. -/
def innerDom : Set W.Carrier :=
  F.dom ∩ (collarModel 2).interior W.Carrier

/-- They form an open set. -/
theorem isOpen_innerDom : IsOpen F.innerDom :=
  F.isReading.isOpen.inter ((collarModel 2).isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0))

/-- Their image in space. -/
def spaceNhd : Set (ℝ × ℝ × ℝ) :=
  F.map '' F.innerDom

/-- The differential of the reading is bijective. -/
theorem bijective_mfderiv_map {x : W.Carrier} (hx : x ∈ F.dom) :
    Bijective (mfderiv (collarModel 2) 𝓘(ℝ, ℝ × ℝ × ℝ) F.map x) := by
  let L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ × ℝ :=
    mfderiv (collarModel 2) 𝓘(ℝ, ℝ × ℝ × ℝ) F.map x
  have hinj : Injective L := F.isReading.injective_mfderiv x hx
  exact (show Bijective L from ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp)).1 hinj⟩)

/-- The reading is smooth. -/
theorem contMDiffAt_map {x : W.Carrier} (hx : x ∈ F.dom) :
    ContMDiffAt (collarModel 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F.map x :=
  F.isReading.contMDiffOn.contMDiffAt (F.isReading.isOpen.mem_nhds hx)

/-- At interior points the reading is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_map {x : W.Carrier} (hx : x ∈ F.innerDom) :
    IsLocalDiffeomorphAt (collarModel 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F.map x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx.2
    (eventually_of_mem (F.isReading.isOpen.mem_nhds hx.1) fun _ hy => F.contMDiffAt_map hy)
    (F.bijective_mfderiv_map hx.1)

/-- The image is open. -/
theorem isOpen_spaceNhd : IsOpen F.spaceNhd :=
  Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt F.isOpen_innerDom fun _ hx =>
    F.isLocalDiffeomorphAt_map hx

/-- The inverse of the reading on the interior points. -/
def inverse (h : F.spaceNhd.Nonempty) : ℝ × ℝ × ℝ → W.Carrier :=
  @invFunOn _ _ ⟨h.choose_spec.choose⟩ F.map F.innerDom

/-- It inverts the reading. -/
theorem inverse_map (h : F.spaceNhd.Nonempty) {x : W.Carrier} (hx : x ∈ F.innerDom) :
    F.inverse h (F.map x) = x :=
  haveI : Nonempty W.Carrier := ⟨x⟩
  (F.isReading.injOn.mono inter_subset_left).leftInvOn_invFunOn hx

/-- It is smooth. -/
theorem contMDiffAt_inverse (h : F.spaceNhd.Nonempty) {x : W.Carrier} (hx : x ∈ F.innerDom) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (collarModel 2) ∞ (F.inverse h) (F.map x) := by
  have hf := F.isLocalDiffeomorphAt_map hx
  have hc : ContinuousAt hf.localInverse (F.map x) := hf.localInverse_contMDiffAt.continuousAt
  have hx' : hf.localInverse (F.map x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  refine hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
    hc.preimage_mem_nhds (by rw [hx']; exact F.isOpen_innerDom.mem_nhds hx)] with y hy1 hy2
  have h2 : F.map (hf.localInverse y) = y := hf.localInverse_right_inv hy1
  calc F.inverse h y = F.inverse h (F.map (hf.localInverse y)) := by rw [h2]
    _ = hf.localInverse y := F.inverse_map h hy2

/-- **Its differential** inverts that of the reading. -/
theorem mfderiv_inverse (h : F.spaceNhd.Nonempty) {x : W.Carrier} (hx : x ∈ F.innerDom)
    (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (collarModel 2) (F.inverse h) (F.map x)
      (readVec F.map (collarModel 2) x v) = v := by
  have he : F.inverse h ∘ F.map =ᶠ[𝓝 x] id :=
    eventually_of_mem (F.isOpen_innerDom.mem_nhds hx) fun y hy => F.inverse_map h hy
  have h1 := mfderiv_comp x ((F.contMDiffAt_inverse h hx).mdifferentiableAt (by simp))
    ((F.contMDiffAt_map hx.1).mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, mfderiv_id] at h1
  exact (DFunLike.congr_fun h1 v).symm

/-- The reading preserves the orientation. -/
theorem preservesAt_map {x : W.Carrier} (hx : x ∈ F.innerDom) :
    (Manifold.Orientation.ofOther W.bordism.orientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) F.map x := by
  set f := fun y => _root_.Skein.ofCoords3 (F.map y) with hf
  have h1 : (Manifold.Orientation.ofOther W.bordism.orientation).PreservesAt
      (Manifold.Orientation.euclidean 3) f x := by
    rw [Manifold.Orientation.preservesAt_iff_other]
    have h := F.preserves x hx.1 hx.2
    rwa [← Manifold.Orientation.toOther_euclidean] at h
  have h2 : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation)
      Knot.coords3 (f x) := by
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := ⇑_root_.Skein.ofCoords3)
      (w := F.map x) (RibbonGraphB.preserves_ofCoords3 (F.map x)) ?_
      (Knot.coords3.differentiableAt.mdifferentiableAt)
      (_root_.Skein.ofCoords3.differentiableAt.mdifferentiableAt)
    exact Manifold.Orientation.preservesAt_of_eventuallyEq_id _
      (Eventually.of_forall fun q => _root_.Skein.coords3_ofCoords3 q)
  have h3 := h2.comp h1 Knot.coords3.differentiableAt.mdifferentiableAt
    (_root_.Skein.ofCoords3.differentiableAt.mdifferentiableAt.comp x
      ((F.contMDiffAt_map hx.1).mdifferentiableAt (by simp)))
  rwa [show Knot.coords3 ∘ f = F.map from
    funext fun y => _root_.Skein.coords3_ofCoords3 (F.map y)] at h3

/-- The inverse preserves the orientation. -/
theorem preservesAt_inverse (h : F.spaceNhd.Nonempty) {x : W.Carrier} (hx : x ∈ F.innerDom) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (Manifold.Orientation.ofOther W.bordism.orientation) (F.inverse h) (F.map x) :=
  Manifold.Orientation.PreservesAt.of_comp_right (F.preservesAt_map hx)
    (Manifold.Orientation.preservesAt_of_eventuallyEq_id _
      (eventually_of_mem (F.isOpen_innerDom.mem_nhds hx) fun y hy => F.inverse_map h hy))
    ((F.contMDiffAt_inverse h hx).mdifferentiableAt (by simp))
    ((F.contMDiffAt_map hx.1).mdifferentiableAt (by simp))

/-- The boundary points of the graph are read outside the open cube. -/
theorem isInteriorPoint_of_mem_openCube {x : W.Carrier} (hx : x ∈ W.graph.image)
    (hc : F.map x ∈ openCube) : (collarModel 2).IsInteriorPoint x := by
  by_contra hb
  rw [(collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hb
  rcases (Set.ext_iff.1 W.image_inter_boundary _).1 ⟨hx, hb⟩ with
    ⟨_, ⟨j, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩
  · have h0 : F.map (W.bordism.inFace (S.mark j).pt) ∈ openCube := hc
    rw [F.map_inFace] at h0
    exact lt_irrefl _ h0.2.1
  · have h1 : F.map (W.bordism.outFace (S'.mark j).pt) ∈ openCube := hc
    rw [F.map_outFace] at h1
    exact lt_irrefl _ h1.2.2

omit F in
/-- An inner point of the incoming collar is an interior point. -/
theorem isInteriorPoint_inCollar (y : S.surface.carrier) {u : ℝ} (hu : 0 < u) :
    (collarModel 2).IsInteriorPoint
      (W.bordism.inCollar (y, Canon.Manifold.halfLineMk u)) := by
  rw [(collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hne : Canon.Manifold.halfLineMk u ≠ 0 := fun h => by
    have := congrArg Canon.Manifold.halfLineCoord h
    rw [Canon.Manifold.halfLineCoord_mk, max_eq_left hu.le, Canon.Manifold.halfLineCoord_zero]
      at this
    exact hu.ne' this
  rcases W.bordism.boundary_eq.le hb with ⟨p, hp, e⟩ | ⟨p, -, e⟩
  · exact hne ((congrArg Prod.snd (W.bordism.isOpenEmbedding_inCollar.injective e)).symm.trans hp)
  · exact Set.disjoint_left.1 W.bordism.disjoint_collars (mem_range_self _) ⟨p, e⟩

omit F in
/-- An inner point of the outgoing collar is an interior point. -/
theorem isInteriorPoint_outCollar (y : S'.surface.carrier) {u : ℝ} (hu : 0 < u) :
    (collarModel 2).IsInteriorPoint
      (W.bordism.outCollar (y, Canon.Manifold.halfLineMk u)) := by
  rw [(collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hne : Canon.Manifold.halfLineMk u ≠ 0 := fun h => by
    have := congrArg Canon.Manifold.halfLineCoord h
    rw [Canon.Manifold.halfLineCoord_mk, max_eq_left hu.le, Canon.Manifold.halfLineCoord_zero]
      at this
    exact hu.ne' this
  rcases W.bordism.boundary_eq.le hb with ⟨p, -, e⟩ | ⟨p, hp, e⟩
  · exact Set.disjoint_left.1 W.bordism.disjoint_collars ⟨p, e⟩ (mem_range_self _)
  · exact hne ((congrArg Prod.snd (W.bordism.isOpenEmbedding_outCollar.injective e)).symm.trans hp)

variable (hI : W.HasAdaptedInCollar) (hO : W.HasAdaptedCollar)
  (K : W.graph.openGraph.Colouring (WeightModuleB r))
  (hK : ∀ e, K.ribbon (W.graph.ribbonEquiv e) = Bridge.ofOtherObj (W.graph.strandColour e))

/-- The drawn part of the graph lies over interior points. -/
theorem exists_of_mem_support {p : ℝ × ℝ × ℝ}
    (hp : p ∈ (F.diagram hI hO K hK).support ∩ openCube) :
    ∃ x ∈ W.graph.image, x ∈ F.innerDom ∧ F.map x = p := by
  have key : ∀ x ∈ W.graph.image, F.map x = p →
      ∃ x ∈ W.graph.image, x ∈ F.innerDom ∧ F.map x = p := fun x hx hxp =>
    ⟨x, hx, ⟨F.isReading.image_subset hx,
      F.isInteriorPoint_of_mem_openCube hx (hxp ▸ hp.2)⟩, hxp⟩
  rcases hp.1 with h | h
  · obtain ⟨ρ, s, hs, hsp⟩ := mem_iUnion.1 h
    have hd := W.graph.Icc_subset_domain' (W.graph.ribbonEquiv.symm ρ) hs
    exact key _ (W.graph.curve_mem _ hd) ((F.isReading.strand_eq _ hd).symm.trans hsp)
  · obtain ⟨c, q, hq, hqp⟩ := mem_iUnion.1 h
    exact key _ (W.graph.coupon_mem c hq) ((F.isReading.plaque_eq c hq).symm.trans hqp)

/-- The points of a product near the bottom face come from interior points. -/
theorem bottom_inner {j : Fin (Nat.card S.marks)} {q : ℝ × ℝ} (hq : q ∈ F.bottomSet j) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) F.width) :
    W.bordism.inCollar (F.bottomMap j q, Canon.Manifold.halfLineMk u) ∈ F.innerDom ∧
      F.map (W.bordism.inCollar (F.bottomMap j q, Canon.Manifold.halfLineMk u)) =
        (q.1, q.2, F.scale * u) :=
  have h := F.bottom_product j q hq u (Ioo_subset_Ico_self hu)
  ⟨⟨h.1, isInteriorPoint_inCollar _ hu.1⟩, h.2⟩

/-- The points of a product near the top face come from interior points. -/
theorem top_inner {j : Fin (Nat.card S'.marks)} {q : ℝ × ℝ} (hq : q ∈ F.topSet j) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) F.width) :
    W.bordism.outCollar (F.topMap j q, Canon.Manifold.halfLineMk u) ∈ F.innerDom ∧
      F.map (W.bordism.outCollar (F.topMap j q, Canon.Manifold.halfLineMk u)) =
        (q.1, q.2, 1 - F.scale * u) :=
  have h := F.top_product j q hq u (Ioo_subset_Ico_self hu)
  ⟨⟨h.1, isInteriorPoint_outCollar _ hu.1⟩, h.2⟩

/-- The embedding into the bordism of this library. -/
def embedding (h : F.spaceNhd.Nonempty) : ℝ × ℝ × ℝ → (BordismB.ofOther W.bordism).carrier :=
  BordismB.ofOtherDiffeomorph W.bordism ∘ F.inverse h

/-- The products at the bottom face. -/
theorem exists_isProductEnd_bottom (j : Fin (Nat.card S.marks)) :
    ∃ h, IsProductEnd (BordismB.ofOther W.bordism).inCollar F.spaceNhd (F.embedding h) false
      (F.bottom j, F.bottomVec j, (S.mark j).colour, (S.mark j).positive) (S.mark j) := by
  obtain ⟨hU, hmem, -, hpt, -⟩ := F.bottomMap_spec j
  have hh : F.width / 2 ∈ Ioo (0 : ℝ) F.width := ⟨half_pos F.width_pos, half_lt_self F.width_pos⟩
  have h : F.spaceNhd.Nonempty := ⟨_, mem_image_of_mem F.map (F.bottom_inner hmem hh).1⟩
  refine ⟨h, rfl, rfl, F.bottomMap j, fun u => F.scale * u, F.bottomSet j, F.width, hU, hmem,
    F.width_pos, by fun_prop, fun u hu => ⟨mul_pos F.scale_pos hu.1,
      (mul_lt_mul_of_pos_left hu.2 F.scale_pos).trans F.scale_width⟩, ?_, hpt,
    F.mfderiv_bottomVec j, fun q hq u hu => ?_⟩
  · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto' (by fun_prop) 0 _ (by simp [RibbonGraphB.level])
  · obtain ⟨hin, hval⟩ := F.bottom_inner hq hu
    refine ⟨hval ▸ mem_image_of_mem F.map hin, ?_⟩
    show BordismB.ofOtherDiffeomorph W.bordism (F.inverse h (q.1, q.2, F.scale * u)) = _
    rw [← hval, F.inverse_map h hin, ← BordismB.halfLineMk_eq]
    rfl

/-- The products at the top face. -/
theorem exists_isProductEnd_top (j : Fin (Nat.card S'.marks)) :
    ∃ h, IsProductEnd (BordismB.ofOther W.bordism).outCollar F.spaceNhd (F.embedding h) true
      (F.top j, F.topVec j, (S'.mark j).colour, (S'.mark j).positive) (S'.mark j) := by
  obtain ⟨hU, hmem, -, hpt, -⟩ := F.topMap_spec j
  have hh : F.width / 2 ∈ Ioo (0 : ℝ) F.width := ⟨half_pos F.width_pos, half_lt_self F.width_pos⟩
  have h : F.spaceNhd.Nonempty := ⟨_, mem_image_of_mem F.map (F.top_inner hmem hh).1⟩
  refine ⟨h, rfl, rfl, F.topMap j, fun u => 1 - F.scale * u, F.topSet j, F.width, hU, hmem,
    F.width_pos, by fun_prop, fun u hu => ⟨by
      linarith [(mul_lt_mul_of_pos_left hu.2 F.scale_pos).trans F.scale_width],
      by linarith [mul_pos F.scale_pos hu.1]⟩, ?_, hpt,
    F.mfderiv_topVec j, fun q hq u hu => ?_⟩
  · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto' (by fun_prop) 0 _ (by simp [RibbonGraphB.level])
  · obtain ⟨hin, hval⟩ := F.top_inner hq hu
    refine ⟨hval ▸ mem_image_of_mem F.map hin, ?_⟩
    show BordismB.ofOtherDiffeomorph W.bordism (F.inverse h (q.1, q.2, 1 - F.scale * u)) = _
    rw [← hval, F.inverse_map h hin, ← BordismB.halfLineMk_eq]
    rfl

/-- **The graph of the reading.** -/
def cobordismGraph : CobordismGraph (S := S) (S' := S') (BordismB.ofOther W.bordism) where
  bottom := F.bottomBoundary
  top := F.topBoundary
  diagram := F.diagram hI hO K hK
  nhd := F.spaceNhd
  chart := F.embedding
  isOpen_nhd := F.isOpen_spaceNhd
  support_subset_nhd p hp := by
    obtain ⟨x, -, hx, rfl⟩ := F.exists_of_mem_support hI hO K hK hp
    exact mem_image_of_mem _ hx
  contMDiffOn_chart h := by
    rintro _ ⟨x, hx, rfl⟩
    exact ((BordismB.ofOtherDiffeomorph W.bordism).contMDiff.contMDiffAt.comp (F.map x)
      (F.contMDiffAt_inverse h hx)).contMDiffWithinAt
  injOn_chart h := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    have e' := (BordismB.ofOtherDiffeomorph W.bordism).injective e
    rw [F.inverse_map h hx, F.inverse_map h hy] at e'
    rw [e']
  preservesAt_chart h := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _
      ((F.contMDiffAt_inverse h hx).mdifferentiableAt (by simp))).2
      (F.preservesAt_inverse h hx)
  bottom_end := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, S.mark_mem j, F.exists_isProductEnd_bottom j⟩
  marks_bottom p hp := by
    obtain ⟨j, rfl⟩ := S.exists_mark_eq hp
    exact ⟨_, mem_range_self j, F.exists_isProductEnd_bottom j⟩
  top_end := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, S'.mark_mem j, F.exists_isProductEnd_top j⟩
  marks_top p hp := by
    obtain ⟨j, rfl⟩ := S'.exists_mark_eq hp
    exact ⟨_, mem_range_self j, F.exists_isProductEnd_top j⟩

/-- The embedding takes a point read in the open cube back to the point. -/
theorem embedding_map (h : F.spaceNhd.Nonempty) {x : W.Carrier} (hx : x ∈ W.graph.image)
    (hint : (collarModel 2).IsInteriorPoint x) :
    F.embedding h (F.map x) = BordismB.ofOtherDiffeomorph W.bordism x :=
  congrArg _ (F.inverse_map h ⟨F.isReading.image_subset hx, hint⟩)

/-- The embedding at a point of a strand. -/
theorem chart_strand (h : F.spaceNhd.Nonempty) (e : W.graph.Strand) {s : ℝ}
    (hs : s ∈ W.graph.domain e) (hint : (collarModel 2).IsInteriorPoint (W.graph.curve e s)) :
    F.embedding h (F.isReading.strand e s) =
      BordismB.ofOtherDiffeomorph W.bordism (W.graph.curve e s) := by
  rw [F.isReading.strand_eq e hs]
  exact F.embedding_map h (W.graph.curve_mem e hs) hint

/-- **The graph has the same points.** -/
theorem support_cobordismGraph :
    (F.cobordismGraph hI hO K hK).support =
      BordismB.ofOtherDiffeomorph W.bordism '' W.graph.image := by
  apply Subset.antisymm
  · rintro z ((hz | ⟨_, ⟨m, hm, rfl⟩, rfl⟩) | ⟨_, ⟨m, hm, rfl⟩, rfl⟩)
    · obtain ⟨h, p, hp, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨x, hx, hxd, rfl⟩ := F.exists_of_mem_support hI hO K hK hp
      exact ⟨x, hx, (F.embedding_map h hx hxd.2).symm⟩
    · obtain ⟨j, rfl⟩ := S.exists_mark_eq hm
      exact ⟨_, ((Set.ext_iff.1 W.image_inter_boundary _).2
        (Or.inl ⟨_, ⟨j, rfl⟩, rfl⟩)).1, (inEnd_ofOther W _).symm⟩
    · obtain ⟨j, rfl⟩ := S'.exists_mark_eq hm
      exact ⟨_, ((Set.ext_iff.1 W.image_inter_boundary _).2
        (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩)).1, (outEnd_ofOther W _).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hint : (collarModel 2).IsInteriorPoint x
    · refine Or.inl (Or.inl (mem_iUnion.2 ⟨⟨_, mem_image_of_mem F.map
        ⟨F.isReading.image_subset hx, hint⟩⟩, F.map x, ⟨?_, F.mem_openCube x hx hint⟩,
        F.embedding_map _ hx hint⟩))
      rcases hx with hx | hx
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (0 : ℝ) 1, W.graph.curve e t = W.graph.curve e s := by
          rcases e with i | i
          · exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, congrArg (·.proj)
              (RibbonSkein.OtherBridge.periodic_eq_fract (W.graph.isFramedLinkBand.periodic i) t)⟩
          · exact ⟨t, ht, rfl⟩
        refine Or.inl (mem_iUnion.2 ⟨W.graph.ribbonEquiv e, s, hs, ?_⟩)
        show F.isReading.strand (W.graph.ribbonEquiv.symm (W.graph.ribbonEquiv e)) s = _
        rw [Equiv.symm_apply_apply,
          F.isReading.strand_eq e (W.graph.Icc_subset_domain' e hs), hst]
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
        rw [← RibbonSkein.OtherBridge.unitSquare_eq] at hq
        exact Or.inr (mem_iUnion.2 ⟨c, q, hq, F.isReading.plaque_eq c hq⟩)
    · rw [(collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hint
      rcases (Set.ext_iff.1 W.image_inter_boundary _).1 ⟨hx, hint⟩ with
        ⟨_, ⟨j, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩
      · exact Or.inl (Or.inr ⟨_, ⟨_, S.mark_mem j, rfl⟩, inEnd_ofOther W _⟩)
      · exact Or.inr ⟨_, ⟨_, S'.mark_mem j, rfl⟩, outEnd_ofOther W _⟩

end CGP.FaceReading

end
