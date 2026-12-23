import Canon.Bridge.Proofs.Export.Skein.SeparatedEnds
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryEdges
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.BackPiece
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Basic

/-!
# Normal diagrams by separating ends

In a triangulation in which no face has two sides on one edge, a transverse tangle with separable
ends which has no back piece is isotopic to an embedded diagram of the same kind: separating the
ends changes nothing over the interior edges and keeps each end on its boundary edge, so it meets
each edge once for each of the old parameters over it, and it makes no back piece.

## Main results

* `Export.exists_backPiece_of_mem_inner`: a strand between two points of one edge, off the
  skeleton in between, is a back piece.
* `Export.exists_normalDiagram`: the embedded diagram with its numbers of crossings.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Export

variable {S : Canon.MarkedSurface} (T : Canon.IdealTriangulation S)

/-- A path in an open face between unmarked ends is the image of a path in the closed triangle,
when the sides of the face are on different edges. -/
theorem exists_lift_face {g : Fin T.numFaces} (hs : Injective (T.side g)) {γ : ℝ → S.carrier}
    {a b : ℝ} (hab : a < b) (hγ : ContinuousOn γ (Icc a b))
    (hm : ∀ t ∈ Icc a b, γ t ∉ S.marked) (hint : MapsTo γ (Ioo a b) (T.openFace g)) :
    ∃ z : ℝ → EuclideanPlane, ContinuousOn z (Icc a b) ∧
      MapsTo z (Ioo a b) stdTriangleInterior ∧
      ∀ t ∈ Icc a b, z t ∈ stdTriangle ∧ T.face g (z t) = γ t := by
  set K : Set EuclideanPlane := {z | z ∈ stdTriangle ∧ T.face g z ∉ S.marked}
  have hK : InjOn (T.face g) K := by
    intro z hz w hw h
    rcases mem_stdTriangle_cases hw.1 with hi | ⟨k, hk⟩ | ⟨n, rfl⟩
    · exact (T.eq_of_face_eq_interior hz.1 hi h).2
    · obtain ⟨l, hl, hside⟩ := T.exists_side_of_face_mem_inner hz.1
        (h.symm ▸ (T.face_side g k).mapsTo hk)
      obtain rfl := hs hside
      exact (T.face_side g l).injOn hl hk h
    · exact absurd (T.face_vertex_mem_marked g n) hw.2
  have hclosed : ∀ D : Set EuclideanPlane, IsClosed D →
      IsClosed (Icc a b ∩ γ ⁻¹' (T.face g '' (D ∩ stdTriangle))) := fun D hD =>
    hγ.preimage_isClosed_of_isClosed isClosed_Icc
      ((isCompact_stdTriangle.inter_left hD).image_of_continuousOn
        ((T.face_continuousOn g).mono inter_subset_right)).isClosed
  have hsur : ∀ t ∈ Icc a b, γ t ∈ T.face g '' K := by
    have hsub : Icc a b ⊆ Icc a b ∩ γ ⁻¹' (T.face g '' (univ ∩ stdTriangle)) :=
      (closure_Ioo hab.ne).symm.subset.trans <| closure_minimal (fun t ht =>
        ⟨Ioo_subset_Icc_self ht, by
          obtain ⟨u, hu, e⟩ := hint ht
          exact ⟨u, ⟨mem_univ u, stdTriangleInterior_subset hu⟩, e⟩⟩) (hclosed univ isClosed_univ)
    intro t ht
    obtain ⟨u, hu, e⟩ := (hsub ht).2
    exact ⟨u, ⟨hu.2, e.symm ▸ hm t ht⟩, e⟩
  set z : ℝ → EuclideanPlane := fun t => invFunOn (T.face g) K (γ t)
  have hz : ∀ t ∈ Icc a b, z t ∈ K ∧ T.face g (z t) = γ t := fun t ht =>
    ⟨invFunOn_mem (hsur t ht), invFunOn_eq (hsur t ht)⟩
  refine ⟨z, continuousOn_iff_isClosed.2 fun D hD =>
      ⟨Icc a b ∩ γ ⁻¹' (T.face g '' (D ∩ stdTriangle)), hclosed D hD, ?_⟩,
    fun t ht => ?_, fun t ht => ⟨(hz t ht).1.1, (hz t ht).2⟩⟩
  · ext t
    refine ⟨fun ⟨hD', ht⟩ => ⟨⟨ht, z t, ⟨hD', (hz t ht).1.1⟩, (hz t ht).2⟩, ht⟩,
      fun ⟨⟨_, u, hu, e⟩, ht⟩ => ⟨?_, ht⟩⟩
    show z t ∈ D
    rw [hK (hz t ht).1 ⟨hu.2, e.symm ▸ hm t ht⟩ ((hz t ht).2.trans e.symm)]
    exact hu.1
  · obtain ⟨u, hu, e⟩ := hint ht
    have htI := Ioo_subset_Icc_self ht
    rw [hK (hz t htI).1 ⟨stdTriangleInterior_subset hu, T.notMem_marked g u hu⟩
      ((hz t htI).2.trans e.symm)]
    exact hu

/-- The skeleton has, besides the marked points, only points of open edges. -/
theorem exists_mem_inner_of_mem_skeleton {x : S.carrier} (hx : x ∈ T.skeleton)
    (hm : x ∉ S.marked) : ∃ e, x ∈ (T.edge e).inner :=
  mem_iUnion.1 (hx.resolve_left hm)

/-- When no face has two sides on one edge, a part of a strand between two points of one edge which
misses the skeleton in between is a back piece. -/
theorem exists_backPiece_of_mem_inner (hinj : ∀ f, Injective (T.side f))
    {α : Canon.Skein.Tangle S.punctured} {c : Fin α.numLoops ⊕ Fin α.numArcs} {a b : ℝ}
    (hab : a < b) (ha : a ∈ times c) (hb : b ∈ times c) {e : Fin T.numEdges}
    (hae : α.strandShadow c a ∈ (T.edge e).inner) (hbe : α.strandShadow c b ∈ (T.edge e).inner)
    (hoff : ∀ t ∈ Ioo a b, α.strandShadow c t ∉ T.skeleton) :
    ∃ p z, T.IsBackPiece α c a b p z := by
  have hI : Icc a b ⊆ times c :=
    (Canon.IdealTriangulation.isPreconnected_times c).Icc_subset ha hb
  have hγ : ContinuousOn (α.strandShadow c) (Icc a b) :=
    (Canon.IdealTriangulation.continuousOn_strandShadow c).mono hI
  obtain ⟨g, hg⟩ := T.exists_subset_openFace
    (isPreconnected_Ioo.image _ (hγ.mono Ioo_subset_Icc_self))
    ((nonempty_Ioo.2 hab).image (α.strandShadow c))
    (disjoint_left.2 (forall_mem_image.2 hoff))
  obtain ⟨z, hzc, hzi, hz⟩ := exists_lift_face T (hinj g) hab hγ
    (fun t _ => Canon.IdealTriangulation.strandShadow_notMem_marked c t)
    fun t ht => hg (mem_image_of_mem _ ht)
  obtain ⟨hza, hea⟩ := hz a (left_mem_Icc.2 hab.le)
  obtain ⟨hzb, heb⟩ := hz b (right_mem_Icc.2 hab.le)
  obtain ⟨k, hk, hka⟩ := T.exists_side_of_face_mem_inner hza (hea.symm ▸ hae)
  obtain ⟨l, hl, hlb⟩ := T.exists_side_of_face_mem_inner hzb (heb.symm ▸ hbe)
  obtain rfl : k = l := hinj g (hka.trans hlb.symm)
  exact ⟨(g, k), z,
    { lt := hab
      left_mem := ha
      right_mem := hb
      left_mem_skeleton := .inr (mem_iUnion.2 ⟨e, hae⟩)
      right_mem_skeleton := .inr (mem_iUnion.2 ⟨e, hbe⟩)
      continuousOn := hzc
      mapsTo := hzi
      face_eq := fun t ht => (hz t ht).2
      left_side := hk
      right_side := hl }⟩

/-- A strand is over a boundary edge only at an end. -/
theorem exists_endTime_of_mem_boundary {α : Canon.Skein.Tangle S.punctured}
    {c : Fin α.numLoops ⊕ Fin α.numArcs} {t : ℝ} (ht : t ∈ times c) {e : Fin T.numEdges}
    (he : (T.edge e).IsBoundary) (h : α.strandShadow c t ∈ (T.edge e).inner) :
    ∃ i b, c = .inr i ∧ endTime b = t := by
  have hb : (𝓡∂ 2).IsBoundaryPoint (strandPos α c t) :=
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (he h)
  rcases c with i | i
  · exact absurd hb (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (α.isTangleBand.loop_interior i t))
  · obtain ⟨b, hb'⟩ := α.mem_endTimes_of_boundary i ht hb
    exact ⟨i, b, rfl, hb'⟩

/-- The points of an embedded diagram over a set are the images of the parameters over it, one
period for each loop. -/
theorem ncard_image_inter_of_isEmbeddedDiagram {α : Canon.Skein.Tangle S.punctured}
    (h : α.IsEmbeddedDiagram) (A : Set S.carrier) :
    ((fun z : S.punctured × ℝ => (z.1 : S.carrier)) '' α.image ∩ A).ncard =
      {p : (Fin α.numLoops ⊕ Fin α.numArcs) × ℝ |
        p.2 ∈ Sum.elim (fun _ => Ico (0 : ℝ) 1) (fun _ => Icc 0 1) p.1 ∧
          α.strandShadow p.1 p.2 ∈ A}.ncard := by
  set P := {p : (Fin α.numLoops ⊕ Fin α.numArcs) × ℝ |
    p.2 ∈ Sum.elim (fun _ => Ico (0 : ℝ) 1) (fun _ => Icc 0 1) p.1 ∧
      α.strandShadow p.1 p.2 ∈ A}
  have himg : (fun z : S.punctured × ℝ => (z.1 : S.carrier)) '' α.image ∩ A =
      (fun p : (Fin α.numLoops ⊕ Fin α.numArcs) × ℝ => α.strandShadow p.1 p.2) '' P := by
    ext x
    constructor
    · rintro ⟨hx, hxA⟩
      obtain ⟨c, t, ht, rfl⟩ := Canon.IdealTriangulation.mem_surfaceShadow_iff.1 hx
      rcases c with i | i
      · have hper : α.loop i (Int.fract t) = α.loop i t := by
          rw [Int.fract]
          simpa using ((α.isTangleBand.loops.periodic i).int_mul ⌊t⌋).sub_eq t
        have e : α.strandShadow (.inl i) (Int.fract t) = α.strandShadow (.inl i) t :=
          congrArg (fun z : FramedPoint S.punctured => (z.proj.1 : S.carrier)) hper
        exact ⟨(.inl i, Int.fract t),
          ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, e.symm ▸ hxA⟩, e⟩
      · exact ⟨(.inr i, t), ⟨ht, hxA⟩, rfl⟩
    · rintro ⟨⟨c, t⟩, ⟨ht, htA⟩, rfl⟩
      refine ⟨Canon.IdealTriangulation.mem_surfaceShadow_iff.2 ⟨c, t, ?_, rfl⟩, htA⟩
      rcases c with i | i
      exacts [mem_univ t, ht]
  rw [himg]
  refine InjOn.ncard_image ?_
  obtain ⟨-, -, h₁, h₂, h₃⟩ := h
  rintro ⟨i | i, s⟩ ⟨hs, -⟩ ⟨j | j, t⟩ ⟨ht, -⟩ e
  · obtain ⟨rfl, k, rfl⟩ := h₁ i j s t (Subtype.ext e)
    have hk1 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
    have hk2 : -1 < (k : ℝ) := by linarith [hs.2, ht.1]
    obtain rfl : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast hk1
      have h2 : -1 < k := by exact_mod_cast hk2
      omega
    simp
  · exact absurd (Subtype.ext e) (h₂ i j s t ht)
  · exact absurd (Subtype.ext e.symm) (h₂ j i t s hs)
  · obtain ⟨rfl, rfl⟩ := h₃ i j s hs t ht (Subtype.ext e)
    rfl

/-- **Normal diagrams by separating ends.**  In a triangulation in which no face has two sides on
one edge, a transverse tangle with separable ends, whose loops meet the skeleton and which has no
back piece, is isotopic to an embedded diagram with these properties which crosses each edge once
for each parameter of the tangle over it. -/
theorem exists_normalDiagram (hinj : ∀ f, Injective (T.side f))
    (α : Canon.Skein.StatedTangle S.punctured) (hsep : HasSeparableEnds α.toTangle)
    (htr : T.IsTransverseTangle α.toTangle)
    (hloop : ∀ l, ∃ t, α.toTangle.strandShadow (.inl l) t ∈ T.skeleton)
    (hback : ∀ c a b p z, ¬ T.IsBackPiece α.toTangle c a b p z) :
    ∃ α' : Canon.Skein.StatedTangle S.punctured, StatedTangle.IsIsotopic α α' ∧
      α'.toTangle.IsEmbeddedDiagram ∧ T.IsTransverseTangle α'.toTangle ∧
      (∀ l, ∃ t, α'.toTangle.strandShadow (.inl l) t ∈ T.skeleton) ∧
      (∀ c a b p z, ¬ T.IsBackPiece α'.toTangle c a b p z) ∧
      ∀ e, T.crossingCount α'.toTangle e =
        {p : (Fin α.numLoops ⊕ Fin α.numArcs) × ℝ |
          p.2 ∈ Sum.elim (fun _ => Ico (0 : ℝ) 1) (fun _ => Icc 0 1) p.1 ∧
            α.toTangle.strandShadow p.1 p.2 ∈ (T.edge e).inner}.ncard := by
  -- away from the interior edges there is room for the motion
  set D : Set S.carrier := ⋃ e : {e // (T.edge e).IsInterior}, (T.edge e.1).image
  have hD : IsClosed D := isClosed_iUnion_of_finite fun e =>
    (isCompact_Icc.image_of_continuousOn (T.edge e.1).continuousOn).isClosed
  have hDv : ∀ e, (T.edge e).IsInterior → (T.edge e).inner ⊆ D := fun e he =>
    (image_mono Ioo_subset_Icc_self).trans
      (subset_iUnion (fun e : {e // (T.edge e).IsInterior} => (T.edge e.1).image) ⟨e, he⟩)
  have hW : ∀ x ∈ sharedEnds α.toTangle, (Subtype.val ⁻¹' Dᶜ : Set S.punctured) ∈ 𝓝 x := by
    rintro x ⟨q, -, -, rfl, -⟩
    refine (hD.isOpen_compl.preimage continuous_subtype_val).mem_nhds fun hxD => ?_
    obtain ⟨⟨e, he⟩, s, hs, hse⟩ := mem_iUnion.1 hxD
    have hb : ((α.toTangle.endPoint q).proj.1 : S.carrier) ∈ S.boundary :=
      (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary q.1 q.2)
    have hnm : ((α.toTangle.endPoint q).proj.1 : S.carrier) ∉ S.marked :=
      (α.toTangle.endPoint q).proj.1.2
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · exact hnm (hse ▸ (T.edge e).zero_mem)
    · exact hnm (hse ▸ (T.edge e).one_mem)
    · exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        (he (hse ▸ mem_image_of_mem _ hs')) hb
  obtain ⟨loop, arc, hT, C, hC, hCW, hemb, hiso, hmove, hedge⟩ :=
    exists_separatedEnds S.puncturedOrientation α.toTangle hsep hW
  set β : Canon.Skein.Tangle S.punctured := ⟨α.numLoops, α.numArcs, loop, arc, hT⟩
  have hold : ∀ c, ∀ t ∈ times c, (strandPos α.toTangle c t ∉ C →
      strandPos β c t = strandPos α.toTangle c t) ∧
      (strandPos α.toTangle c t ∈ C → strandPos β c t ∈ C) := by
    rintro (i | i) t ht
    · exact ⟨fun h => congrArg Prod.fst ((hmove (.inl (i, t))).1 h), (hmove (.inl (i, t))).2⟩
    · exact ⟨fun h => congrArg Prod.fst ((hmove (.inr (i, ⟨t, ht⟩))).1 h),
        (hmove (.inr (i, ⟨t, ht⟩))).2⟩
  -- over an interior edge nothing has moved
  have hnot : ∀ e, (T.edge e).IsInterior → ∀ x ∈ C, (x : S.carrier) ∉ (T.edge e).inner :=
    fun e he x hx h => hCW hx (hDv e he h)
  have hint : ∀ c, ∀ t ∈ times c, ∀ e, (T.edge e).IsInterior →
      (β.strandShadow c t ∈ (T.edge e).inner ↔ α.toTangle.strandShadow c t ∈ (T.edge e).inner) ∧
      (α.toTangle.strandShadow c t ∈ (T.edge e).inner → strandPos α.toTangle c t ∉ C) := by
    intro c t ht e he
    refine ⟨?_, fun h hc => hnot e he _ hc h⟩
    by_cases hc : strandPos α.toTangle c t ∈ C
    · exact iff_of_false (hnot e he _ ((hold c t ht).2 hc)) (hnot e he _ hc)
    · exact iff_of_eq (congrArg (fun x : S.punctured => (x : S.carrier) ∈ (T.edge e).inner)
        ((hold c t ht).1 hc))
  -- the ends have stayed on their edges
  have hends : ∀ i b, ∃ e, α.toTangle.strandShadow (.inr i) (endTime b) ∈ (T.edge e).inner ∧
      β.strandShadow (.inr i) (endTime b) ∈ (T.edge e).inner := by
    intro i b
    have hx : (α.toTangle.endPoint (i, b)).proj.1 ∈ connectedComponentIn
        ((𝓡∂ 2).boundary S.punctured) (α.toTangle.endPoint (i, b)).proj.1 :=
      mem_connectedComponentIn (α.isTangleBand.end_boundary i b)
    obtain ⟨e, he, -⟩ := T.exists_inner_subset_of_isPreconnected ⟨_, mem_image_of_mem _ hx⟩
      (isPreconnected_connectedComponentIn.image (Subtype.val : S.punctured → S.carrier)
        continuous_subtype_val.continuousOn)
      (image_subset_iff.2 fun y hy => (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
        (connectedComponentIn_subset ((𝓡∂ 2).boundary S.punctured) _ hy))
      (forall_mem_image.2 fun y _ => y.2)
    exact ⟨e, he (mem_image_of_mem _ hx), he (mem_image_of_mem _ (hedge (i, b)))⟩
  have hiff : ∀ c, ∀ t ∈ times c, ∀ e,
      β.strandShadow c t ∈ (T.edge e).inner ↔ α.toTangle.strandShadow c t ∈ (T.edge e).inner := by
    intro c t ht e
    rcases (T.edge e).isInterior_or_isBoundary with he | he
    · exact (hint c t ht e he).1
    have huniq : ∀ {x : S.carrier} {e' : Fin T.numEdges}, x ∈ (T.edge e).inner →
        x ∈ (T.edge e').inner → e = e' := fun h h' =>
      by_contra fun hne => disjoint_left.1 (T.edge_disjoint hne) h h'
    constructor <;> intro h
    · obtain ⟨i, b, rfl, rfl⟩ := exists_endTime_of_mem_boundary T (α := β) ht he h
      obtain ⟨e', hα, hβ'⟩ := hends i b
      exact huniq h hβ' ▸ hα
    · obtain ⟨i, b, rfl, rfl⟩ :=
        exists_endTime_of_mem_boundary T (α := α.toTangle) ht he h
      obtain ⟨e', hα, hβ'⟩ := hends i b
      exact huniq h hα ▸ hβ'
  have hskel : ∀ c, ∀ t ∈ times c,
      α.toTangle.strandShadow c t ∈ T.skeleton → β.strandShadow c t ∈ T.skeleton := by
    intro c t ht h
    obtain ⟨e, he⟩ := exists_mem_inner_of_mem_skeleton T h
      (Canon.IdealTriangulation.strandShadow_notMem_marked c t)
    exact .inr (mem_iUnion.2 ⟨e, (hiff c t ht e).2 he⟩)
  refine ⟨⟨β, α.state⟩, hiso α.state, hemb, fun c t ht e he h => ?_, fun l => ?_,
    fun c a b p z h => ?_, fun e => ?_⟩
  · obtain ⟨s, hs, hse, hli⟩ := htr c t ht e he ((hint c t ht e he).1.1 h)
    have hti : t ∈ innerTimes c := Canon.IdealTriangulation.mem_innerTimes_of_isInterior
      (α := α.toTangle) ht he ((hint c t ht e he).1.1 h)
    have hev : β.strandShadow c =ᶠ[𝓝 t] α.toTangle.strandShadow c := by
      have hcont : ContinuousAt (strandPos α.toTangle c) t :=
        ((contMDiffOn_strandPos (T := α.toTangle) c).continuousOn).continuousAt
          (mem_of_superset ((isOpen_innerTimes c).mem_nhds hti) (innerTimes_subset_times c))
      filter_upwards [(isOpen_innerTimes c).mem_nhds hti,
        hcont.preimage_mem_nhds (hC.isOpen_compl.mem_nhds
          ((hint c t ht e he).2 ((hint c t ht e he).1.1 h)))] with u hu hu'
      exact congrArg Subtype.val ((hold c u (innerTimes_subset_times c hu)).1 hu')
    refine ⟨s, hs, hse.trans hev.self_of_nhds.symm, ?_⟩
    have hv : (curveVelocity (𝓡∂ 2) (β.strandShadow c) t : EuclideanSpace ℝ (Fin 2)) =
        curveVelocity (𝓡∂ 2) (α.toTangle.strandShadow c) t :=
      DFunLike.congr_fun hev.mfderiv_eq (1 : ℝ)
    rwa [hv]
  · obtain ⟨t, ht⟩ := hloop l
    exact ⟨t, hskel (.inl l) t (mem_univ t) ht⟩
  · have hI : Icc a b ⊆ times c :=
      (Canon.IdealTriangulation.isPreconnected_times c).Icc_subset h.left_mem h.right_mem
    obtain ⟨q, w, hw⟩ := exists_backPiece_of_mem_inner T hinj (α := α.toTangle) h.lt
      h.left_mem h.right_mem ((hiff c a h.left_mem _).1 h.left_mem_inner.1)
      ((hiff c b h.right_mem _).1 h.left_mem_inner.2) fun t ht hs =>
        (T.disjoint_openFace_skeleton p.1).notMem_of_mem_left (h.mem_openFace ht)
          (hskel c t (hI (Ioo_subset_Icc_self ht)) hs)
    exact hback c a b q w hw
  · show T.crossingCount β e = _
    rw [Canon.IdealTriangulation.crossingCount, ncard_image_inter_of_isEmbeddedDiagram hemb]
    refine congrArg Set.ncard (Set.ext fun ⟨c, t⟩ => and_congr_right fun ht => hiff c t ?_ e)
    rcases c with i | i
    exacts [mem_univ t, ht]

end Export

end
