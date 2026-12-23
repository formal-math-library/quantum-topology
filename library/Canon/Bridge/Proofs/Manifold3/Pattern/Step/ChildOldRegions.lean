/-
Regions of a child that reach off the surface.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.ChildCover
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildSquares
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Placing
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RegionOpen

/-!
# Old regions in a child

A point of the lifted boundary of a child off the surface and off the web lies over a part of a
parent region, a component of the lifted boundary off the parent web and the surface, which lies
in one piece.  Its component in the child is what lies over that part together with what hangs on
it over the surface.  So a parent region that avoids the surface lifts whole to the child at the
vertex of its piece, and a region of a cell stays one of the same faces.

## Main results

* `Manifold3.Pattern.Cut.web_inter_region_subset`: in the region of a vertex the web is that of
  the faces there.
* `Manifold3.Pattern.Cut.child_component`: the component of a child at a point off the surface.
* `Manifold3.Pattern.Cut.child_component_of_disjoint`: a parent region off the surface lifts
  whole.
* `Manifold3.Pattern.Cut.child_isCellRegion_of_disjoint`: with the same cell.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Manifold3.Pattern

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G : Type} [Group G]
  {F : Type} [MulAction G F] {D : SimpleGraph F} {m : Marking X}

namespace Stage

variable (st : Stage m p G D)

/-- A region that avoids a set is a component off the web and the set. -/
theorem regions_eq_component_of_disjoint {r S : Set W} (hr : r ∈ regions p D st.place st.link)
    (hd : Disjoint r S) {w : W} (hw : w ∈ r) :
    r = connectedComponentIn (p ⁻¹' boundary 3 X \ (web D st.place st.link univ ∪ S)) w := by
  obtain ⟨w', -, rfl⟩ := hr
  rw [connectedComponentIn_eq hw] at hd ⊢
  refine Subset.antisymm ?_ (connectedComponentIn_mono w
    (sdiff_subset_sdiff_right subset_union_left))
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (connectedComponentIn_subset _ _ hw)) fun z hz => ?_
  obtain ⟨hz₁, hz₂⟩ := connectedComponentIn_subset _ _ hz
  exact ⟨hz₁, fun h => h.elim hz₂ (hd.notMem_of_mem_left hz)⟩

end Stage

namespace Cut

variable {X' : Type} [TopologicalSpace X'] {m' : Marking X'} [T2Space X] (c : Cut m m')
  (hp : Canon.IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W] (st : Stage m p G D)

include hp in
/-- **In the region of a vertex the web is that of the faces there.** -/
theorem web_inter_region_subset (hb : IsClosed (boundary 3 X))
    (v : Canon.Piece (p w₀) c.C.surfaceᶜ) :
    web D st.place st.link univ ∩ c.C.region hp w₀ v ⊆
      web D st.place st.link {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} := by
  rintro z ⟨hz, hzv⟩
  have hpl : ∀ {u}, z ∈ st.place u →
      z ∈ web D st.place st.link {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} :=
    fun hu => .inl (mem_biUnion (show _ ∈ {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} from
      ⟨z, hu, hzv⟩) hu)
  rcases hz with hz | hz
  · obtain ⟨u, -, hu⟩ := mem_iUnion₂.1 hz
    exact hpl hu
  simp only [mem_iUnion] at hz
  obtain ⟨u, -, u', -, h, hl⟩ := hz
  by_cases h₁ : z ∈ st.place u
  · exact hpl h₁
  by_cases h₂ : z ∈ st.place u'
  · exact hpl h₂
  have hzL : z ∈ st.link u u' \ (st.place u ∪ st.place u') := ⟨hl, fun hn => hn.elim h₁ h₂⟩
  suffices hsub : st.link u u' ⊆ c.C.region hp w₀ v by
    refine .inr (mem_iUnion₂.2 ⟨u, ?_, mem_iUnion₂.2 ⟨u', ?_, mem_iUnion.2 ⟨h, hl⟩⟩⟩)
    · obtain ⟨y, hy, hyu⟩ := st.link_meets u u' h
      exact ⟨y, hyu, hsub hy⟩
    · obtain ⟨y, hy, hyu⟩ := st.link_meets u' u h.symm
      exact ⟨y, hyu, hsub (st.link_comm u' u ▸ hy)⟩
  by_cases hzS : p z ∈ c.C.surface
  · have hL := (st.link_side c hp hb h).resolve_right fun hd =>
      hd.notMem_of_mem_left hzL hzS
    obtain ⟨h', -⟩ | ⟨e, he, hev⟩ := (c.C.mem_region_iff hp w₀).1 hzv
    · exact absurd hzS h'
    · exact (st.link_subset_closure_diff h).trans (closure_minimal
        ((c.C.subset_pieceSet_of_isPreconnected hp w₀ (st.isPreconnected_link_diff u u' h) hL
          ⟨z, hzL, he⟩).trans (c.C.pieceSet_subset_region hp w₀ hev))
        (c.C.isClosed_region hp w₀ v))
  · exact (c.link_subset_region hp w₀ st hb h hzL hzS hzv).1

variable [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  {v : Canon.Piece (p w₀) c.C.surfaceᶜ} (hX : IsTopologicalManifold 3 X)

omit [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- The lifted boundary of a child, from the parent's cover. -/
theorem preimage_boundary :
    (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' boundary 3 X' =
      {y | p y.1.1.2 ∈ boundary 3 X ∪ c.C.surface} := by
  ext y
  rw [mem_preimage, c.splitting.mem_boundary_iff, y.1.2]
  rfl

include hX in
/-- A connected set of a closed region lifts to a connected set. -/
theorem isPreconnected_preimage_region {P : Set W} (hP : IsPreconnected P)
    (hPv : P ⊆ c.C.region hp w₀ v) :
    IsPreconnected
      {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ P} := by
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  show IsPreconnected (e ⁻¹' (Subtype.val ⁻¹' P))
  rwa [e.isPreconnected_preimage, ← IsInducing.subtypeVal.isPreconnected_image,
    Subtype.image_preimage_coe, inter_eq_right.2 hPv]

include hX in
/-- A compact set of the parent lifts to a compact set. -/
theorem isCompact_preimage_region {P : Set W} (hP : IsCompact P) :
    IsCompact {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ P} := by
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  show IsCompact (e ⁻¹' (Subtype.val ⁻¹' P))
  exact e.isCompact_preimage.2
    ((c.C.isClosed_region hp w₀ v).isClosedEmbedding_subtypeVal.isCompact_preimage hP)

include hX in
/-- Closures are read off in the parent. -/
theorem closure_preimage_region {P : Set W} (hPv : P ⊆ c.C.region hp w₀ v) :
    closure {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ P} =
      {y | y.1.1.2 ∈ closure P} := by
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  rw [(c.isInducing_piece hp w₀ hX v).closure_eq_preimage_closure_image]
  show (fun y : c.LiftedPiece hp w₀ v => y.1.1.2) ⁻¹'
    closure ((fun y : c.LiftedPiece hp w₀ v => y.1.1.2) ''
      ((fun y : c.LiftedPiece hp w₀ v => y.1.1.2) ⁻¹' P)) = _
  rw [image_preimage_eq_of_subset (fun z hz => ⟨e.symm ⟨z, hPv hz⟩,
    congrArg Subtype.val (e.apply_symm_apply ⟨z, hPv hz⟩)⟩)]
  rfl

variable [T2Space W] [LocallyCompactSpace W] [LocallyConnectedSpace m.sides]

include hX in
/-- **The component of a child at a point off the surface.**  It is what lies over the part `R` of
the parent region off the surface together with a set `J` over the surface that hangs on `R`,
holds all the points where `R` reaches the surface off the web of the child, and is open and
closed off that web. -/
theorem child_component {Wb : Set (c.LiftedPiece hp w₀ v)}
    (hweb : {u : c.LiftedPiece hp w₀ v |
      u.1.1.2 ∈ web D st.place st.link univ} ⊆ Wb)
    (hweb' : ∀ u ∈ Wb, p u.1.1.2 ∉ c.C.surface → u.1.1.2 ∈ web D st.place st.link univ)
    {y : c.LiftedPiece hp w₀ v}
    (hy : y ∈ (fun z : c.LiftedPiece hp w₀ v => z.1.1.1) ⁻¹' boundary 3 X' \ Wb)
    (hyS : p y.1.1.2 ∉ c.C.surface)
    {R : Set W} (hR : R = connectedComponentIn
      (p ⁻¹' boundary 3 X \ (web D st.place st.link univ ∪ p ⁻¹' c.C.surface)) y.1.1.2)
    {J : Set (c.LiftedPiece hp w₀ v)}
    (hJ : J ⊆ {u | p u.1.1.2 ∈ c.C.surface} \ Wb)
    (hgate : ∀ u, u.1.1.2 ∈ closure R → p u.1.1.2 ∈ c.C.surface → u ∉ Wb → u ∈ J)
    (hJo : ∀ u ∈ J, ∀ᶠ z in 𝓝 u,
      z ∈ (fun z : c.LiftedPiece hp w₀ v => z.1.1.1) ⁻¹' boundary 3 X' →
        z ∉ Wb → z.1.1.2 ∈ R ∨ z ∈ J)
    (hJc : ∀ u ∈ closure J, u ∉ Wb → u.1.1.2 ∈ R ∨ u ∈ J)
    (hJR : ∀ u ∈ J, ∃ L ⊆ J, IsPreconnected L ∧ u ∈ L ∧ ∃ z ∈ L, z.1.1.2 ∈ closure R) :
    connectedComponentIn ((fun z : c.LiftedPiece hp w₀ v => z.1.1.1) ⁻¹' boundary 3 X' \ Wb) y =
      {u | u.1.1.2 ∈ R} ∪ J := by
  have := hX.isTopologicalManifold_boundary.locallyPathConnectedSpace
  have := (hp.isCoveringMap.restrictPreimage (boundary 3 X)).isLocalHomeomorph.locallyConnectedSpace
  have hbd : IsClosed (p ⁻¹' boundary 3 X) :=
    (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).preimage
      hp.isCoveringMap.continuous
  set Z := web D st.place st.link univ ∪ p ⁻¹' c.C.surface
  have hZ : IsClosed Z := (st.isClosed_web hp c.isClosed_sides).union
    (c.C.isCompact.isClosed.preimage hp.isCoveringMap.continuous)
  have hB : (fun z : c.LiftedPiece hp w₀ v => z.1.1.1) ⁻¹' boundary 3 X' =
      {u | p u.1.1.2 ∈ boundary 3 X ∪ c.C.surface} :=
    c.preimage_boundary hp w₀
  have hyR : y.1.1.2 ∈ R := by
    have hyB := hy.1
    rw [hB] at hyB
    rw [hR]
    exact mem_connectedComponentIn ⟨hyB.resolve_right hyS, fun hn =>
      hn.elim (fun h => hy.2 (hweb h)) hyS⟩
  have hRsub : R ⊆ p ⁻¹' boundary 3 X \ Z := hR ▸ connectedComponentIn_subset _ _
  have hRv : R ⊆ c.C.region hp w₀ v := by
    obtain ⟨r, hr⟩ := c.C.exists_subset_pieceSet_compl hp w₀
      (hR ▸ isPreconnected_connectedComponentIn)
      (disjoint_left.2 fun z hz hzS => (hRsub hz).2 (.inr hzS)) hyR
    rcases (c.C.mem_region_iff hp w₀).1 (c.mem_region hp w₀ hX y) with ⟨h, hv⟩ | ⟨e, he, -⟩
    · obtain rfl : r = v := (hr hyR).2.symm.trans hv
      exact fun z hz => .inl (hr hz)
    · exact absurd he.1 hyS
  set R' := {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ R}
  have hR'A : R' ⊆ (fun z : c.LiftedPiece hp w₀ v => z.1.1.1) ⁻¹' boundary 3 X' \ Wb :=
      fun u hu => by
    refine ⟨hB ▸ .inl (hRsub hu).1, fun hW => (hRsub hu).2 (.inl (hweb' u hW fun hS => ?_))⟩
    exact (hRsub hu).2 (.inr hS)
  have hJA : J ⊆ (fun z : c.LiftedPiece hp w₀ v => z.1.1.1) ⁻¹' boundary 3 X' \ Wb :=
    fun u hu => ⟨hB ▸ .inr (hJ hu).1, (hJ hu).2⟩
  have hcl : closure R' = {u | u.1.1.2 ∈ closure R} := c.closure_preimage_region hp w₀ hX hRv
  have hR'pre : IsPreconnected R' :=
    c.isPreconnected_preimage_region hp w₀ hX (hR ▸ isPreconnected_connectedComponentIn) hRv
  have hpre : IsPreconnected (R' ∪ J) := by
    refine isPreconnected_of_forall y fun u hu => ?_
    rcases hu with hu | hu
    · exact ⟨R', subset_union_left, hyR, hu, hR'pre⟩
    · obtain ⟨L, hLJ, hL, huL, z, hzL, hz⟩ := hJR u hu
      refine ⟨R' ∪ L, union_subset_union_right _ hLJ, .inl hyR, .inr huL, ?_⟩
      have hz' : z ∈ closure R' := hcl.symm ▸ hz
      have h := (hR'pre.subset_closure (subset_insert z R')
        (insert_subset hz' subset_closure)).union z (mem_insert z R') hzL hL
      rwa [insert_union, insert_eq_self.2 (show z ∈ R' ∪ L from .inr hzL)] at h
  refine Subset.antisymm ?_
    (hpre.subset_connectedComponentIn (.inl hyR) (union_subset hR'A hJA))
  set A := (fun z : c.LiftedPiece hp w₀ v => z.1.1.1) ⁻¹' boundary 3 X' \ Wb
  set C := connectedComponentIn A y
  have hCA : C ⊆ A := connectedComponentIn_subset _ _
  have hclosed : ∀ u ∈ C, u ∈ closure (R' ∪ J) → u ∈ R' ∪ J := by
    intro u hu hcl'
    rw [closure_union] at hcl'
    rcases hcl' with h | h
    · rw [hcl] at h
      by_cases huS : p u.1.1.2 ∈ c.C.surface
      · exact .inr (hgate u h huS (hCA hu).2)
      · refine .inl (by_contra fun hn => ?_)
        have := (closure_connectedComponentIn_diff_subset hbd Z y.1.1.2).2
          ⟨hR ▸ h, hR ▸ hn⟩
        exact this.elim (fun hw => (hCA hu).2 (hweb hw)) huS
    · exact hJc u h (hCA hu).2
  have hopen : ∀ u ∈ R' ∪ J, ∀ᶠ z in 𝓝 u, z ∈ C → z ∈ R' ∪ J := by
    rintro u (hu | hu)
    · obtain ⟨N, hN, hNR⟩ :=
        exists_nhds_inter_subset_connectedComponentIn_diff hZ (by rw [← hR]; exact hu :
          u.1.1.2 ∈ connectedComponentIn
          (p ⁻¹' boundary 3 X \ Z) y.1.1.2)
      have hc : Continuous fun z : c.LiftedPiece hp w₀ v => z.1.1.2 := by
        fun_prop
      have hS : (p ⁻¹' c.C.surface)ᶜ ∈ 𝓝 u.1.1.2 :=
        (c.C.isCompact.isClosed.preimage hp.isCoveringMap.continuous).isOpen_compl.mem_nhds
          fun h => (hRsub hu).2 (.inr h)
      filter_upwards [hc.continuousAt.preimage_mem_nhds (inter_mem hN hS)] with z hz hzC
      have hzB := (hCA hzC).1
      rw [hB] at hzB
      exact .inl (show z.1.1.2 ∈ R by rw [hR]; exact hNR ⟨hz.1, hzB.resolve_right hz.2⟩)
    · exact (hJo u hu).mono fun z hz hzC => hz (hCA hzC).1 (hCA hzC).2
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  refine fun u hu => by_contra fun hn => ?_
  obtain ⟨z, hz, hzU, hzV⟩ := hCpre (interior {z | z ∈ C → z ∈ R' ∪ J}) (closure (R' ∪ J))ᶜ
    isOpen_interior isClosed_closure.isOpen_compl
    (fun z hz => by
      by_cases h : z ∈ closure (R' ∪ J)
      · exact .inl (mem_interior_iff_mem_nhds.2 (hopen z (hclosed z hz h)))
      · exact .inr h)
    ⟨y, mem_connectedComponentIn hy, mem_interior_iff_mem_nhds.2 (hopen y (.inl hyR))⟩
    ⟨u, hu, fun h => hn (hclosed u hu h)⟩
  exact hzV (subset_closure (interior_subset hzU hz))

include hX in
/-- **A parent region off the surface lifts whole** to the child at its vertex. -/
theorem child_component_of_disjoint
    {Wb : Set (c.LiftedPiece hp w₀ v)}
    (hweb : {u : c.LiftedPiece hp w₀ v |
      u.1.1.2 ∈ web D st.place st.link univ} ⊆ Wb)
    (hweb' : ∀ u ∈ Wb, p u.1.1.2 ∉ c.C.surface → u.1.1.2 ∈ web D st.place st.link univ)
    {r : Set W} (hr : r ∈ regions p D st.place st.link) (hd : Disjoint r (p ⁻¹' c.C.surface))
    {y : c.LiftedPiece hp w₀ v} (hy : y.1.1.2 ∈ r) :
    connectedComponentIn ((fun z : c.LiftedPiece hp w₀ v => z.1.1.1) ⁻¹' boundary 3 X' \ Wb) y =
      {u | u.1.1.2 ∈ r} := by
  have hyS : p y.1.1.2 ∉ c.C.surface := hd.notMem_of_mem_left hy
  obtain ⟨w, hw, rfl⟩ := id hr
  obtain ⟨hyB, hyW⟩ := connectedComponentIn_subset _ _ hy
  have hyA : y ∈ (fun z : c.LiftedPiece hp w₀ v => z.1.1.1) ⁻¹' boundary 3 X' \ Wb :=
    ⟨(c.preimage_boundary hp w₀).symm ▸ .inl hyB, fun h => hyW (hweb' y h hyS)⟩
  rw [c.child_component hp w₀ st hX hweb hweb' hyA hyS
    (st.regions_eq_component_of_disjoint hr hd hy) (empty_subset _) ?_ (by simp)
    (by simp) (by simp), union_empty]
  intro u hu huS huW
  refine absurd (hweb ?_) huW
  exact (st.regions_frontier hp hX hr).2 ⟨hu, fun h => hd.notMem_of_mem_left h huS⟩

omit [T2Space W] [LocallyCompactSpace W] [LocallyConnectedSpace m.sides] in
include hX in
/-- **A cell stays a cell of the same faces**: a parent region of a cell off the surface lifts to
a region of the kept faces of its cell. -/
theorem child_isCellRegion_of_disjoint {F' : Type} {D' : SimpleGraph F'}
    {place' : F' → Set (c.LiftedPiece hp w₀ v)}
    {link' : F' → F' → Set (c.LiftedPiece hp w₀ v)}
    (f : D.induce {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} ↪g D')
    (hf : ∀ u, place' (f u) = {y | y.1.1.2 ∈ st.place u.1})
    (hl : ∀ u u', D.Adj u.1 u'.1 → link' (f u) (f u') = {y | y.1.1.2 ∈ st.link u.1 u'.1})
    {s : Set F} {r : Set W} (hs : IsCell D s) (hcell : IsCellRegion D st.place st.link s r)
    (hrv : r ⊆ c.C.region hp w₀ v) :
    (∀ u ∈ s, v ∈ c.C.vertexSet hp w₀ (st.place u)) ∧
      IsCell D' (f '' (Subtype.val ⁻¹' s)) ∧
      IsCellRegion D' place' link' (f '' (Subtype.val ⁻¹' s)) {y | y.1.1.2 ∈ r} := by
  have hclv : closure r ⊆ c.C.region hp w₀ v := closure_minimal hrv (c.C.isClosed_region hp w₀ v)
  have hsv : ∀ u ∈ s, v ∈ c.C.vertexSet hp w₀ (st.place u) := fun u hu => by
    obtain ⟨z, hz, hzu⟩ := hcell.meets_place u hu
    exact ⟨z, hzu, hclv hz⟩
  have hcl := c.closure_preimage_region hp w₀ hX hrv
  refine ⟨hsv, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hs with ⟨a, b, d, hab, hbd, hda, rfl⟩ | ⟨a, b, d, e, hsq, rfl⟩
    · refine .inl ⟨f ⟨a, hsv a (by simp)⟩, f ⟨b, hsv b (by simp)⟩, f ⟨d, hsv d (by simp)⟩,
        f.map_adj_iff.2 hab, f.map_adj_iff.2 hbd, f.map_adj_iff.2 hda, ?_⟩
      rw [← image_singleton, ← image_insert_eq, ← image_insert_eq]
      congr 1
      ext ⟨u, hu⟩
      simp
    · refine .inr ⟨f ⟨a, hsv a (by simp)⟩, f ⟨b, hsv b (by simp)⟩, f ⟨d, hsv d (by simp)⟩,
        f ⟨e, hsv e (by simp)⟩, ?_, ?_⟩
      · refine (isSquare_map_iff f).2 ?_
        exact (isSquare_map_iff (SimpleGraph.Embedding.induce _)).1 hsq
      rw [← image_singleton, ← image_insert_eq, ← image_insert_eq, ← image_insert_eq]
      congr 1
      ext ⟨u, hu⟩
      simp
  · rw [hcl]
    exact c.isCompact_preimage_region hp w₀ hX hcell.isCompact_closure
  · rw [hcl]
    rintro y ⟨hy, hyr⟩
    rcases hcell.frontier_subset ⟨hy, hyr⟩ with h | h
    · obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 h
      refine .inl (mem_iUnion₂.2 ⟨f ⟨u, hsv u hu⟩, mem_image_of_mem f hu, ?_⟩)
      rw [hf]
      exact hyu
    · simp only [mem_iUnion] at h
      obtain ⟨u, hu, u', hu', hadj, hyl⟩ := h
      refine .inr (mem_iUnion₂.2 ⟨f ⟨u, hsv u hu⟩, mem_image_of_mem f hu, mem_iUnion₂.2
        ⟨f ⟨u', hsv u' hu'⟩, mem_image_of_mem f hu', mem_iUnion.2 ⟨f.map_adj_iff.2 hadj, ?_⟩⟩⟩)
      rw [hl ⟨u, hsv u hu⟩ ⟨u', hsv u' hu'⟩ hadj]
      exact hyl
  · rintro _ ⟨⟨u, huv⟩, hu, rfl⟩
    rw [hcl, hf]
    obtain ⟨z, hz, hzu⟩ := hcell.meets_place u hu
    set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
      (IsSplitting.exists_nhds_loops_null hX) v
    have hz' : (e.symm ⟨z, hclv hz⟩).1.1.2 = z :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z, hclv hz⟩)
    exact ⟨e.symm ⟨z, hclv hz⟩, mem_of_eq_of_mem (s := closure r) hz' hz,
      mem_of_eq_of_mem (s := st.place u) hz' hzu⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ hadj
    have h : D.Adj u.1 u'.1 := f.map_adj_iff.1 hadj
    rw [hl u u' h, hcl]
    exact fun y hy => hcell.link_subset u.1 hu u'.1 hu' h hy

end Cut

end Manifold3.Pattern

end
