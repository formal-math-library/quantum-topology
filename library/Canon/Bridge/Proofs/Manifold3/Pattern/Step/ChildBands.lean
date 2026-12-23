/-
Cells of a child over crossing arcs.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CuspPieces

/-!
# Cells over crossing arcs

Over a crossing arc a child has a band: a part of its lifted boundary over the surface and off its
web, bounded by the two sides of the arc and one new face.  What a parent region leaves in a
lifted piece, with a band at each of its arcs there, is a component of the child.  With one band
and a face off the traces it is the region of a square, with two bands that of the square of the
two sides and the two new faces.

## Main definitions and results

* `Manifold3.Pattern.Cut.CrossingBand`: a band.
* `Manifold3.Pattern.Cut.child_component_bands`: the component with its bands.
* `Manifold3.Pattern.Cut.child_isCellRegion_end`: one band and a face off the traces.
* `Manifold3.Pattern.Cut.child_isCellRegion_middle`: two bands.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Manifold3.Pattern.Cut

variable {X W X' : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace X']
  {p : W → X} {m : Marking X} {m' : Marking X'} {G F F' : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} [T2Space X] [LocallyPathConnectedSpace W] [CompactSpace X']
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] (c : Cut m m') (st : Stage m p G D)
  (hp : Canon.IsUniversalCover p) (w₀ : W) {v : Canon.Piece (p w₀) c.C.surfaceᶜ}
  {D' : SimpleGraph F'} {place : F' → Set (c.LiftedPiece hp w₀ v)}
  {link : F' → F' → Set (c.LiftedPiece hp w₀ v)}
  (f : D.induce {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} ↪g D')

/-- The web grows with the faces. -/
theorem _root_.Manifold3.Pattern.web_mono {F W : Type} {D : SimpleGraph F} {place : F → Set W}
    {link : F → F → Set W} {s t : Set F} (h : s ⊆ t) :
    web D place link s ⊆ web D place link t := by
  intro w hw
  simp only [web, mem_union, mem_iUnion, exists_prop] at hw ⊢
  exact hw.imp (fun ⟨u, hu, hw⟩ => ⟨u, h hu, hw⟩)
    fun ⟨u, hu, u', hu', hw⟩ => ⟨u, h hu, u', h hu', hw⟩

/-- A band of a child at the crossing arc of a point between the sides of two kept faces. -/
structure CrossingBand (z : W) (a b : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)})
    (D' : SimpleGraph F') (place : F' → Set (c.LiftedPiece hp w₀ v))
    (link : F' → F' → Set (c.LiftedPiece hp w₀ v))
    (f : D.induce {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} ↪g D') where
  /-- The new face. -/
  face : F'
  /-- The part over the surface. -/
  set : Set (c.LiftedPiece hp w₀ v)
  /-- It is over the surface, off the web. -/
  set_subset : set ⊆ {y | p y.1.1.2 ∈ c.C.surface} \ web D' place link univ
  /-- It is connected. -/
  isPreconnected : IsPreconnected set
  /-- It holds the arc. -/
  arc_subset : {y | y.1.1.2 ∈
    connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z \ p ⁻¹' m.sides} ⊆ set
  /-- On the rim it holds nothing else. -/
  rim_subset : ∀ y ∈ set, p y.1.1.2 ∈ boundary 3 X →
    y.1.1.2 ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z
  /-- It is open over the surface off the web. -/
  isOpen : ∀ y ∈ set, ∀ᶠ x in 𝓝 y, p x.1.1.2 ∈ c.C.surface → x ∉ web D' place link univ → x ∈ set
  /-- It is bounded. -/
  isCompact_closure : IsCompact (closure set)
  /-- Its frontier is at the two kept faces and the new one. -/
  frontier_subset : closure set \ set ⊆ web D' place link {f a, f b, face}
  /-- It reaches the three faces. -/
  meets_place : ∀ u ∈ ({f a, f b, face} : Set F'), (closure set ∩ place u).Nonempty
  /-- The new face is adjacent to the first. -/
  adj_left : D'.Adj (f a) face
  /-- The new face is adjacent to the second. -/
  adj_right : D'.Adj (f b) face
  /-- It runs along their links. -/
  link_subset : ∀ u ∈ ({f a, f b, face} : Set F'), ∀ u' ∈ ({f a, f b, face} : Set F'),
    D'.Adj u u' → link u u' ⊆ closure set
  /-- The new face is not kept. -/
  face_ne : ∀ u, f u ≠ face
  /-- The two are its only kept neighbours. -/
  eq_of_adj : ∀ u, D'.Adj (f u) face → u = a ∨ u = b

variable [T2Space W] [LocallyCompactSpace W] [LocallyConnectedSpace m.sides]
  (hX : IsTopologicalManifold 3 X)
  (hweb : {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ web D st.place st.link univ} ⊆
    web D' place link univ)
  (hweb' : ∀ u ∈ web D' place link univ, p u.1.1.2 ∉ c.C.surface →
    u.1.1.2 ∈ web D st.place st.link univ)
  {R : Set W} {y : c.LiftedPiece hp w₀ v} (hyS : p y.1.1.2 ∉ c.C.surface)
  (hyR : y.1.1.2 ∈ R)
  (hR : connectedComponentIn
    (p ⁻¹' boundary 3 X \ (web D st.place st.link univ ∪ p ⁻¹' c.C.surface)) y.1.1.2 = R)
  {P : Set W} (hP : ∀ t ∈ P, connectedComponentIn (p ⁻¹' m.cusp) t = P)
  (hQ : (P ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned ⊆ R)
  {ι : Type} [Finite ι] {z : ι → W} {a b : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}}
  (B : ∀ i, CrossingBand c st hp w₀ (z i) a b D' place link f)
  (hz : ∀ i, z i ∈ P ∧ z i ∈ c.C.region hp w₀ v ∧ p (z i) ∈ c.C.surface ∧ p (z i) ∉ m.patterned)
  (hcover : ∀ t ∈ closure R, p t ∈ c.C.surface → t ∉ web D st.place st.link univ →
    ∃ i, t ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) (z i))

include hX hweb hweb' hyS hyR hR hP hQ hz hcover in
/-- **The component with its bands.** -/
theorem child_component_bands :
    connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
        web D' place link univ) y = {u | u.1.1.2 ∈ R} ∪ ⋃ i, (B i).set ∧
      closure ({u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ R} ∪ ⋃ i, (B i).set) =
        {u | u.1.1.2 ∈ closure R} ∪ ⋃ i, closure (B i).set ∧
      closure ({u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ R} ∪ ⋃ i, (B i).set) \
          ({u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ R} ∪ ⋃ i, (B i).set) ⊆
        {u | u.1.1.2 ∈ closure R ∩ web D st.place st.link univ} ∪
          ⋃ i, web D' place link {f a, f b, (B i).face} := by
  have hbd : IsClosed (p ⁻¹' boundary 3 X) :=
    (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).preimage
      hp.isCoveringMap.continuous
  set Wb := web D' place link univ
  set J := ⋃ i, (B i).set
  have hRsub : R ⊆ p ⁻¹' boundary 3 X \ (web D st.place st.link univ ∪ p ⁻¹' c.C.surface) :=
    hR ▸ connectedComponentIn_subset _ _
  have hRv : R ⊆ c.C.region hp w₀ v := by
    obtain ⟨k, hk⟩ := c.C.exists_subset_pieceSet_compl hp w₀
      (hR ▸ isPreconnected_connectedComponentIn)
      (disjoint_left.2 fun t ht htS => (hRsub ht).2 (.inr htS)) hyR
    rcases (c.C.mem_region_iff hp w₀).1 (c.mem_region hp w₀ hX y) with ⟨h, hv⟩ | ⟨e, he, -⟩
    · obtain rfl : k = v := (hk hyR).2.symm.trans hv
      exact fun t ht => .inl (hk ht)
    · exact absurd he.1 hyS
  have hcl : closure {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ R} = {u | u.1.1.2 ∈ closure R} :=
    c.closure_preimage_region hp w₀ hX hRv
  have hc : Continuous fun u : c.LiftedPiece hp w₀ v => u.1.1.2 := by fun_prop
  have hzs : ∀ i, z i ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) (z i) \
      p ⁻¹' m.sides := fun i => by
    refine ⟨mem_connectedComponentIn ⟨(hz i).2.2.1, ?_⟩, fun h => ?_⟩
    · exact connectedComponentIn_subset (p ⁻¹' m.cusp) (z i) ((hP _ (hz i).1).ge (hz i).1)
    · obtain ⟨u, hu⟩ := st.exists_side (z i) h
      exact (hz i).2.2.2 (st.place_subset u (hu ▸ mem_connectedComponentIn h))
  have hyA : y ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ Wb := by
    refine ⟨?_, fun h => (hRsub hyR).2 (.inl (hweb' y h hyS))⟩
    rw [c.preimage_boundary hp w₀]
    exact .inl (hRsub hyR).1
  have hJ : J ⊆ {u | p u.1.1.2 ∈ c.C.surface} \ Wb := iUnion_subset fun i => (B i).set_subset
  have hJc : ∀ u ∈ closure J, u ∉ Wb → u ∈ J := fun u hu huW => by
    rw [closure_iUnion_of_finite] at hu
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact mem_iUnion.2 ⟨i, by_contra fun h => huW (web_mono (subset_univ _) ((B i).frontier_subset ⟨hi, h⟩))⟩
  have hgate : ∀ u : c.LiftedPiece hp w₀ v, u.1.1.2 ∈ closure R → p u.1.1.2 ∈ c.C.surface →
      u ∉ Wb → u ∈ J := fun u hu huS huW => by
    have huw : u.1.1.2 ∉ web D st.place st.link univ := fun h => huW (hweb h)
    obtain ⟨i, hi⟩ := hcover _ hu huS huw
    refine mem_iUnion.2 ⟨i, (B i).arc_subset ⟨hi, fun h => ?_⟩⟩
    obtain ⟨k, hk⟩ := st.exists_side u.1.1.2 h
    exact huw (.inl (mem_biUnion (mem_univ k) (hk ▸ mem_connectedComponentIn h)))
  have hJo : ∀ u ∈ J, ∀ᶠ x in 𝓝 u,
      x ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' → x ∉ Wb →
        x.1.1.2 ∈ R ∨ x ∈ J := by
    intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    have key : ∀ᶠ x in 𝓝 u, p x.1.1.2 ∈ boundary 3 X → p x.1.1.2 ∉ c.C.surface →
        x.1.1.2 ∈ R := by
      by_cases hub : p u.1.1.2 ∈ boundary 3 X
      · have huZ := (B i).rim_subset u hi hub
        have hun : p u.1.1.2 ∉ m.patterned := fun h => (B i).set_subset hi |>.2 <| hweb <| by
          exact st.mem_web_of_traces ⟨c.rim_subset ⟨((B i).set_subset hi).1, hub⟩, h⟩
        have huP : connectedComponentIn (p ⁻¹' m.cusp) u.1.1.2 = P := by
          rw [← hP _ (hz i).1]
          exact (connectedComponentIn_eq (connectedComponentIn_mono _
            (preimage_mono inter_subset_right) huZ)).symm
        filter_upwards [hc.continuousAt.eventually (m.eventually_mem_cusp hp hX hub hun)]
          with x hx hxb hxS
        refine hQ ⟨⟨huP ▸ (hx hxb).1, ?_⟩, (hx hxb).2⟩
        exact ((c.C.mem_region_iff hp w₀).1 (c.mem_region hp w₀ hX x)).resolve_right
          (fun ⟨e, he, _⟩ => hxS he.1) |>.elim fun h h' => ⟨h, h'⟩
      · filter_upwards [hc.continuousAt.preimage_mem_nhds (hbd.isOpen_compl.mem_nhds hub)]
          with x hx hxb
        exact absurd hxb hx
    filter_upwards [key, (B i).isOpen u hi] with x hx hx' hxb hxW
    rw [c.preimage_boundary hp w₀] at hxb
    by_cases hxS : p x.1.1.2 ∈ c.C.surface
    · exact .inr (mem_iUnion.2 ⟨i, hx' hxS hxW⟩)
    · exact .inl (hx (hxb.resolve_right hxS) hxS)
  have hJR : ∀ u ∈ J, ∃ L ⊆ J, IsPreconnected L ∧ u ∈ L ∧ ∃ x ∈ L, x.1.1.2 ∈ closure R := by
    intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    refine ⟨(B i).set, subset_iUnion (fun i => (B i).set) i, (B i).isPreconnected, hi, ?_⟩
    set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
      (IsSplitting.exists_nhds_loops_null hX) v
    have hx : (e.symm ⟨z i, (hz i).2.1⟩).1.1.2 = z i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z i, (hz i).2.1⟩)
    refine ⟨e.symm ⟨z i, (hz i).2.1⟩, (B i).arc_subset (by rw [mem_ofPred_eq, hx]; exact hzs i), ?_⟩
    rw [hx]
    refine closure_mono hQ ?_
    rw [← hP _ (hz i).1]
    exact c.mem_closure_cuspPiece hp w₀ hX
      (c.cusp_subset (connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) _ (hzs i).1).2)
      (hz i).2.2.2 (hz i).2.1
  have hclJ : closure J = ⋃ i, closure (B i).set := closure_iUnion_of_finite _
  refine ⟨c.child_component hp w₀ st hX hweb hweb' hyA hyS hR.symm hJ hgate hJo
    (fun u hu huW => .inr (hJc u hu huW)) hJR, by rw [closure_union, hcl, hclJ], ?_⟩
  rintro u ⟨hu, hn⟩
  rw [closure_union, hcl, hclJ] at hu
  rcases hu with hu | hu
  · refine .inl ⟨hu, by_contra fun huw => ?_⟩
    have h := (closure_connectedComponentIn_diff_subset hbd
      (web D st.place st.link univ ∪ p ⁻¹' c.C.surface) y.1.1.2).2
      ⟨hR.symm ▸ hu, fun h => hn (.inl (show u.1.1.2 ∈ R from hR ▸ h))⟩
    have huS := h.resolve_left huw
    obtain ⟨i, hi⟩ := hcover _ hu huS huw
    refine hn (.inr (mem_iUnion.2 ⟨i, (B i).arc_subset ⟨hi, fun hs => ?_⟩⟩))
    obtain ⟨k, hk⟩ := st.exists_side u.1.1.2 hs
    exact huw (.inl (mem_biUnion (mem_univ k) (hk ▸ mem_connectedComponentIn hs)))
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact .inr (mem_iUnion.2 ⟨i, (B i).frontier_subset
      ⟨hi, fun h => hn (.inr (mem_iUnion.2 ⟨i, h⟩))⟩⟩)

variable (hf : ∀ u, place (f u) = {y | y.1.1.2 ∈ st.place u.1})
  (hl : ∀ u u', D.Adj u.1 u'.1 → link (f u) (f u') = {y | y.1.1.2 ∈ st.link u.1 u'.1})
  (hcompact : IsCompact (closure R)) (hnadj : ¬ D.Adj a.1 b.1)

omit [T2Space W] [LocallyCompactSpace W] [LocallyConnectedSpace m.sides] [Finite ι]
  [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
include hf hl in
/-- What lies over the places and links of kept faces is in their web. -/
theorem preimage_web_subset {s : Set {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}} {t : Set F'}
    (hst : f '' s ⊆ t) :
    {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ web D st.place st.link (Subtype.val '' s)} ⊆
      web D' place link t := by
  intro u hu
  rcases hu with hu | hu
  · obtain ⟨_, ⟨k, hk, rfl⟩, huk⟩ := mem_iUnion₂.1 hu
    exact .inl (mem_iUnion₂.2 ⟨f k, hst (mem_image_of_mem f hk), by rw [hf]; exact huk⟩)
  · simp only [mem_iUnion] at hu
    obtain ⟨_, ⟨k, hk, rfl⟩, _, ⟨k', hk', rfl⟩, h, hul⟩ := hu
    refine .inr (mem_iUnion₂.2 ⟨f k, hst (mem_image_of_mem f hk), mem_iUnion₂.2
      ⟨f k', hst (mem_image_of_mem f hk'), mem_iUnion.2 ⟨f.map_adj_iff.2 h, ?_⟩⟩⟩)
    rw [hl k k' h]
    exact hul

include hX hweb hweb' hyS hyR hR hP hQ hz hcover hf hl hcompact hnadj in
/-- **One band and a face off the traces**: the region of a square. -/
theorem child_isCellRegion_end (i₀ : ι) (hone : ∀ i, i = i₀) (hab : a ≠ b)
    {x : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}} (hax : D.Adj a.1 x.1) (hxb : D.Adj x.1 b.1)
    (hfront : closure R ∩ web D st.place st.link univ ⊆ web D st.place st.link {a.1, x.1, b.1})
    (hmeet : (closure R ∩ st.place x.1).Nonempty)
    (hrun : st.link a.1 x.1 ∪ st.link x.1 b.1 ⊆ closure R) :
    IsSquare D' (f a) (f x) (f b) (B i₀).face ∧
      IsCellRegion D' place link {f a, f x, f b, (B i₀).face}
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) := by
  obtain ⟨hC, hcl, hfr⟩ := c.child_component_bands st hp w₀ f hX hweb hweb' hyS hyR hR hP hQ B
    hz hcover
  have hsub : ∀ i, closure (B i).set ⊆
      closure ({u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ R} ∪ ⋃ j, (B j).set) := fun i =>
    closure_mono (subset_union_of_subset_right (subset_iUnion (fun j => (B j).set) i) _)
  have hlink : ∀ {k k'}, D.Adj k k' → st.link k k' = st.link k' k :=
    fun _ => st.link_comm _ _
  refine ⟨⟨f.map_adj_iff.2 hax, f.map_adj_iff.2 hxb, (B i₀).adj_right, (B i₀).adj_left.symm,
    f.injective.ne hab, (B i₀).face_ne x, fun h => hnadj (f.map_adj_iff.1 h),
    fun h => ((B i₀).eq_of_adj x h).elim (fun e => hax.ne (e ▸ rfl)) fun e =>
      hxb.ne (e ▸ rfl)⟩, ?_⟩
  rw [hC]
  refine ⟨?_, fun u hu => ?_, ?_, ?_⟩
  · rw [hcl]
    exact (c.isCompact_preimage_region hp w₀ hX hcompact).union
      (isCompact_iUnion fun i => (B i).isCompact_closure)
  · rcases hfr hu with ⟨hu', hw⟩ | hu'
    · refine c.preimage_web_subset st hp w₀ f hf hl (s := {a, x, b}) ?_ ?_
      · rw [image_insert_eq, image_insert_eq, image_singleton]
        intro w hw'
        simp only [mem_insert_iff, mem_singleton_iff] at hw' ⊢
        tauto
      · show u.1.1.2 ∈ web D st.place st.link _
        rw [image_insert_eq, image_insert_eq, image_singleton]
        exact hfront ⟨hu', hw⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hu'
      rw [hone i] at hi
      have : ({f a, f b, (B i₀).face} : Set F') ⊆ {f a, f x, f b, (B i₀).face} := by
        intro w hw'
        simp only [mem_insert_iff, mem_singleton_iff] at hw' ⊢
        tauto
      exact web_mono this hi
  · intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ((B i₀).meets_place _ (by simp)).mono (inter_subset_inter_left _ (hsub i₀))
    · rw [hcl, hf]
      obtain ⟨t, ht, htx⟩ := hmeet
      have hRv : closure R ⊆ c.C.region hp w₀ v := by
        refine closure_minimal (fun t ht => ?_) (c.C.isClosed_region hp w₀ v)
        rw [← hR] at ht
        obtain ⟨k, hk⟩ := c.C.exists_subset_pieceSet_compl hp w₀
          isPreconnected_connectedComponentIn
          (disjoint_left.2 fun s hs h => (connectedComponentIn_subset _ _ hs).2 (.inr h))
          (hR.symm ▸ hyR : y.1.1.2 ∈ connectedComponentIn _ y.1.1.2)
        rcases (c.C.mem_region_iff hp w₀).1 (c.mem_region hp w₀ hX y) with ⟨h, hv⟩ | ⟨e, he, -⟩
        · obtain rfl : k = v := (hk (hR.symm ▸ hyR)).2.symm.trans hv
          exact .inl (hk ht)
        · exact absurd he.1 hyS
      set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
        (IsSplitting.exists_nhds_loops_null hX) v
      have hx : (e.symm ⟨t, hRv ht⟩).1.1.2 = t := congrArg Subtype.val (e.apply_symm_apply _)
      exact ⟨e.symm ⟨t, hRv ht⟩, .inl (mem_of_eq_of_mem (s := closure R) hx ht),
        mem_of_eq_of_mem (s := st.place x.1) hx htx⟩
    · exact ((B i₀).meets_place _ (by simp)).mono (inter_subset_inter_left _ (hsub i₀))
    · exact ((B i₀).meets_place _ (by simp)).mono (inter_subset_inter_left _ (hsub i₀))
  · have hband : ∀ w ∈ ({f a, f b, (B i₀).face} : Set F'), ∀ w' ∈ ({f a, f b, (B i₀).face} :
        Set F'), D'.Adj w w' → link w w' ⊆
          closure ({u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ R} ∪ ⋃ j, (B j).set) :=
      fun w hw w' hw' h => ((B i₀).link_subset w hw w' hw' h).trans (hsub i₀)
    have hkept : ∀ {k}, k = a ∨ k = b → D.Adj k.1 x.1 →
        link (f k) (f x) ⊆ closure ({u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ R} ∪
          ⋃ j, (B j).set) ∧
        link (f x) (f k) ⊆ closure ({u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ R} ∪
          ⋃ j, (B j).set) := by
      intro k hk h
      have hsubk : st.link k.1 x.1 ⊆ closure R := by
        rcases hk with rfl | rfl
        · exact fun t ht => hrun (.inl ht)
        · exact fun t ht => hrun (.inr (hlink h ▸ ht))
      rw [hcl, hl k x h, hl x k h.symm, ← hlink h]
      exact ⟨fun u hu => .inl (hsubk hu), fun u hu => .inl (hsubk hu)⟩
    intro w hw w' hw' h
    simp only [mem_insert_iff, mem_singleton_iff] at hw hw'
    by_cases hwx : w = f x
    · subst hwx
      rcases hw' with rfl | rfl | rfl | rfl
      · exact (hkept (.inl rfl) hax).2
      · exact absurd h (SimpleGraph.irrefl _)
      · exact (hkept (.inr rfl) hxb.symm).2
      · exact absurd ((B i₀).eq_of_adj x h) fun e =>
          e.elim (fun e => hax.ne (e ▸ rfl)) fun e => hxb.ne (e ▸ rfl)
    by_cases hwx' : w' = f x
    · subst hwx'
      rcases hw with rfl | rfl | rfl | rfl
      · exact (hkept (.inl rfl) hax).1
      · exact absurd rfl hwx
      · exact (hkept (.inr rfl) hxb.symm).1
      · exact absurd ((B i₀).eq_of_adj x h.symm) fun e =>
          e.elim (fun e => hax.ne (e ▸ rfl)) fun e => hxb.ne (e ▸ rfl)
    refine hband w ?_ w' ?_ h <;> simp only [mem_insert_iff, mem_singleton_iff] <;> tauto

include hX hweb hweb' hyS hyR hR hP hQ hz hcover hf hcompact hnadj in
/-- **Two bands**: the region of the square of two sides and two new faces. -/
theorem child_isCellRegion_middle (i₁ i₂ : ι) (htwo : ∀ i, i = i₁ ∨ i = i₂) (hab : a ≠ b)
    (hne : (B i₁).face ≠ (B i₂).face) (hnn : ¬ D'.Adj (B i₁).face (B i₂).face)
    (hfront : closure R ∩ web D st.place st.link univ ⊆ st.place a.1 ∪ st.place b.1) :
    IsSquare D' (f a) (B i₁).face (f b) (B i₂).face ∧
      IsCellRegion D' place link {f a, (B i₁).face, f b, (B i₂).face}
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) := by
  obtain ⟨hC, hcl, hfr⟩ := c.child_component_bands st hp w₀ f hX hweb hweb' hyS hyR hR hP hQ B
    hz hcover
  have hsub : ∀ i, closure (B i).set ⊆
      closure ({u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ R} ∪ ⋃ j, (B j).set) := fun i =>
    closure_mono (subset_union_of_subset_right (subset_iUnion (fun j => (B j).set) i) _)
  refine ⟨⟨(B i₁).adj_left, (B i₁).adj_right.symm, (B i₂).adj_right, (B i₂).adj_left.symm,
    f.injective.ne hab, hne, fun h => hnadj (f.map_adj_iff.1 h), hnn⟩, ?_⟩
  have hface : ∀ i, ({f a, f b, (B i).face} : Set F') ⊆
      {f a, (B i₁).face, f b, (B i₂).face} := fun i w hw => by
    simp only [mem_insert_iff, mem_singleton_iff] at hw ⊢
    rcases htwo i with rfl | rfl <;> tauto
  rw [hC]
  refine ⟨?_, fun u hu => ?_, fun w hw => ?_, ?_⟩
  · rw [hcl]
    exact (c.isCompact_preimage_region hp w₀ hX hcompact).union
      (isCompact_iUnion fun i => (B i).isCompact_closure)
  · rcases hfr hu with ⟨hu', hw⟩ | hu'
    · refine .inl ?_
      rcases hfront ⟨hu', hw⟩ with h | h
      · exact mem_iUnion₂.2 ⟨f a, by simp, by rw [hf]; exact h⟩
      · exact mem_iUnion₂.2 ⟨f b, by simp, by rw [hf]; exact h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hu'
      exact web_mono (hface i) hi
  · have : w ∈ ({f a, f b, (B i₁).face} : Set F') ∨ w ∈ ({f a, f b, (B i₂).face} : Set F') := by
      simp only [mem_insert_iff, mem_singleton_iff] at hw ⊢
      tauto
    rcases this with h | h
    · exact ((B i₁).meets_place w h).mono (inter_subset_inter_left _ (hsub i₁))
    · exact ((B i₂).meets_place w h).mono (inter_subset_inter_left _ (hsub i₂))
  · intro w hw w' hw' h
    have : (w ∈ ({f a, f b, (B i₁).face} : Set F') ∧ w' ∈ ({f a, f b, (B i₁).face} : Set F')) ∨
        (w ∈ ({f a, f b, (B i₂).face} : Set F') ∧ w' ∈ ({f a, f b, (B i₂).face} : Set F')) := by
      simp only [mem_insert_iff, mem_singleton_iff] at hw hw' ⊢
      rcases hw with rfl | rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd h (SimpleGraph.irrefl _)
          | exact absurd h hnn
          | exact absurd h.symm hnn
          | tauto
    rcases this with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ((B i₁).link_subset w h₁ w' h₂ h).trans (hsub i₁)
    · exact ((B i₂).link_subset w h₁ w' h₂ h).trans (hsub i₂)

end Manifold3.Pattern.Cut

end
