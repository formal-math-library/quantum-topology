/-
Faces in one component of the patterned part of a child are connected.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.ChildCover
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildLink
import Canon.Lemmas.Manifold3.Pattern.ChildConnected

/-!
# Connected patterns of a child

A point of the lifted patterned part and surface in the closed region of a vertex has child faces
attached to it: over the patterned part the kept faces whose places meet its component there, on a
lifted surface the new faces of that edge.  All of them are connected, as a component that reaches
a lifted surface follows the rim and so has a face crossing it.  Components of a locally connected
patterned part and lifted surfaces are open in the parts that contain them, so along a component
of the patterned part of a child the faces attached stay in one class.

## Main results

* `Manifold3.Pattern.Cut.exists_kept`: kept faces at a patterned point.
* `Manifold3.Pattern.Cut.child_reachable`: faces in one component of a child are connected.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Manifold3.Pattern.Cut

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {m : Marking X}
  {m' : Marking X'} [T2Space X] (c : Cut m m') {W : Type} [TopologicalSpace W] {p : W → X}
  (hp : Canon.IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W]
  {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F} (st : Stage m p G D)

include hp in
/-- **Kept faces at a patterned point**: a face at the vertex has its place in the component of
the point, and it crosses each lifted surface at the point. -/
theorem exists_kept (hb : IsClosed (boundary 3 X)) {w : W} (hw : p w ∈ m.patterned)
    {v : Canon.Piece (p w₀) c.C.surfaceᶜ} (hv : w ∈ c.C.region hp w₀ v) :
    ∃ u, v ∈ c.C.vertexSet hp w₀ (st.place u) ∧
      (st.place u ∩ connectedComponentIn (p ⁻¹' m.patterned) w).Nonempty ∧
      ∀ e : Canon.Piece (p w₀) c.C.surface, w ∈ hp.pieceSet w₀ e →
        c.C.minus e ∈ c.C.vertexSet hp w₀ (st.place u) ∧
        c.C.plus e ∈ c.C.vertexSet hp w₀ (st.place u) := by
  have hself : w ∈ connectedComponentIn (p ⁻¹' m.patterned) w := mem_connectedComponentIn hw
  have hplace : ∀ {u}, w ∈ st.place u → v ∈ c.C.vertexSet hp w₀ (st.place u) ∧
      (st.place u ∩ connectedComponentIn (p ⁻¹' m.patterned) w).Nonempty ∧
      ∀ e : Canon.Piece (p w₀) c.C.surface, w ∈ hp.pieceSet w₀ e →
        c.C.minus e ∈ c.C.vertexSet hp w₀ (st.place u) ∧
        c.C.plus e ∈ c.C.vertexSet hp w₀ (st.place u) := fun hu =>
    ⟨⟨w, hu, hv⟩, ⟨w, hu, hself⟩, fun e he =>
      ⟨⟨w, hu, c.C.pieceSet_subset_region hp w₀ (.inl rfl) he⟩,
        ⟨w, hu, c.C.pieceSet_subset_region hp w₀ (.inr rfl) he⟩⟩⟩
  by_cases hT : p w ∈ m.traces
  · rcases st.trace_cover w ⟨hT, hw⟩ with ⟨u, hu⟩ | ⟨u, u', h, -, hl⟩
    · exact ⟨u, hplace hu⟩
    by_cases hu : w ∈ st.place u
    · exact ⟨u, hplace hu⟩
    by_cases hu' : w ∈ st.place u'
    · exact ⟨u', hplace hu'⟩
    have hd : w ∈ st.link u u' \ (st.place u ∪ st.place u') := ⟨hl, fun hn => hn.elim hu hu'⟩
    obtain ⟨a, hal, hau⟩ := st.link_meets u u' h
    have hac : a ∈ connectedComponentIn (p ⁻¹' m.patterned) w :=
      (st.isPreconnected_link u u' h).subset_connectedComponentIn hl (st.link_subset u u' h) hal
    by_cases hS : p w ∈ c.C.surface
    · have hsub := (st.link_side c hp hb h).resolve_right fun hdis =>
        hdis.notMem_of_mem_left hd hS
      have hcross : ∀ e : Canon.Piece (p w₀) c.C.surface, w ∈ hp.pieceSet w₀ e →
          a ∈ hp.pieceSet w₀ e := by
        intro e he
        have hpart := c.C.subset_pieceSet_of_isPreconnected hp w₀
          (st.isPreconnected_link_diff u u' h) hsub ⟨w, hd, he⟩
        exact closure_minimal hpart (c.C.isClosed_pieceSet hp w₀ e)
          (st.link_subset_closure_diff h hal)
      have hae := hcross _ ⟨hS, rfl⟩
      have hvend : c.C.minus (hp.pieceAt w₀ c.C.surface w hS) = v ∨
          c.C.plus (hp.pieceAt w₀ c.C.surface w hS) = v := by
        rcases hv with ⟨h', -⟩ | ⟨h', he⟩
        · exact absurd hS h'
        · exact he
      exact ⟨u, ⟨a, hau, c.C.pieceSet_subset_region hp w₀ hvend hae⟩, ⟨a, hau, hac⟩,
        fun e he => ⟨⟨a, hau, c.C.pieceSet_subset_region hp w₀ (.inl rfl) (hcross e he)⟩,
          ⟨a, hau, c.C.pieceSet_subset_region hp w₀ (.inr rfl) (hcross e he)⟩⟩⟩
    · exact ⟨u, (c.link_subset_region hp w₀ st hb h hd hS hv).2.1, ⟨a, hau, hac⟩,
        fun e he => absurd he.1 hS⟩
  · obtain ⟨a, b, r, s, -, hall⟩ := st.spare w ⟨hw, hT⟩
    obtain ⟨z, hz⟩ := st.place_nonempty a
    have hzc := hall a (.inl rfl) hz
    exact ⟨a, ⟨z, hz, c.connectedComponentIn_subset_region hp w₀ hb ⟨hw, hT⟩ hv hzc⟩,
      ⟨z, hz, connectedComponentIn_mono w (preimage_mono sdiff_subset) hzc⟩,
      fun e he => absurd he.1 (c.notMem_surface hb ⟨hw, hT⟩)⟩

variable [MulAction G (Canon.Piece (p w₀) c.C.surfaceᶜ)]
  {σ : Skeleton G D (Canon.Piece (p w₀) c.C.surfaceᶜ)}
  (hσS : ∀ u x, u ∈ σ.S x ↔ x ∈ c.C.vertexSet hp w₀ (st.place u))
  (hσT : σ.T = c.C.graph (p w₀))
  {N : Type} [MulAction G N] (𝒩 : NewFaces σ N) (v : Canon.Piece (p w₀) c.C.surfaceᶜ)

/-- A child face at `v` is attached to a point: it is kept and its place meets the component of
the point in the lifted patterned part, or it is new on the lifted surface of the point. -/
private def Attached (w : W) : σ.Kept ⊕ N → Prop
  | .inl k => k.1.1 = v ∧ p w ∈ m.patterned ∧
      (st.place k.1.2 ∩ connectedComponentIn (p ⁻¹' m.patterned) w).Nonempty
  | .inr n => (𝒩.edge n).1 = v ∧ ∃ e, w ∈ hp.pieceSet w₀ e ∧
      (𝒩.edge n = (c.C.minus e, c.C.plus e) ∨ 𝒩.edge n = (c.C.plus e, c.C.minus e))

include hσS in
/-- A kept face and a new face attached to one point are connected. -/
private theorem reachable_attached_mixed (hb : IsClosed (boundary 3 X)) {w : W} {k : σ.Kept}
    {n : N} (hk : c.Attached hp w₀ st 𝒩 v w (.inl k)) (hn : c.Attached hp w₀ st 𝒩 v w (.inr n)) :
    𝒩.childAdj.Reachable (.inl k) (.inr n) := by
  obtain ⟨hkv, hw, a, hak, hac⟩ := hk
  obtain ⟨hnv, e, he, hends⟩ := hn
  have hend : c.C.minus e = v ∨ c.C.plus e = v := by
    rcases hends with h | h
    · exact .inl (by rw [← hnv, h])
    · exact .inr (by rw [← hnv, h])
  obtain ⟨u, hu, ⟨b, hbu, hbc⟩, hcross⟩ :=
    c.exists_kept hp w₀ st hb hw (c.C.pieceSet_subset_region hp w₀ hend he)
  have hD : D.Reachable k.1.2 u := st.reachable _ _ a hak b hbu (by
    rw [← connectedComponentIn_eq hac]
    exact hbc)
  let k' : σ.Kept := ⟨(v, u), (hσS u v).2 hu⟩
  refine (𝒩.reachable_kept (k' := k') hkv hD).trans (𝒩.reachable_crossing hnv.symm ?_)
  refine (hσS u _).2 ?_
  rcases hends with h | h
  · rw [h]
    exact (hcross e he).2
  · rw [h]
    exact (hcross e he).1

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

include hσS hloc in
/-- The faces attached to one point are connected. -/
private theorem reachable_attached (hb : IsClosed (boundary 3 X)) {w : W} {a b : σ.Kept ⊕ N}
    (ha : c.Attached hp w₀ st 𝒩 v w a) (hb' : c.Attached hp w₀ st 𝒩 v w b) :
    𝒩.childAdj.Reachable a b := by
  rcases a with k | n <;> rcases b with k' | n'
  · obtain ⟨hkv, hw, z, hz, hzc⟩ := ha
    obtain ⟨hk'v, -, z', hz', hzc'⟩ := hb'
    exact 𝒩.reachable_kept (hkv.trans hk'v.symm) (st.reachable _ _ z hz z' hz' (by
      rw [← connectedComponentIn_eq hzc]
      exact hzc'))
  · exact c.reachable_attached_mixed hp w₀ st hσS 𝒩 v hb ha hb'
  · exact (c.reachable_attached_mixed hp w₀ st hσS 𝒩 v hb hb' ha).symm
  · obtain ⟨hnv, e, ⟨hS, he⟩, h⟩ := ha
    obtain ⟨hn'v, e', ⟨_, he'⟩, h'⟩ := hb'
    obtain rfl := he.symm.trans he'
    refine 𝒩.reachable_new ?_
    rcases h with h | h <;> rcases h' with h' | h'
    · exact h.trans h'.symm
    · rw [h] at hnv
      rw [h'] at hn'v
      exact absurd (hnv.trans hn'v.symm) (c.C.minus_ne_plus_self hloc e)
    · rw [h] at hnv
      rw [h'] at hn'v
      exact absurd (hn'v.trans hnv.symm) (c.C.minus_ne_plus_self hloc e)
    · exact h.trans h'.symm

include hσT hloc in
omit [LocallyPathConnectedSpace W] in
/-- A point of a lifted surface in the region has a new face attached. -/
private theorem exists_attached_new {w : W} (hS : p w ∈ c.C.surface)
    (hv : w ∈ c.C.region hp w₀ v) : ∃ n, c.Attached hp w₀ st 𝒩 v w (.inr n) := by
  rcases hv with ⟨h', -⟩ | ⟨h', he⟩
  · exact absurd hS h'
  set e := hp.pieceAt w₀ c.C.surface w h'
  have hadj : σ.T.Adj (c.C.minus e) (c.C.plus e) := hσT ▸ c.C.adj_ends hloc e
  rcases he with he | he
  · obtain ⟨n, hn⟩ := 𝒩.exists_edge _ _ hadj
    exact ⟨n, by rw [hn, he], e, ⟨h', rfl⟩, .inl hn⟩
  · obtain ⟨n, hn⟩ := 𝒩.exists_edge _ _ hadj.symm
    exact ⟨n, by rw [hn, he], e, ⟨h', rfl⟩, .inr hn⟩

variable [LocallyConnectedSpace m.patterned]

include hσS hσT hloc in
/-- **Attached faces along a connected set are connected.** -/
private theorem reachable_of_attached (hb : IsClosed (boundary 3 X)) {U : Set W}
    (hU : IsPreconnected U)
    (hUP : U ⊆ p ⁻¹' (m.patterned ∪ c.C.surface) ∩ c.C.region hp w₀ v) {w w' : W} (hw : w ∈ U)
    (hw' : w' ∈ U) {a b : σ.Kept ⊕ N} (ha : c.Attached hp w₀ st 𝒩 v w a)
    (hb' : c.Attached hp w₀ st 𝒩 v w' b) : 𝒩.childAdj.Reachable a b := by
  have := isPreconnected_iff_preconnectedSpace.1 hU
  have := (hp.isCoveringMap.restrictPreimage m.patterned).isLocalHomeomorph.locallyConnectedSpace
  have hkept : ∀ z ∈ U, p z ∈ m.patterned →
      ∃ k, c.Attached hp w₀ st 𝒩 v z (.inl k) := fun z hz hzP => by
    obtain ⟨u, hu, hne, -⟩ := c.exists_kept hp w₀ st hb hzP (hUP hz).2
    exact ⟨⟨(v, u), (hσS u v).2 hu⟩, rfl, hzP, hne⟩
  have hex : ∀ z : U, ∃ a, c.Attached hp w₀ st 𝒩 v z a := fun z =>
    (hUP z.2).1.elim (fun h => (hkept z z.2 h).imp' Sum.inl fun _ => id)
      fun h => (c.exists_attached_new hp w₀ st hσT 𝒩 v hloc h (hUP z.2).2).imp' Sum.inr fun _ => id
  choose f hf using hex
  have hlc : IsLocallyConstant fun z : U => 𝒩.childAdj.connectedComponentMk (f z) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    have hpat : ∀ᶠ y in 𝓝[U] (z : W), p y ∈ m.patterned → p z ∈ m.patterned ∧
        y ∈ connectedComponentIn (p ⁻¹' m.patterned) z := by
      by_cases hz : p z ∈ m.patterned
      · have h : connectedComponentIn (p ⁻¹' m.patterned) z ∈ 𝓝[p ⁻¹' m.patterned] (z : W) := by
          rw [connectedComponentIn_eq_image (show (z : W) ∈ p ⁻¹' m.patterned from hz),
            ← map_nhds_subtype_val (s := p ⁻¹' m.patterned) ⟨(z : W), hz⟩]
          exact image_mem_map (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
        obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
        exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset hO
          fun y hy hyP => ⟨hz, hOs ⟨hy, hyP⟩⟩)
      · exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
          ((isClosed_closure.isOpen_compl.preimage hp.isCoveringMap.continuous).mem_nhds hz)
          fun y hy hyP => absurd hyP hy)
    have hsur : ∀ᶠ y in 𝓝[U] (z : W), p y ∈ c.C.surface →
        ∃ e : Canon.Piece (p w₀) c.C.surface,
          (z : W) ∈ hp.pieceSet w₀ e ∧ y ∈ hp.pieceSet w₀ e := by
      by_cases hz : p z ∈ c.C.surface
      · exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
          ((c.C.isOpen_slab hp w₀ _).mem_nhds
            ⟨c.C.surface_subset_range hz, c.C.edgeOver_of_mem hp w₀ hz⟩)
          fun y ⟨_, hye⟩ hyS =>
            ⟨_, ⟨hz, rfl⟩, hyS, (c.C.edgeOver_of_mem hp w₀ hyS).symm.trans hye⟩)
      · exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
          ((c.C.isCompact.isClosed.isOpen_compl.preimage hp.isCoveringMap.continuous).mem_nhds hz)
          fun y hy hyS => absurd hyS hy)
    rw [← map_nhds_subtype_val] at hpat hsur
    filter_upwards [eventually_map.1 hpat, eventually_map.1 hsur] with y hyP hyS
    refine SimpleGraph.ConnectedComponent.sound ?_
    rcases (hUP y.2).1 with h | h
    · obtain ⟨hzP, hyz⟩ := hyP h
      obtain ⟨k, hkv, -, hne⟩ := hkept z z.2 hzP
      exact (c.reachable_attached hp w₀ st hσS 𝒩 v hloc hb (hf y) (b := .inl k)
        ⟨hkv, h, by rwa [← connectedComponentIn_eq hyz]⟩).trans
          (c.reachable_attached hp w₀ st hσS 𝒩 v hloc hb ⟨hkv, hzP, hne⟩ (hf z))
    · obtain ⟨e, hze, hye⟩ := hyS h
      obtain ⟨n, hnv, e', he', hn⟩ :=
        c.exists_attached_new hp w₀ st hσT 𝒩 v hloc hze.1 (hUP z.2).2
      obtain rfl := he'.2.symm.trans hze.2
      exact (c.reachable_attached hp w₀ st hσS 𝒩 v hloc hb (hf y) (b := .inr n)
        ⟨hnv, _, hye, hn⟩).trans
          (c.reachable_attached hp w₀ st hσS 𝒩 v hloc hb ⟨hnv, _, he', hn⟩ (hf z))
  have h := SimpleGraph.ConnectedComponent.exact
    (hlc.apply_eq_of_preconnectedSpace ⟨w, hw⟩ ⟨w', hw'⟩)
  exact ((c.reachable_attached hp w₀ st hσS 𝒩 v hloc hb ha (hf ⟨w, hw⟩)).trans h).trans
    (c.reachable_attached hp w₀ st hσS 𝒩 v hloc hb (hf ⟨w', hw'⟩) hb')

variable [CompactSpace X] [CompactSpace X'] {v} {K : Set X'}
  {π : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) → ↥K} (hπq : ∀ y, (π y : X') = y.1.1.1)

include hπq hσS hσT in
omit [CompactSpace X] [LocallyConnectedSpace m.patterned] in
/-- **Faces in one component of the patterned part of a child are connected**, when the place of
a kept face is in that of its parent and the place of a new face on the lifted surface of its
edge. -/
theorem child_reachable (hX : IsTopologicalManifold 3 X) (hK : IsOpen K)
    (P : σ.Kept ⊕ N → Set ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}))
    (hkept : ∀ k : σ.Kept, k.1.1 = v → ∀ z ∈ P (.inl k), z.1.1.2 ∈ st.place k.1.2)
    (hnew : ∀ n, (𝒩.edge n).1 = v → ∀ z ∈ P (.inr n), ∃ e, z.1.1.2 ∈ hp.pieceSet w₀ e ∧
      (𝒩.edge n = (c.C.minus e, c.C.plus e) ∨ 𝒩.edge n = (c.C.plus e, c.C.minus e)))
    {a b : σ.Kept ⊕ N}
    (ha : Sum.elim (fun k : σ.Kept => k.1.1) (fun n => (𝒩.edge n).1) a = v)
    (hb : Sum.elim (fun k : σ.Kept => k.1.1) (fun n => (𝒩.edge n).1) b = v)
    {y y' : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})} (hy : y ∈ P a) (hy' : y' ∈ P b)
    (h : y' ∈ connectedComponentIn (π ⁻¹' (m'.restrict K).patterned) y) :
    𝒩.childAdj.Reachable a b := by
  have := c.locallyConnectedSpace_patterned
  have att : ∀ {a : σ.Kept ⊕ N},
      Sum.elim (fun k : σ.Kept => k.1.1) (fun n => (𝒩.edge n).1) a = v →
      ∀ z ∈ P a, c.Attached hp w₀ st 𝒩 v z.1.1.2 a := by
    rintro (k | n) ha z hz
    · exact ⟨ha, st.place_subset _ (hkept k ha z hz), _, hkept k ha z hz,
        mem_connectedComponentIn (st.place_subset _ (hkept k ha z hz))⟩
    · exact ⟨ha, hnew n ha z hz⟩
  have hyT : y ∈ π ⁻¹' (m'.restrict K).patterned :=
    connectedComponentIn_nonempty_iff.1 ⟨y', h⟩
  refine c.reachable_of_attached hp w₀ st hσS hσT 𝒩 v (IsSplitting.exists_nhds_loops_null hX)
    (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x)
    (isPreconnected_connectedComponentIn.image (fun u => u.1.1.2) (by fun_prop)) ?_
    ⟨y, mem_connectedComponentIn hyT, rfl⟩ ⟨y', h, rfl⟩ (att ha y hy) (att hb y' hy')
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨?_, c.mem_region hp w₀ hX u⟩
  have hu' := connectedComponentIn_subset _ _ hu
  rw [c.preimage_restrict_patterned hX hp w₀ hπq hK] at hu'
  exact hu'

end Manifold3.Pattern.Cut

end
