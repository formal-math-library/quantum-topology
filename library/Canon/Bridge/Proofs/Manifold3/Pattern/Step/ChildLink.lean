/-
The links of kept faces in a child stage.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.StageSkeleton
import Canon.Bridge.Proofs.Manifold3.Pattern.ChildPlace

/-!
# Links of kept faces

Of two adjacent faces one is a point without vertices when both reach the traces, so if both cross
one lifted surface their link runs along the rim in it: otherwise the branch of the traces at that
point would leave the surface.  Hence two adjacent parent faces at one vertex of the tree of a cut
have their whole link in the closed region of the vertex, and it pulls back to a link in the child.
There it follows the traces of the child exactly when it follows those of the parent off the
surface.  Throughout, the traces meet the sides only in vertices, as they do after every cut.

## Main results

* `Manifold3.Pattern.Cut.sides_inter_traces_subset`: after a cut traces meet sides in vertices.
* `Manifold3.Pattern.Stage.link_subset_pieceSet`: faces crossing one surface are joined along it.
* `Manifold3.Pattern.Stage.link_subset_region`: faces at one vertex are joined in its region.
* `Manifold3.Pattern.Cut.child_link_trace`, `Manifold3.Pattern.Cut.child_link_vertices`,
  `Manifold3.Pattern.Cut.child_link_trace_full`, `Manifold3.Pattern.Cut.child_adj_vertices`: the
  conditions on links of a child stage for kept faces.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold
open scoped Pointwise

namespace Manifold3.Pattern

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G : Type} [Group G]
  {F : Type} [MulAction G F] {D : SimpleGraph F} {m : Marking X}

namespace Stage

variable (st : Stage m p G D) {u v : F} (h : D.Adj u v)
include h

/-- A link has a point off the two places. -/
theorem link_diff_nonempty : (st.link u v \ (st.place u ∪ st.place v)).Nonempty := by
  obtain ⟨f, -, -, hr, h0, h1⟩ := st.link_arc u v h
  obtain ⟨t, ht0, ht1⟩ : (Ioo (0 : unitInterval) 1).Nonempty := nonempty_Ioo.2 zero_lt_one
  exact ⟨f t, hr ▸ mem_range_self t, fun hn => hn.elim
    (fun hn => ht0.ne' ((Set.ext_iff.1 h0 t).1 hn))
    fun hn => ht1.ne ((Set.ext_iff.1 h1 t).1 hn)⟩

/-- A link is the closure of what it has off the two places. -/
theorem link_subset_closure_diff :
    st.link u v ⊆ closure (st.link u v \ (st.place u ∪ st.place v)) := by
  obtain ⟨f, hf, -, hr, h0, h1⟩ := st.link_arc u v h
  rintro _ hy
  obtain ⟨t, rfl⟩ := hr.symm ▸ hy
  have ht : t ∈ closure (Ioo (0 : unitInterval) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨t.2.1, t.2.2⟩
  refine closure_mono ?_ (mem_closure_image hf.continuousAt ht)
  rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
  exact ⟨hr ▸ mem_range_self s, fun hn => hn.elim
    (fun hn => hs0.ne' ((Set.ext_iff.1 h0 s).1 hn))
    fun hn => hs1.ne ((Set.ext_iff.1 h1 s).1 hn)⟩

/-- Without one of its places a link is still connected. -/
theorem isPreconnected_link_diff_right : IsPreconnected (st.link u v \ st.place v) := by
  refine (st.isPreconnected_link_diff u v h).subset_closure
    (sdiff_subset_sdiff_right subset_union_right) ?_
  exact sdiff_subset.trans (st.link_subset_closure_diff h)

end Stage

namespace Stage

variable (st : Stage m p G D) (hsv : m.sides ∩ m.traces ⊆ m.vertices)
include hsv

/-- A face without vertices that reaches the traces has a point there as its place. -/
theorem place_eq_singleton {u : F} (hu : Disjoint (st.place u) (p ⁻¹' m.vertices)) {a : W}
    (ha : a ∈ st.place u) (hat : p a ∈ m.traces) : st.place u = {a} := by
  rcases st.place_cases u with ⟨w, hw⟩ | ⟨w, -, hw⟩
  · rw [hw, mem_singleton_iff] at ha
    rw [hw, ha]
  · exact absurd (hsv ⟨connectedComponentIn_subset (p ⁻¹' m.sides) w (hw ▸ ha), hat⟩)
      (hu.notMem_of_mem_left ha)

variable {X' : Type} [TopologicalSpace X'] {m' : Marking X'} (c : Cut m m')
  (hp : Canon.IsUniversalCover p) (hb : IsClosed (boundary 3 X))
  [T2Space X] [LocallyPathConnectedSpace W] (w₀ : W)
include hb

/-- The link at a face that is a point of a lifted surface and has no vertex lies in it, when it
follows the traces. -/
theorem link_subset_pieceSet_of_disjoint {u v : F} (h : D.Adj u v)
    (hu : Disjoint (st.place u) (p ⁻¹' m.vertices)) {e : Canon.Piece (p w₀) c.C.surface} {a : W}
    (ha : a ∈ st.place u) (hae : a ∈ hp.pieceSet w₀ e)
    (htr : st.link u v ⊆ p ⁻¹' m.traces) : st.link u v ⊆ hp.pieceSet w₀ e := by
  set L := st.link u v \ st.place v
  have hpatt : ∀ {z}, z ∈ p ⁻¹' m.patterned → p z ∈ boundary 3 X := fun hz =>
    closure_minimal sdiff_subset hb hz
  have har : p a ∈ c.C.surface ∩ boundary 3 X := ⟨hae.1, hpatt (st.place_subset u ha)⟩
  have hone := st.place_eq_singleton hsv hu ha (c.rim_subset har)
  have haL : a ∈ L := by
    obtain ⟨z, hz, hzu⟩ := st.link_meets u v h
    rw [hone, mem_singleton_iff] at hzu
    exact ⟨hzu ▸ hz, (st.disjoint_place u v h.ne).notMem_of_mem_left ha⟩
  have hsub : p '' L ⊆ m.traces \ m.vertices := image_subset_iff.2 fun y hy =>
    ⟨htr hy.1, fun hyV => (st.link_vertices u v h htr ⟨hy.1, hyV⟩).elim
      (fun hyu => hu.notMem_of_mem_left hyu hyV) hy.2⟩
  have hLS : L ⊆ p ⁻¹' c.C.surface := fun y hy =>
    c.rim_branch _ har (hsub ⟨a, haL, rfl⟩).2
      (((st.isPreconnected_link_diff_right h).image p
        hp.isCoveringMap.continuous.continuousOn).subset_connectedComponentIn
          ⟨a, haL, rfl⟩ hsub ⟨y, hy, rfl⟩)
  exact (st.link_subset_closure_diff h).trans (closure_minimal
    ((sdiff_subset_sdiff_right subset_union_right).trans
      (c.C.subset_pieceSet_of_isPreconnected hp w₀ (st.isPreconnected_link_diff_right h) hLS
        ⟨a, haL, hae⟩))
    (c.C.isClosed_pieceSet hp w₀ e))

/-- **Faces crossing one surface are joined along it.** -/
theorem link_subset_pieceSet {u v : F} (h : D.Adj u v) {e : Canon.Piece (p w₀) c.C.surface}
    (hu : (st.place u ∩ hp.pieceSet w₀ e).Nonempty)
    (hv : (st.place v ∩ hp.pieceSet w₀ e).Nonempty) : st.link u v ⊆ hp.pieceSet w₀ e := by
  obtain ⟨a, ha, hae⟩ := hu
  obtain ⟨b, hbv, hbe⟩ := hv
  have htr : ∀ {z : W} {w : F}, z ∈ st.place w → z ∈ hp.pieceSet w₀ e → p z ∈ m.traces :=
    fun hz hze => c.rim_subset ⟨hze.1, closure_minimal sdiff_subset hb (st.place_subset _ hz)⟩
  have hlink := st.link_trace_full u v h ⟨a, ha, htr ha hae⟩ ⟨b, hbv, htr hbv hbe⟩
  rcases st.adj_vertices u v h with hd | hd
  · exact st.link_subset_pieceSet_of_disjoint hsv c hp hb w₀ h hd ha hae hlink
  · rw [st.link_comm] at hlink ⊢
    exact st.link_subset_pieceSet_of_disjoint hsv c hp hb w₀ h.symm hd hbv hbe hlink

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
include hloc

/-- **Faces at one vertex are joined in its closed region.** -/
theorem link_subset_region {u v : F} (h : D.Adj u v) {x : Canon.Piece (p w₀) c.C.surfaceᶜ}
    (hu : x ∈ c.C.vertexSet hp w₀ (st.place u)) (hv : x ∈ c.C.vertexSet hp w₀ (st.place v)) :
    st.link u v ⊆ c.C.region hp w₀ x := by
  wlog hpt : ∃ a, st.place u = {a} generalizing u v
  · rw [st.link_comm]
    exact this h.symm hv hu ((st.adj_point u v h).resolve_left hpt)
  obtain ⟨a, ha⟩ := hpt
  have hax : a ∈ c.C.region hp w₀ x := by
    obtain ⟨z, hz, hzx⟩ := hu
    rw [ha, mem_singleton_iff] at hz
    exact hz ▸ hzx
  have hal : a ∈ st.link u v := by
    obtain ⟨z, hz, hzu⟩ := st.link_meets u v h
    rw [ha, mem_singleton_iff] at hzu
    exact hzu ▸ hz
  have hcl := st.link_subset_closure_diff h
  obtain ⟨y, hy⟩ := st.link_diff_nonempty h
  rcases st.link_side c hp hb h with hS | hS
  · set e := hp.pieceAt w₀ c.C.surface y (hS hy)
    have he : st.link u v ⊆ hp.pieceSet w₀ e := hcl.trans (closure_minimal
      (c.C.subset_pieceSet_of_isPreconnected hp w₀ (st.isPreconnected_link_diff u v h) hS
        ⟨y, hy, hS hy, rfl⟩) (c.C.isClosed_pieceSet hp w₀ e))
    have hx : c.C.minus e = x ∨ c.C.plus e = x := by
      obtain ⟨h₁, h₂⟩ := he hal
      rcases (c.C.mem_region_iff hp w₀).1 hax with ⟨h₃, -⟩ | ⟨e', ⟨h₃, h₄⟩, hx⟩
      · exact absurd h₁ h₃
      · exact (h₄.symm.trans h₂) ▸ hx
    exact he.trans (c.C.pieceSet_subset_region hp w₀ hx)
  · obtain ⟨r, hr⟩ := c.C.exists_subset_pieceSet_compl hp w₀ (st.isPreconnected_link_diff u v h) hS hy
    have hreg : st.link u v ⊆ c.C.region hp w₀ r :=
      hcl.trans (closure_minimal (fun z hz => .inl (hr hz)) (c.C.isClosed_region hp w₀ r))
    by_cases hrx : r = x
    · exact hrx ▸ hreg
    exfalso
    have har := hreg hal
    have hrv : r ∈ c.C.vertexSet hp w₀ (st.place v) := by
      obtain ⟨z, hz, hzv⟩ := st.link_meets v u h.symm
      exact ⟨z, hzv, hreg (st.link_comm v u ▸ hz)⟩
    rcases (c.C.mem_region_iff hp w₀).1 har with ⟨h₁, hr₁⟩ | ⟨e, hae, hre⟩
    · rcases (c.C.mem_region_iff hp w₀).1 hax with ⟨h₂, hx₁⟩ | ⟨e, hae, -⟩
      · exact hrx (hr₁.symm.trans hx₁)
      · exact h₁ hae.1
    rcases (c.C.mem_region_iff hp w₀).1 hax with ⟨h₁, -⟩ | ⟨e', hae', hxe⟩
    · exact h₁ hae.1
    obtain rfl : e' = e := hae'.2.symm.trans hae.2
    have hends : c.C.minus e' ∈ c.C.vertexSet hp w₀ (st.place v) ∧
        c.C.plus e' ∈ c.C.vertexSet hp w₀ (st.place v) := by
      rcases hre with rfl | rfl <;> rcases hxe with rfl | rfl
      · exact absurd rfl hrx
      · exact ⟨hrv, hv⟩
      · exact ⟨hv, hrv⟩
      · exact absurd rfl hrx
    have hlink := st.link_subset_pieceSet hsv c hp hb w₀ h ⟨a, ha ▸ rfl, hae⟩
      ((c.C.inter_pieceSet_nonempty_iff hp w₀ hloc (st.isPreconnected_place v) e').2 hends)
    exact hS.notMem_of_mem_left hy (hlink hy.1).1

end Stage

namespace Cut

variable {X' : Type} [TopologicalSpace X'] {m' : Marking X'} (c : Cut m m')

/-- The traces of the cut manifold lie over the old traces and the surface. -/
theorem traces_subset : m'.traces ⊆ c.q ⁻¹' (m.traces ∪ c.C.surface) := by
  obtain ⟨ι, _, L, e, R, T, -, -, -, heq, -⟩ := c.exists_triangulation
  rw [heq]
  refine union_subset ((closure_minimal (preimage_mono sdiff_subset)
    (c.isClosed_trace.preimage c.splitting.continuous)).trans
      (preimage_mono subset_union_left)) (preimage_mono ?_)
  rintro _ ⟨z, -, rfl⟩
  exact .inr z.2

/-- Over an old trace off the surface the cut manifold has a trace. -/
theorem preimage_diff_subset_traces : c.q ⁻¹' (m.traces \ c.C.surface) ⊆ m'.traces := by
  obtain ⟨ι, _, L, e, R, T, -, -, -, heq, -⟩ := c.exists_triangulation
  rw [heq]
  exact subset_closure.trans subset_union_left

/-- The closure of that is among the traces. -/
theorem closure_preimage_diff_subset_traces :
    closure (c.q ⁻¹' (m.traces \ c.C.surface)) ⊆ m'.traces := by
  obtain ⟨ι, _, L, e, R, T, -, -, -, heq, -⟩ := c.exists_triangulation
  rw [heq]
  exact subset_union_left

include c in
/-- **After a cut the traces meet the sides only in vertices.** -/
theorem sides_inter_traces_subset (hsv : m.sides ∩ m.traces ⊆ m.vertices) :
    m'.sides ∩ m'.traces ⊆ m'.vertices := by
  rintro x ⟨hs, ht⟩
  rw [c.sides_eq] at hs
  have hcusp : c.q x ∈ m.cusp := hs.elim (fun h => c.sides_subset h) fun h => h.1.2
  by_cases hS : c.q x ∈ c.C.surface
  · exact c.vertices_rim ⟨ht, hS, c.cusp_subset hcusp⟩
  · exact c.vertices_old ⟨hsv ⟨hs.resolve_right fun h => hS h.1.1,
      (c.traces_subset ht).resolve_right hS⟩, ht⟩

/-- The patterned part misses the new sides. -/
theorem notMem_newSides (hp : Canon.IsUniversalCover p) {w : W} (hw : p w ∈ m.patterned) :
    p w ∉ c.newSides := fun hn => by
  have hwS : w ∈ p ⁻¹' (c.C.surface ∩ m.cusp) := hn.1
  rcases c.span W p hp w hwS with h | ⟨a, b, hab, -⟩
  · exact h.notMem_of_mem_left (mem_connectedComponentIn hwS) (.inr hw)
  · have ha : a ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w ∩ p ⁻¹' m.sides :=
      hab.symm ▸ mem_insert a {b}
    exact hn.2.notMem_of_mem_left ((isPreconnected_connectedComponentIn.image p
      hp.isCoveringMap.continuous.continuousOn).subset_connectedComponentIn
        ⟨w, mem_connectedComponentIn hwS, rfl⟩
        (image_subset_iff.2 (connectedComponentIn_subset _ _)) ⟨a, ha.1, rfl⟩) ha.2

variable (hb : IsClosed (boundary 3 X)) (hsv : m.sides ∩ m.traces ⊆ m.vertices)
include hb

/-- Over the patterned part the traces of the cut manifold lie over the old traces. -/
theorem mem_traces_of_patterned {x : X'} (hx : c.q x ∈ m.patterned) (hxt : x ∈ m'.traces) :
    c.q x ∈ m.traces :=
  (c.traces_subset hxt).elim id fun hS => c.rim_subset ⟨hS, closure_minimal sdiff_subset hb hx⟩

include hsv

/-- A vertex of the cut manifold over the patterned part is over an old vertex. -/
theorem mem_vertices_of_patterned (hp : Canon.IsUniversalCover p) {w : W} {x : X'}
    (hx : c.q x = p w) (hw : p w ∈ m.patterned) (hxv : x ∈ m'.vertices) : p w ∈ m.vertices := by
  rw [← hx] at hw ⊢
  by_cases hS : c.q x ∈ c.C.surface
  · have hrim : c.q x ∈ c.C.surface ∩ boundary 3 X := ⟨hS, closure_minimal sdiff_subset hb hw⟩
    rcases c.vertices_old_rim ⟨hxv, hrim⟩ with hv | hv
    · exact hv.1
    rw [c.sides_eq] at hv
    rcases hv with hv | hv
    · exact hsv ⟨hv, c.rim_subset hrim⟩
    · exact absurd (hx ▸ hv) (c.notMem_newSides hp (hx ▸ hw))
  · exact (c.vertices_subset hxv).resolve_right hS

variable [T2Space X] [CompactSpace X'] [LocallyPathConnectedSpace W] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] (hp : Canon.IsUniversalCover p) (w₀ : W)
  (hX : IsTopologicalManifold 3 X) (st : Stage m p G D)
  {x : Canon.Piece (p w₀) c.C.surfaceᶜ} {u v : F} (h : D.Adj u v)
  (hu : x ∈ c.C.vertexSet hp w₀ (st.place u)) (hv : x ∈ c.C.vertexSet hp w₀ (st.place v))

omit hb hsv in
include hX in
/-- The lifted piece of a vertex lies homeomorphically over its region. -/
theorem isInducing_piece (x : Canon.Piece (p w₀) c.C.surfaceᶜ) :
    IsInducing fun y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}) => y.1.1.2 :=
  IsInducing.subtypeVal.comp (c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) x).isInducing

include hX h hu hv

/-- A link along the old traces off the surface follows the traces of the child. -/
theorem child_link_subset_traces (htr : st.link u v ⊆ p ⁻¹' m.traces)
    (hS : Disjoint (st.link u v \ (st.place u ∪ st.place v)) (p ⁻¹' c.C.surface)) :
    {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}) | y.1.1.2 ∈ st.link u v} ⊆
      {y | y.1.1.1 ∈ m'.traces} := by
  intro y hy
  let g := fun y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}) => y.1.1.2
  set L := st.link u v \ (st.place u ∪ st.place v)
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) x
  have he : ∀ y, (e y : W) = g y := fun _ => rfl
  have hreg : L ⊆ range g := fun z hz => ⟨e.symm ⟨z, st.link_subset_region hsv c hp hb w₀
      (IsSplitting.exists_nhds_loops_null hX) h hu hv hz.1⟩,
    (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
  have hy' : y ∈ closure (g ⁻¹' L) := by
    rw [(c.isInducing_piece hp w₀ hX x).closure_eq_preimage_closure_image]
    show g y ∈ closure (g '' (g ⁻¹' L))
    rw [image_preimage_eq_of_subset hreg]
    exact st.link_subset_closure_diff h hy
  have hc : Continuous fun y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}) => y.1.1.1 := by
    fun_prop
  have hy'' := mem_closure_image (hc.continuousAt (x := y)) hy'
  refine c.closure_preimage_diff_subset_traces (closure_mono ?_ hy'')
  rintro _ ⟨z, hz, rfl⟩
  show c.q z.1.1.1 ∈ m.traces \ c.C.surface
  rw [z.1.2]
  exact ⟨htr hz.1, fun hzS => hS.notMem_of_mem_left hz hzS⟩

omit hu hv hX [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- Along the surface a link reaches the traces of the child only at the places. -/
theorem child_link_inter_traces
    (hS : st.link u v \ (st.place u ∪ st.place v) ⊆ p ⁻¹' c.C.surface)
    (htr : st.link u v ⊆ p ⁻¹' m.traces) :
    {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}) | y.1.1.2 ∈ st.link u v} ∩
        {y | y.1.1.1 ∈ m'.traces} ⊆ {y | y.1.1.2 ∈ st.place u ∪ st.place v} := by
  rintro y ⟨hy, hyt⟩
  by_contra hn
  have hpat : p y.1.1.2 ∈ m.patterned := st.link_subset u v h hy
  have hrim : c.q y.1.1.1 ∈ c.C.surface ∩ boundary 3 X := by
    rw [y.1.2]
    exact ⟨hS ⟨hy, hn⟩, closure_minimal sdiff_subset hb hpat⟩
  exact hn (st.link_vertices u v h htr ⟨hy, c.mem_vertices_of_patterned hb hsv hp y.1.2 hpat
    (c.vertices_rim ⟨hyt, hrim⟩)⟩)

/-- **A link follows the traces of the child or avoids them.** -/
theorem child_link_trace :
    {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}) | y.1.1.2 ∈ st.link u v} ⊆
        {y | y.1.1.1 ∈ m'.traces} ∨
      {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}) | y.1.1.2 ∈ st.link u v} ∩
          {y | y.1.1.1 ∈ m'.traces} ⊆ {y | y.1.1.2 ∈ st.place u ∪ st.place v} := by
  rcases st.link_trace u v h with htr | htr
  · exact (st.link_side c hp hb h).symm.imp (c.child_link_subset_traces hb hsv hp w₀ hX st h hu hv htr)
      fun hS => c.child_link_inter_traces hb hsv hp w₀ st h hS htr
  · refine .inr fun y ⟨hy, hyt⟩ => htr ⟨hy, show p y.1.1.2 ∈ m.traces from ?_⟩
    rw [← y.1.2]
    exact c.mem_traces_of_patterned hb (y.1.2.symm ▸ st.link_subset u v h hy) hyt

/-- **A link follows the traces of the child if both places meet them.** -/
theorem child_link_trace_full
    (hyu : ∃ y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}),
      y.1.1.2 ∈ st.place u ∧ y.1.1.1 ∈ m'.traces)
    (hyv : ∃ y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}),
      y.1.1.2 ∈ st.place v ∧ y.1.1.1 ∈ m'.traces) :
    {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}) | y.1.1.2 ∈ st.link u v} ⊆
      {y | y.1.1.1 ∈ m'.traces} := by
  have old : ∀ {w : F} (y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x})),
      y.1.1.2 ∈ st.place w → y.1.1.1 ∈ m'.traces → p y.1.1.2 ∈ m.traces := fun y hy hyt => by
    rw [← y.1.2]
    exact c.mem_traces_of_patterned hb (y.1.2.symm ▸ st.place_subset _ hy) hyt
  obtain ⟨y, hy, hyt⟩ := hyu
  obtain ⟨z, hz, hzt⟩ := hyv
  have htr := st.link_trace_full u v h ⟨_, hy, old y hy hyt⟩ ⟨_, hz, old z hz hzt⟩
  refine c.child_link_subset_traces hb hsv hp w₀ hX st h hu hv htr
    ((st.link_side c hp hb h).resolve_left fun hS => ?_)
  have hsub : st.link u v ⊆ p ⁻¹' c.C.surface := (st.link_subset_closure_diff h).trans
    (closure_minimal hS (c.C.isCompact.isClosed.preimage hp.isCoveringMap.continuous))
  have free : ∀ {w w' : F} (y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x})),
      y.1.1.2 ∈ st.place w → y.1.1.1 ∈ m'.traces → (st.link w w' ∩ st.place w).Nonempty →
      st.link w w' ⊆ p ⁻¹' c.C.surface → Disjoint (st.place w) (p ⁻¹' m.vertices) → False := by
    intro w w' y hy hyt ⟨a, hal, ha⟩ hlS hd
    have hpat := st.place_subset w hy
    have hone := st.place_eq_singleton hsv hd hy (old y hy hyt)
    rw [hone, mem_singleton_iff] at ha
    have hrim : c.q y.1.1.1 ∈ c.C.surface ∩ boundary 3 X := by
      rw [y.1.2]
      exact ⟨ha ▸ hlS hal, closure_minimal sdiff_subset hb hpat⟩
    exact hd.notMem_of_mem_left hy
      (c.mem_vertices_of_patterned hb hsv hp y.1.2 hpat (c.vertices_rim ⟨hyt, hrim⟩))
  rcases st.adj_vertices u v h with hd | hd
  · exact free y hy hyt (st.link_meets u v h) hsub hd
  · exact free z hz hzt (st.link_meets v u h.symm) (st.link_comm v u ▸ hsub) hd

omit hu hv hX [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **On the traces of the child a link has vertices only at the places.** -/
theorem child_link_vertices :
    {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}) | y.1.1.2 ∈ st.link u v} ∩
        {y | y.1.1.1 ∈ m'.traces ∧ y.1.1.1 ∈ m'.vertices} ⊆
      {y | y.1.1.2 ∈ st.place u ∪ st.place v} := by
  rintro y ⟨hy, hyt, hyv⟩
  have hpat : p y.1.1.2 ∈ m.patterned := st.link_subset u v h hy
  have hvert := c.mem_vertices_of_patterned hb hsv hp y.1.2 hpat hyv
  rcases st.link_trace u v h with htr | htr
  · exact st.link_vertices u v h htr ⟨hy, hvert⟩
  · refine htr ⟨hy, show p y.1.1.2 ∈ m.traces from ?_⟩
    rw [← y.1.2]
    exact c.mem_traces_of_patterned hb (y.1.2.symm ▸ hpat) hyt

omit hu hv hX [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Of two adjacent kept faces one has no vertex of the child.** -/
theorem child_adj_vertices :
    Disjoint {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}) | y.1.1.2 ∈ st.place u}
        {y | y.1.1.1 ∈ m'.vertices} ∨
      Disjoint {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {x}) | y.1.1.2 ∈ st.place v}
        {y | y.1.1.1 ∈ m'.vertices} :=
  (st.adj_vertices u v h).imp
    (fun hd => disjoint_left.2 fun y hy hyv => hd.notMem_of_mem_left hy
      (c.mem_vertices_of_patterned hb hsv hp y.1.2 (st.place_subset u hy) hyv))
    fun hd => disjoint_left.2 fun y hy hyv => hd.notMem_of_mem_left hy
      (c.mem_vertices_of_patterned hb hsv hp y.1.2 (st.place_subset v hy) hyv)

end Cut

end Manifold3.Pattern

end
