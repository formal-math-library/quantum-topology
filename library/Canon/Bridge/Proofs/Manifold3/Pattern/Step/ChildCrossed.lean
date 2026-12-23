/-
Crossed cells of a child.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildBands
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CrossedEnds
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CuspRegions

/-!
# Crossed cells of a child

The drawing of a child gives each crossing point at its vertex a band, with a face that tells the
crossing arcs apart.  So what a crossed cell of the parent, or a crossed non-compact cusp, leaves
in the piece of the vertex lies in a region of a square of the child with a new face, and each new
face of that square is that of an arc whose piece of cusp lies in the region.

## Main definitions and results

* `Manifold3.Pattern.Cut.IsCrossingPoint`: a point of a crossing arc.
* `Manifold3.Pattern.Cut.IsCrossedRegion`: a region of a child with new faces at crossing arcs.
* `Manifold3.Pattern.Cut.exists_crossed_of_cell`: over a crossed cell.
* `Manifold3.Pattern.Cut.exists_crossed_of_cusp`: over a crossed cusp.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Manifold3.Pattern

variable {X W X' : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace X']
  {p : W → X} {m : Marking X} {m' : Marking X'} {G F F' : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F}

/-- What two webs share is in the web of the shared faces. -/
theorem Stage.web_inter_web_subset (st : Stage m p G D) (s t : Set F) :
    web D st.place st.link s ∩ web D st.place st.link t ⊆ web D st.place st.link (s ∩ t) := by
  rintro z ⟨hs, ht⟩
  by_cases h : ∃ u, z ∈ st.place u
  · obtain ⟨u, hu⟩ := h
    exact .inl (mem_iUnion₂.2 ⟨u, ⟨st.mem_of_mem_web hu hs, st.mem_of_mem_web hu ht⟩, hu⟩)
  push Not at h
  have hout : ∀ {s : Set F}, z ∈ web D st.place st.link s → ∃ u ∈ s, ∃ u' ∈ s,
      D.Adj u u' ∧ z ∈ st.link u u' \ (st.place u ∪ st.place u') := fun {s} hz => by
    rcases hz with hz | hz
    · obtain ⟨u, -, hu⟩ := mem_iUnion₂.1 hz
      exact absurd hu (h u)
    · simp only [mem_iUnion] at hz
      obtain ⟨u, hu, u', hu', hadj, hl⟩ := hz
      exact ⟨u, hu, u', hu', hadj, hl, fun hn => hn.elim (h u) (h u')⟩
  obtain ⟨u, hu, u', hu', hadj, hl⟩ := hout hs
  obtain ⟨k, hk, k', hk', hadj', hl'⟩ := hout ht
  have he : s(u, u') = s(k, k') := by_contra fun e =>
    (st.disjoint_link u u' k k' hadj hadj' e).notMem_of_mem_left hl hl'
  have : u ∈ t ∧ u' ∈ t := by
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hk, hk'⟩, ⟨hk', hk⟩]
  exact .inr (mem_iUnion₂.2 ⟨u, ⟨hu, this.1⟩, mem_iUnion₂.2 ⟨u', ⟨hu', this.2⟩,
    mem_iUnion.2 ⟨hadj, hl.1⟩⟩⟩)

namespace Cut

variable (c : Cut m m')

/-- A point of a crossing arc off the patterned part. -/
def IsCrossingPoint (p : W → X) (z : W) : Prop :=
  p z ∈ c.C.surface ∧ p z ∉ m.patterned ∧
    ¬ Disjoint (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z) (p ⁻¹' m.sides)

variable (st : Stage m p G D) (hp : Canon.IsUniversalCover p) (w₀ : W)

include hp in
/-- A lifted surface and a lifted cusp component share one arc. -/
theorem mem_arc_of_mem {z t : W} (hz : p z ∈ c.C.surface) (hzc : p z ∈ m.cusp)
    (htS : t ∈ connectedComponentIn (p ⁻¹' c.C.surface) z)
    (htP : t ∈ connectedComponentIn (p ⁻¹' m.cusp) z) :
    t ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z := by
  have hsub : connectedComponentIn (p ⁻¹' c.C.surface) z ∩ connectedComponentIn (p ⁻¹' m.cusp) z ⊆
      p ⁻¹' (c.C.surface ∩ m.cusp) := fun s hs =>
    ⟨connectedComponentIn_subset (p ⁻¹' c.C.surface) z hs.1,
      connectedComponentIn_subset (p ⁻¹' m.cusp) z hs.2⟩
  exact (c.once W p hp z z).subset_connectedComponentIn
    ⟨mem_connectedComponentIn hz, mem_connectedComponentIn hzc⟩ hsub ⟨htS, htP⟩

include st in
/-- An arc through a place reaches the sides. -/
theorem not_disjoint_of_place {z : W} {u : F}
    (h : (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place u).Nonempty) :
    ¬ Disjoint (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z) (p ⁻¹' m.sides) := by
  obtain ⟨t, ht, htu⟩ := h
  exact not_disjoint_iff.2 ⟨t, ht, c.rim_frontier
    ⟨connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) z ht, st.place_subset u htu⟩⟩

variable [T2Space X] [LocallyPathConnectedSpace W]

omit [T2Space X] in
/-- A lifted surface at a closed region lies in it. -/
theorem surface_component_subset_region {z : W} (hzS : p z ∈ c.C.surface)
    {v : Canon.Piece (p w₀) c.C.surfaceᶜ} (hv : z ∈ c.C.region hp w₀ v) :
    connectedComponentIn (p ⁻¹' c.C.surface) z ⊆ c.C.region hp w₀ v := by
  obtain ⟨h, -⟩ | ⟨e, he, hev⟩ := (c.C.mem_region_iff hp w₀).1 hv
  · exact absurd hzS h
  · rw [c.C.connectedComponentIn_preimage_surface hp w₀ hzS, he.2]
    exact c.C.pieceSet_subset_region hp w₀ hev

omit [T2Space X] in
include st in
/-- A face whose place is at an arc of the region of a vertex is at the vertex. -/
theorem mem_vertexSet_of_arc {z : W} {u : F} (hzS : p z ∈ c.C.surface)
    {v : Canon.Piece (p w₀) c.C.surfaceᶜ} (hv : z ∈ c.C.region hp w₀ v)
    (h : (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place u).Nonempty) :
    v ∈ c.C.vertexSet hp w₀ (st.place u) := by
  obtain ⟨t, ht, htu⟩ := h
  exact ⟨t, htu, c.surface_component_subset_region hp w₀ hzS hv
    (connectedComponentIn_mono z (preimage_mono inter_subset_left) ht)⟩

variable [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hX : IsTopologicalManifold 3 X) {v : Canon.Piece (p w₀) c.C.surfaceᶜ}
  {D' : SimpleGraph F'} {place : F' → Set (c.LiftedPiece hp w₀ v)}
  {link : F' → F' → Set (c.LiftedPiece hp w₀ v)}
  (f : D.induce {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} ↪g D')

/-- A region of a child with two opposite kept faces and a new one, each new face that of a
crossing arc whose piece of cusp is in it. -/
def IsCrossedRegion (face : W → F') (s : Set F') (C : Set (c.LiftedPiece hp w₀ v)) : Prop :=
  (∃ a b, a ≠ b ∧ ¬ D.Adj a.1 b.1 ∧ f a ∈ s ∧ f b ∈ s) ∧
  (∃ n ∈ s, n ∉ range f) ∧ ∀ n ∈ s, n ∉ range f → ∃ z ∈ c.C.region hp w₀ v,
    c.IsCrossingPoint p z ∧ n = face z ∧
      {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈
        (connectedComponentIn (p ⁻¹' m.cusp) z ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned} ⊆ C

include hX in
/-- A point of a child off the surface lies in the piece of its vertex. -/
theorem mem_pieceSet_of_notMem {y : c.LiftedPiece hp w₀ v} (hy : p y.1.1.2 ∉ c.C.surface) :
    y.1.1.2 ∈ hp.pieceSet w₀ v :=
  ((c.C.mem_region_iff hp w₀).1 (c.mem_region hp w₀ hX y)).resolve_right
    (fun ⟨_, he, _⟩ => hy he.1) |>.elim fun h h' => ⟨h, h'⟩

include hX in
/-- The component of a parent point off web and surface lifts into one component of the child. -/
theorem preimage_component_subset
    (hweb' : ∀ u ∈ web D' place link univ, p u.1.1.2 ∉ c.C.surface →
      u.1.1.2 ∈ web D st.place st.link univ)
    {y : c.LiftedPiece hp w₀ v}
    (hy : y ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web D' place link univ)
    (hyS : p y.1.1.2 ∉ c.C.surface) (hyW : y.1.1.2 ∉ web D st.place st.link univ) :
    {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ connectedComponentIn
        (p ⁻¹' boundary 3 X \ (web D st.place st.link univ ∪ p ⁻¹' c.C.surface)) y.1.1.2} ⊆
      connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
        web D' place link univ) y := by
  have hyb : p y.1.1.2 ∈ boundary 3 X := by
    have h := hy.1
    rw [c.preimage_boundary hp w₀] at h
    exact h.resolve_right hyS
  set A := p ⁻¹' boundary 3 X \ (web D st.place st.link univ ∪ p ⁻¹' c.C.surface)
  have hyA : y.1.1.2 ∈ A := ⟨hyb, fun h => h.elim hyW hyS⟩
  have hsub : connectedComponentIn A y.1.1.2 ⊆ c.C.region hp w₀ v := by
    obtain ⟨k, hk⟩ := c.C.exists_subset_pieceSet_compl hp w₀ isPreconnected_connectedComponentIn
      (disjoint_left.2 fun t ht h => (connectedComponentIn_subset A y.1.1.2 ht).2 (.inr h))
      (mem_connectedComponentIn hyA)
    obtain rfl : k = v :=
      (hk (mem_connectedComponentIn hyA)).2.symm.trans (c.mem_pieceSet_of_notMem hp w₀ hX hyS).2
    exact fun t ht => .inl (hk ht)
  refine (c.isPreconnected_preimage_region hp w₀ hX isPreconnected_connectedComponentIn
    hsub).subset_connectedComponentIn (mem_connectedComponentIn hyA) fun u hu => ?_
  obtain ⟨hub, hun⟩ := connectedComponentIn_subset A y.1.1.2 hu
  refine ⟨?_, fun h => hun (.inl (hweb' u h fun hS => hun (.inr hS)))⟩
  rw [c.preimage_boundary hp w₀]
  exact .inl hub

variable (hf : ∀ u, place (f u) = {y | y.1.1.2 ∈ st.place u.1})
  (hl : ∀ u u', D.Adj u.1 u'.1 → link (f u) (f u') = {y | y.1.1.2 ∈ st.link u.1 u'.1})

include hX hf hl in
/-- The web of the parent lifts into that of the child. -/
theorem preimage_web_univ_subset :
    {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ web D st.place st.link univ} ⊆
      web D' place link univ := fun u hu =>
  c.preimage_web_subset st hp w₀ f hf hl (s := univ) (subset_univ _) <| by
    rw [mem_ofPred_eq, image_univ, Subtype.range_coe]
    exact c.web_inter_region_subset hp w₀ st
      (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x) v
      ⟨hu, c.mem_region hp w₀ hX u⟩

variable [T2Space W] [LocallyCompactSpace W] [LocallyConnectedSpace m.sides]
  (hweb' : ∀ u ∈ web D' place link univ, p u.1.1.2 ∉ c.C.surface →
    u.1.1.2 ∈ web D st.place st.link univ)
  (face : W → F')
  (hband : ∀ z ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z →
    ∀ a b : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}, a ≠ b →
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place a.1).Nonempty →
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place b.1).Nonempty →
      ∃ B : CrossingBand c st hp w₀ z a b D' place link f, B.face = face z)
  {y : c.LiftedPiece hp w₀ v}
  (hy : y ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web D' place link univ)
  (hyS : p y.1.1.2 ∉ c.C.surface) {R P : Set W}
  (hR : connectedComponentIn
    (p ⁻¹' boundary 3 X \ (web D st.place st.link univ ∪ p ⁻¹' c.C.surface)) y.1.1.2 = R)
  (hP : ∀ t ∈ P, connectedComponentIn (p ⁻¹' m.cusp) t = P)
  (hQ : (P ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned ⊆ R) (hcompact : IsCompact (closure R))
  {a b : F} (hab : a ≠ b) (hnab : ¬ D.Adj a b)

include hX hf hl hweb' hband hy hyS hR hP hQ hcompact hab hnab in
/-- **One arc and a face off the traces.** -/
theorem exists_crossed_end {x : F} (hax : D.Adj a x) (hxb : D.Adj x b)
    (hxv : v ∈ c.C.vertexSet hp w₀ (st.place x))
    (hfront : closure R ∩ web D st.place st.link univ ⊆ web D st.place st.link {a, x, b})
    (hmeet : (closure R ∩ st.place x).Nonempty)
    (hrun : st.link a x ∪ st.link x b ⊆ closure R) {z : W}
    (hz : z ∈ P ∧ z ∈ c.C.region hp w₀ v ∧ p z ∈ c.C.surface ∧ p z ∉ m.patterned ∧
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place a).Nonempty ∧
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place b).Nonempty)
    (hcover : ∀ t ∈ closure R, p t ∈ c.C.surface → t ∉ web D st.place st.link univ →
      t ∈ P ∧ t ∈ connectedComponentIn (p ⁻¹' c.C.surface) z) :
    ∃ s, IsCell D' s ∧ IsCellRegion D' place link s
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) ∧
      c.IsCrossedRegion st hp w₀ f face s
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) := by
  have hweb := c.preimage_web_univ_subset st hp w₀ hX f hf hl
  obtain ⟨hzP, hzv, hzS, hzn, hza, hzb⟩ := hz
  have hzX : c.IsCrossingPoint p z := ⟨hzS, hzn, c.not_disjoint_of_place st hza⟩
  have hyW : y.1.1.2 ∉ web D st.place st.link univ := fun h => hy.2 (hweb h)
  have hyR : y.1.1.2 ∈ R := by
    have h := hy.1
    rw [c.preimage_boundary hp w₀] at h
    rw [← hR]
    exact mem_connectedComponentIn ⟨h.resolve_right hyS, fun h => h.elim hyW hyS⟩
  let a' : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} :=
    ⟨a, c.mem_vertexSet_of_arc st hp w₀ hzS hzv hza⟩
  let b' : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} :=
    ⟨b, c.mem_vertexSet_of_arc st hp w₀ hzS hzv hzb⟩
  obtain ⟨B, hB⟩ := hband z hzv hzX a' b' (fun h => hab (congrArg Subtype.val h)) hza hzb
  obtain ⟨hsq, hcell⟩ := c.child_isCellRegion_end st hp w₀ f hX hweb hweb' hyS hyR hR hP hQ
    (ι := Unit) (z := fun _ => z) (fun _ => B) (fun _ => ⟨hzP, hzv, hzS, hzn⟩)
    (fun t ht htS htW => ⟨(), c.mem_arc_of_mem hp hzS
      (connectedComponentIn_subset (p ⁻¹' m.cusp) z ((hP z hzP).symm ▸ hzP))
      (hcover t ht htS htW).2 ((hP z hzP).symm ▸ (hcover t ht htS htW).1)⟩)
    hf hl hcompact hnab () (fun _ => rfl) (fun h => hab (congrArg Subtype.val h))
    (x := ⟨x, hxv⟩) hax hxb hfront hmeet hrun
  refine ⟨_, .inr ⟨_, _, _, _, hsq, rfl⟩, hcell,
    ⟨a', b', fun h => hab (congrArg Subtype.val h), hnab, by simp, by simp⟩,
    ⟨B.face, by simp, fun ⟨u, hu⟩ => B.face_ne u hu⟩, fun n hn hnr => ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl
  any_goals exact absurd (mem_range_self _) hnr
  refine ⟨z, hzv, hzX, hB, fun u hu => ?_⟩
  refine c.preimage_component_subset st hp w₀ hX hweb' hy hyS hyW ?_
  rw [mem_ofPred_eq, hR]
  rw [mem_ofPred_eq, hP z hzP] at hu
  exact hQ hu

variable
  (hsep : ∀ z ∈ c.C.region hp w₀ v, ∀ z' ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z →
    c.IsCrossingPoint p z' → face z = face z' →
      z' ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z)
  (hnadj : ∀ z ∈ c.C.region hp w₀ v, ∀ z' ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z →
    c.IsCrossingPoint p z' → z' ∉ connectedComponentIn (p ⁻¹' c.C.surface) z →
      ¬ D'.Adj (face z) (face z'))

include hX hf hl hweb' hband hsep hnadj hy hyS hR hP hQ hcompact hab hnab in
/-- **Two arcs.** -/
theorem exists_crossed_middle
    (hfront : closure R ∩ web D st.place st.link univ ⊆ st.place a ∪ st.place b) {z : Bool → W}
    (hz : ∀ i, z i ∈ P ∧ z i ∈ c.C.region hp w₀ v ∧ p (z i) ∈ c.C.surface ∧
      p (z i) ∉ m.patterned ∧
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) (z i) ∩ st.place a).Nonempty ∧
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) (z i) ∩ st.place b).Nonempty)
    (hne : z true ∉ connectedComponentIn (p ⁻¹' c.C.surface) (z false))
    (hcover : ∀ t ∈ closure R, p t ∈ c.C.surface → t ∉ web D st.place st.link univ →
      t ∈ P ∧ ∃ i, t ∈ connectedComponentIn (p ⁻¹' c.C.surface) (z i)) :
    ∃ s, IsCell D' s ∧ IsCellRegion D' place link s
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) ∧
      c.IsCrossedRegion st hp w₀ f face s
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) := by
  have hweb := c.preimage_web_univ_subset st hp w₀ hX f hf hl
  have hzX : ∀ i, c.IsCrossingPoint p (z i) := fun i =>
    ⟨(hz i).2.2.1, (hz i).2.2.2.1, c.not_disjoint_of_place st (hz i).2.2.2.2.1⟩
  have hyW : y.1.1.2 ∉ web D st.place st.link univ := fun h => hy.2 (hweb h)
  have hyR : y.1.1.2 ∈ R := by
    have h := hy.1
    rw [c.preimage_boundary hp w₀] at h
    rw [← hR]
    exact mem_connectedComponentIn ⟨h.resolve_right hyS, fun h => h.elim hyW hyS⟩
  let a' : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} :=
    ⟨a, c.mem_vertexSet_of_arc st hp w₀ (hz true).2.2.1 (hz true).2.1 (hz true).2.2.2.2.1⟩
  let b' : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} :=
    ⟨b, c.mem_vertexSet_of_arc st hp w₀ (hz true).2.2.1 (hz true).2.1 (hz true).2.2.2.2.2⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  choose B hB using fun i =>
    hband (z i) (hz i).2.1 (hzX i) a' b' hab' (hz i).2.2.2.2.1 (hz i).2.2.2.2.2
  have hfaces : (B false).face ≠ (B true).face := fun h => hne <| by
    rw [hB, hB] at h
    exact connectedComponentIn_mono (z false) (preimage_mono inter_subset_left)
      (hsep _ (hz false).2.1 _ (hz true).2.1 (hzX _) (hzX _) h)
  have hnn : ¬ D'.Adj (B false).face (B true).face := by
    rw [hB, hB]
    exact hnadj _ (hz false).2.1 _ (hz true).2.1 (hzX _) (hzX _) hne
  obtain ⟨hsq, hcell⟩ := c.child_isCellRegion_middle st hp w₀ f hX hweb hweb' hyS hyR hR hP hQ B
    (fun i => ⟨(hz i).1, (hz i).2.1, (hz i).2.2.1, (hz i).2.2.2.1⟩)
    (fun t ht htS htW => by
      obtain ⟨htP, i, hi⟩ := hcover t ht htS htW
      have hzP := (hz i).1
      exact ⟨i, c.mem_arc_of_mem hp (hz i).2.2.1
        (connectedComponentIn_subset (p ⁻¹' m.cusp) (z i) ((hP _ hzP).symm ▸ hzP)) hi
        ((hP _ hzP).symm ▸ htP)⟩)
    hf hcompact hnab false true (fun i => by cases i <;> simp) hab' hfaces hnn hfront
  refine ⟨_, .inr ⟨_, _, _, _, hsq, rfl⟩, hcell, ⟨a', b', hab', hnab, by simp, by simp⟩,
    ⟨(B true).face, by simp, fun ⟨u, hu⟩ => (B true).face_ne u hu⟩, fun n hn hnr => ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hn
  have key : ∀ i, {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈
      (connectedComponentIn (p ⁻¹' m.cusp) (z i) ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned} ⊆
      connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
        web D' place link univ) y := fun i u hu => by
    refine c.preimage_component_subset st hp w₀ hX hweb' hy hyS hyW ?_
    rw [mem_ofPred_eq, hR]
    rw [mem_ofPred_eq, hP _ (hz i).1] at hu
    exact hQ hu
  rcases hn with rfl | rfl | rfl | rfl
  exacts [absurd (mem_range_self _) hnr, ⟨_, (hz false).2.1, hzX _, hB false, key false⟩,
    absurd (mem_range_self _) hnr, ⟨_, (hz true).2.1, hzX _, hB true, key true⟩]

omit [PathConnectedSpace X] [LocallyPathConnectedSpace X] [CompactSpace X'] [T2Space W]
  [LocallyCompactSpace W] [LocallyConnectedSpace m.sides] in
include hX in
/-- The piece of a cell at a vertex reaches the place of a face off the traces there. -/
theorem mem_pieceSet_of_disjoint {u : F} (hu : Disjoint (st.place u) (p ⁻¹' m.traces))
    (huv : v ∈ c.C.vertexSet hp w₀ (st.place u)) {t : W} (ht : t ∈ st.place u) :
    t ∈ hp.pieceSet w₀ v := by
  obtain ⟨k, hk⟩ := c.C.exists_mem_region hp w₀ t
  obtain rfl := c.eq_of_mem_vertexSet_of_disjoint st hp w₀ hX hu huv ⟨t, ht, hk⟩
  exact ((c.C.mem_region_iff hp w₀).1 hk).resolve_right (fun ⟨_, he, _⟩ => c.notMem_surface
    (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x)
    ⟨st.place_subset u ht, hu.notMem_of_mem_left ht⟩ he.1) |>.elim fun h h' => ⟨h, h'⟩

omit hyS hR hP hQ hcompact hab hnab in
include hX hf hl hweb' hband hsep hnadj hy in
/-- **Over a crossed cell.** -/
theorem exists_crossed_of_cell (hyS : p y.1.1.2 ∉ c.C.surface) {s : Set F} (hs : IsCell D s)
    {r : Set W} (hr : r ∈ regions p D st.place st.link)
    (hcell : IsCellRegion D st.place st.link s r) (hyr : y.1.1.2 ∈ r) {z₀ : W} (hz₀ : z₀ ∈ r)
    (hz₀S : p z₀ ∈ c.C.surface) :
    ∃ s, IsCell D' s ∧ IsCellRegion D' place link s
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) ∧
      c.IsCrossedRegion st hp w₀ f face s
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) := by
  have hb : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have hloc := IsSplitting.exists_nhds_loops_null hX
  obtain ⟨a, b, x, x', hsq, rfl, hab, hoff, hgate⟩ :=
    c.exists_crossed_square st hp hr hs hcell hz₀ hz₀S
  have hyv := c.mem_pieceSet_of_notMem hp w₀ hX hyS
  obtain ⟨hR, -, hQr⟩ := c.piece_eq_component st hp hX hr w₀ hz₀ hz₀S
    (fun z h h' => (hgate z h h').1) (y := y.1.1.2) ⟨hyr, hyv⟩
  set R := r ∩ hp.pieceSet w₀ v
  set P := connectedComponentIn (p ⁻¹' m.cusp) z₀
  have hP : ∀ t ∈ P, connectedComponentIn (p ⁻¹' m.cusp) t = P := fun t ht =>
    (connectedComponentIn_eq ht).symm
  have hQ : (P ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned ⊆ R := fun t ht => ⟨hQr ht, ht.1.2⟩
  have hRreg : closure R ⊆ c.C.region hp w₀ v :=
    closure_minimal (fun t ht => .inl ht.2) (c.C.isClosed_region hp w₀ v)
  have hcompact : IsCompact (closure R) :=
    hcell.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have hgood : ∀ z ∈ r, p z ∈ c.C.surface → z ∈ c.C.region hp w₀ v →
      z ∈ P ∧ z ∈ c.C.region hp w₀ v ∧ p z ∈ c.C.surface ∧ p z ∉ m.patterned ∧
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place a).Nonempty ∧
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place b).Nonempty :=
    fun z hz hzS hzv => ⟨(hgate z hz hzS).1, hzv, hzS,
      (c.notMem_patterned_of_rim st ⟨hzS, (st.subset_of_mem_regions hr hz).1⟩
        (st.subset_of_mem_regions hr hz).2).1, (hgate z hz hzS).2.1, (hgate z hz hzS).2.2.1⟩
  -- where the closure of the piece reaches the surface or the web
  have hinr : ∀ t ∈ closure R, t ∉ web D st.place st.link univ → t ∈ r := fun t ht htW =>
    by_contra fun h => htW ((st.regions_frontier hp hX hr).2 ⟨closure_mono inter_subset_left ht, h⟩)
  have hfr : closure R ∩ web D st.place st.link univ ⊆ web D st.place st.link
      ({a, x, b, x'} ∩ {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}) := fun t ⟨ht, htW⟩ =>
    st.web_inter_web_subset _ _ ⟨hcell.frontier_subset ⟨closure_mono inter_subset_left ht,
        fun h => (st.subset_of_mem_regions hr h).2 htW⟩,
      c.web_inter_region_subset hp w₀ st hb v ⟨htW, hRreg ht⟩⟩
  have hcases := c.crossed_piece_cases st hp w₀ hX hr hcell hsq hab hoff hz₀ hz₀S
    (fun z h h' => ⟨(hgate z h h').1, (hgate z h h').2.1, (hgate z h h').2.2.1⟩)
    (v := v) ⟨y.1.1.2, hyr, hyv⟩
  obtain ⟨z, hz, hzS, hzv, ⟨hone, hiff⟩ | ⟨z', hz', hzS', hzv', hne, htwo, hxv, hxv'⟩⟩ := hcases
  · have hend : ∀ {q q' : F}, IsSquare D a q b q' → ({a, x, b, x'} : Set F) = {a, q, b, q'} →
        Disjoint (st.place q) (p ⁻¹' m.traces) → v ∈ c.C.vertexSet hp w₀ (st.place q) →
        v ∉ c.C.vertexSet hp w₀ (st.place q') → ∃ s, IsCell D' s ∧ IsCellRegion D' place link s
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) ∧
      c.IsCrossedRegion st hp w₀ f face s
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) := by
      intro q q' hsq' hset hqoff hq hq'
      have hqs : q ∈ ({a, x, b, x'} : Set F) := by rw [hset]; simp
      have hlink : ∀ {k}, k ∈ ({a, x, b, x'} : Set F) → D.Adj k q →
          v ∈ c.C.vertexSet hp w₀ (st.place k) → st.link k q ⊆ closure R := by
        intro k hk hkq hkv
        have hreg := st.link_subset_region st.sides_traces c hp hb w₀ hloc hkq hkv hq
        have hS : Disjoint (st.link k q \ (st.place k ∪ st.place q)) (p ⁻¹' c.C.surface) := by
          refine disjoint_left.2 fun t ht htS => ?_
          have htt : p t ∈ m.traces := c.rim_subset
            ⟨htS, closure_minimal sdiff_subset hb (st.link_subset k q hkq ht.1)⟩
          rcases st.link_trace k q hkq with h | h
          · obtain ⟨t', ht', hq'⟩ := st.link_meets q k hkq.symm
            exact hqoff.notMem_of_mem_left hq' (h (st.link_comm q k ▸ ht'))
          · exact ht.2 (h ⟨ht.1, htt⟩)
        refine (st.link_subset_closure_diff hkq).trans (closure_minimal (fun t ht => ?_)
          isClosed_closure)
        have htv : t ∈ hp.pieceSet w₀ v := ((c.C.mem_region_iff hp w₀).1 (hreg ht.1)).resolve_right
          (fun ⟨_, he, _⟩ => hS.notMem_of_mem_left ht he.1) |>.elim fun h h' => ⟨h, h'⟩
        exact (c.C.isOpen_pieceSet_compl hp w₀ v).closure_inter
          ⟨hcell.link_subset k hk q hqs hkq ht.1, htv⟩
      have hgz := hgood z hz hzS hzv
      refine c.exists_crossed_end st hp w₀ hX f hf hl hweb' face hband hy hyS hR hP hQ hcompact
        hsq'.2.2.2.2.1 hsq'.2.2.2.2.2.2.1 (x := q) hsq'.1 hsq'.2.1 hq
        (fun t ht => ?_) ?_ (union_subset ?_ ?_) hgz fun t ht htS htW => ?_
      · refine web_mono (fun u hu => ?_) (hfr ht)
        obtain ⟨hu, huv⟩ := hu
        rw [hset] at hu
        simp only [mem_insert_iff, mem_singleton_iff] at hu ⊢
        rcases hu with hu | hu | hu | rfl
        exacts [.inl hu, .inr (.inl hu), .inr (.inr hu), absurd huv hq']
      · obtain ⟨t, ht, htq⟩ := hcell.meets_place q hqs
        exact ⟨t, (c.C.isOpen_pieceSet_compl hp w₀ v).closure_inter
          ⟨ht, c.mem_pieceSet_of_disjoint st hp w₀ hX hqoff hq htq⟩, htq⟩
      · exact hlink (by simp) hsq'.1 (c.mem_vertexSet_of_arc st hp w₀ hzS hzv hgz.2.2.2.2.1)
      · rw [st.link_comm]
        exact hlink (by simp) hsq'.2.1.symm
          (c.mem_vertexSet_of_arc st hp w₀ hzS hzv hgz.2.2.2.2.2)
      · exact ⟨(hgate t (hinr t ht htW) htS).1, hone t (hinr t ht htW) htS (hRreg ht)⟩
    by_cases hxv : v ∈ c.C.vertexSet hp w₀ (st.place x)
    · exact hend hsq rfl (hoff.mono_left subset_union_left) hxv (hiff.1 hxv)
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hsq
      refine hend ⟨h4.symm, h3.symm, h2.symm, h1.symm, h5, Ne.symm h6, h7, fun h => h8 h.symm⟩ ?_
        (hoff.mono_left subset_union_right) (by_contra fun h => hxv (hiff.2 h)) hxv
      ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  · refine c.exists_crossed_middle st hp w₀ hX f hf hl hweb' face hband hy hyS hR hP hQ hcompact
      hsq.2.2.2.2.1 hsq.2.2.2.2.2.2.1 hsep hnadj (fun t ht => ?_) (z := fun i => cond i z' z)
      (fun i => by cases i; exacts [hgood z hz hzS hzv, hgood z' hz' hzS' hzv']) hne
      fun t ht htS htW => ⟨(hgate t (hinr t ht htW) htS).1, ?_⟩
    · have hweb₂ := web_mono (t := {a, b}) (fun u hu => ?_) (hfr ht)
      · rcases hweb₂ with h | h
        · simpa using h
        · simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff] at h
          obtain ⟨u, rfl | rfl, u', rfl | rfl, hadj, -⟩ := h
          exacts [absurd hadj (SimpleGraph.irrefl D), absurd hadj hsq.2.2.2.2.2.2.1,
            absurd hadj.symm hsq.2.2.2.2.2.2.1, absurd hadj (SimpleGraph.irrefl D)]
      obtain ⟨hu, huv⟩ := hu
      simp only [mem_insert_iff, mem_singleton_iff] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl
      exacts [.inl rfl, absurd huv hxv, .inr rfl, absurd huv hxv']
    · rcases htwo t (hinr t ht htW) htS (hRreg ht) with h | h
      exacts [⟨false, h⟩, ⟨true, h⟩]

omit hyS hR hP hQ hcompact hab hnab in
include hX hf hl hweb' hband hsep hnadj hy in
/-- **Over a crossed cusp.** -/
theorem exists_crossed_of_cusp (hyS : p y.1.1.2 ∉ c.C.surface) {w : W}
    (hr : connectedComponentIn (p ⁻¹' m.cusp) w \ web D st.place st.link univ ∈
      regions p D st.place st.link)
    (hnc : ¬ IsCompact (connectedComponentIn (p ⁻¹' m.cusp) w))
    (hyr : y.1.1.2 ∈ connectedComponentIn (p ⁻¹' m.cusp) w) {t : W}
    (ht : t ∈ connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v)
    (htS : p t ∈ c.C.surface) (hts : p t ∈ m.sides) :
    ∃ s, IsCell D' s ∧ IsCellRegion D' place link s
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) ∧
      c.IsCrossedRegion st hp w₀ f face s
        (connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \
          web D' place link univ) y) := by
  have hweb := c.preimage_web_univ_subset st hp w₀ hX f hf hl
  obtain ⟨hcomp, a, b, hab, hnab, -, hplaces, hgates, z, hz, z', hz', hzS, hzS', hne, htwo⟩ :=
    c.exists_rectangle_of_crossed st hp w₀ hr hnc ht htS hts
  set P := connectedComponentIn (p ⁻¹' m.cusp) w
  have hR := c.cuspRegion_piece_eq st hp w₀ hr hnc (v := v) (y := y.1.1.2)
    ⟨⟨hyr, fun h => hy.2 (hweb h)⟩, c.mem_pieceSet_of_notMem hp w₀ hX hyS⟩
  set R := (P ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned
  have hK : IsClosed (P ∩ c.C.region hp w₀ v) :=
    (Canon.TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
      (c.isClosed_cusp.preimage hp.isCoveringMap.continuous) w).inter (c.C.isClosed_region hp w₀ v)
  have hclR : closure R ⊆ P ∩ c.C.region hp w₀ v :=
    closure_minimal (fun s hs => ⟨hs.1.1, .inl hs.1.2⟩) hK
  have hgood : ∀ {s}, s ∈ (P ∩ c.C.region hp w₀ v) \ web D st.place st.link univ →
      p s ∈ c.C.surface → s ∈ P ∧ s ∈ c.C.region hp w₀ v ∧ p s ∈ c.C.surface ∧
      p s ∉ m.patterned ∧
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) s ∩ st.place a).Nonempty ∧
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) s ∩ st.place b).Nonempty :=
    fun {s} hs hsS => ⟨hs.1.1, hs.1.2, hsS, (c.notMem_patterned_of_rim st
      ⟨hsS, c.cusp_subset (connectedComponentIn_subset (p ⁻¹' m.cusp) w hs.1.1)⟩ hs.2).1,
      hgates s hs hsS⟩
  exact c.exists_crossed_middle st hp w₀ hX f hf hl hweb' face hband hy hyS hR
    (fun s hs => (connectedComponentIn_eq hs).symm) subset_rfl
    (hcomp.of_isClosed_subset isClosed_closure hclR) hab hnab hsep hnadj
    (fun s hs => hplaces ⟨hclR hs.1, hs.2⟩) (z := fun i => cond i z' z)
    (fun i => by cases i; exacts [hgood hz hzS, hgood hz' hzS']) hne
    fun s hs hsS hsW => ⟨(hclR hs).1, (htwo s (hclR hs) hsS).elim (fun h => ⟨false, h⟩)
      fun h => ⟨true, h⟩⟩

end Cut

end Manifold3.Pattern

end
