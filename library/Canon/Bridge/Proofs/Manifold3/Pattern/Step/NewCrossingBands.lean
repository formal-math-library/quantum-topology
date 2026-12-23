/-
The bands at the crossing arcs of a child over a pushed pattern.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildBands
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewChildSurface
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewCrossings
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewWebFacts

/-!
# Bands at crossing arcs

In the child at a vertex the zone at the change of a crossing arc is a band between the two kept
faces and the new face at the change.  Different arcs have different new faces, faces on different
lifted surfaces are not adjacent, and two kept faces that are not adjacent have a new common
neighbour only at a crossing arc between their places.

## Main definitions and results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.nonempty_faceAt`: each child has faces.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.crossFace`: the new face of an arc.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_crossingBand`: **the band of an arc**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.mem_of_crossFace_eq`: **one arc for a face**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.not_adj_crossFace`: **faces on two surfaces**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_crossing`: **an arc between two faces**.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp) [T2Space W] [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X] [CompactSpace X']
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] (w₀ : W)
  (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)
  (v : Canon.Piece (p w₀) c.C.surfaceᶜ)

omit [CompactSpace X'] in
/-- **Each child has faces**: the surface is not empty, so each vertex has a neighbour. -/
theorem nonempty_faceAt :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    Nonempty
      ((τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse
        hideal).FaceAt v) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  set R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
  obtain ⟨x, hx⟩ : c.C.surface.Nonempty := c.witness.2.2.2.2.2.2.1
  obtain ⟨w, rfl⟩ := hp.surjective x
  obtain ⟨e, he⟩ : ∃ e, w ∈ hp.pieceSet w₀ e := ⟨_, hx, rfl⟩
  have := (c.C.adj_ends (IsSplitting.exists_nhds_loops_null hX) e).ne
  have : Nontrivial (Canon.Piece (p w₀) c.C.surfaceᶜ) := ⟨_, _, this⟩
  obtain ⟨y, hy⟩ := (st.skeleton c hp w₀ hX).isTree.connected.preconnected.exists_adj_of_nontrivial v
  obtain ⟨n, hn⟩ := R.exists_newEdge hy
  exact ⟨⟨.inr n, congrArg Prod.fst hn⟩⟩

/-- The new face at the change of the crossing arc of a point. -/
def crossFace (z : W) :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    (τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse
      hideal).FaceAt v :=
  letI := vertexAction c.C hp w₀ st.deck
  letI := lineAction c st.deck
  let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
  @Classical.epsilon (R.FaceAt v)
    (nonempty_faceAt hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v) fun a =>
      ∃ x, P.IsCrossChange hrim hrv hbd hX x z ∧
        R.base a.1 = .inr ((liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x))

omit [CompactSpace X] [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
include hrim hrv hbd hX in
/-- The point of the change is in the regions of the arc. -/
theorem crossChange_mem_region {x : (liftedRegion τ S hb).fineRegion.Pos × Bool} {z : W}
    (hx : P.IsCrossChange hrim hrv hbd hX x z) (hS : p z ∈ c.C.surface)
    (hpat : p z ∉ m.patterned) (hzc : p z ∈ m.cusp) :
    z ∈ P.crossBand hrim hrv hbd hX x ∧
      closure (P.crossBand hrim hrv hbd hX x) ⊆ connectedComponentIn (p ⁻¹' c.C.surface) z ∧
      (z ∈ c.C.region hp w₀ v ↔
        P.drawing.point ((liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x)) ∈
          c.C.region hp w₀ v) := by
  obtain ⟨⟨hpre, hTS, -, -⟩, ⟨-, hq⟩, ⟨hZT, -⟩, -, -⟩ := P.crossBand_spec hrim hrv hbd hX hx
  have hns : p z ∉ m.sides := fun h => by
    obtain ⟨u, hu⟩ := st.exists_side z h
    exact hpat (st.place_subset u (hu ▸ mem_connectedComponentIn h))
  have hzT : z ∈ P.crossBand hrim hrv hbd hX x :=
    hZT ⟨mem_connectedComponentIn (F := p ⁻¹' (c.C.surface ∩ m.cusp)) ⟨hS, hzc⟩, hns⟩
  have hclS : closure (P.crossBand hrim hrv hbd hX x) ⊆ p ⁻¹' c.C.surface :=
    closure_minimal (hTS.trans (connectedComponentIn_subset _ _))
      (c.C.isCompact.isClosed.preimage hp.isCoveringMap.continuous)
  refine ⟨hzT, hpre.closure.subset_connectedComponentIn (subset_closure hzT) hclS,
    fun h => ?_, fun h => ?_⟩
  · exact c.subset_region_of_surface hp w₀ hpre.closure hclS (subset_closure hzT) h hq
  · exact c.subset_region_of_surface hp w₀ hpre.closure hclS hq h (subset_closure hzT)

omit [CompactSpace X'] in
/-- The face of the arc of a crossing point in the region of the vertex. -/
theorem crossFace_spec :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ z ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z → p z ∈ m.cusp ∧
      ∃ x, P.IsCrossChange hrim hrv hbd hX x z ∧
        R.base (P.crossFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v z).1 =
          .inr ((liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x)) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R z hzv hz
  have hzc : p z ∈ m.cusp := by
    by_contra h
    exact hz.2.2 (by
      rw [connectedComponentIn_eq_empty (F := p ⁻¹' (c.C.surface ∩ m.cusp)) fun h' => h h'.2]
      exact empty_disjoint _)
  refine ⟨hzc, ?_⟩
  obtain ⟨x, hx⟩ := P.exists_crossChange hrim hrv hbd hX hz
  obtain ⟨n, hn, hv⟩ := P.exists_faceAt hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse
    hideal ((P.crossChange_mem_region hrim hrv hbd w₀ hX v hx hz.1 hz.2.1 hzc).2.2.1 hzv)
  exact Classical.epsilon_spec (p := fun a : R.FaceAt v =>
    ∃ x, P.IsCrossChange hrim hrv hbd hX x z ∧
      R.base a.1 = .inr ((liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x)))
    ⟨⟨.inr n, hv⟩, x, hx, by show Sum.map Sum.inr id n.1 = _; rw [hn]; rfl⟩

/-- **The band of a crossing arc.** -/
theorem exists_crossingBand :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let f := c.keptAt st hp w₀ R (fun _ _ => Iff.rfl) v
    ∀ z ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z →
      ∀ a b : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}, a ≠ b →
        (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place a.1).Nonempty →
        (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place b.1).Nonempty →
        ∃ B : CrossingBand c st hp w₀ z a b (R.graphAt v)
            (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
            (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) f,
          B.face =
            P.crossFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v z := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link f z hzv hz a b hab ha hb'
  obtain ⟨hzc, x, hx, hface⟩ :=
    P.crossFace_spec hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v z hzv hz
  set n := P.crossFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v z
  set lab := τ.rimLabel S hb hrim hrv hp hbd hX
  set q := τ.fineNext S hb x
  obtain ⟨hzT, hTz, -⟩ := P.crossChange_mem_region hrim hrv hbd w₀ hX v hx hz.1 hz.2.1 hzc
  obtain ⟨⟨hpre, -, hK, hfr⟩, ⟨hrung, hpt⟩, ⟨hZT, hrimT⟩, hoff, hopen⟩ :=
    P.crossBand_spec hrim hrv hbd hX hx
  set T := P.crossBand hrim hrv hbd hX x
  obtain ⟨u, u', hu, hu', -, hlo, hhi, hgap, -⟩ :=
    P.change_bottom hrim hrv hbd hX (z := x) (hx.ne P)
  obtain ⟨w, w', hw, hw', -, hnD, hJ⟩ := hx
  obtain rfl : w = u := Sum.inl_injective (hw.symm.trans hu)
  obtain rfl : w' = u' := Sum.inl_injective (hw'.symm.trans hu')
  -- the two kept faces are those of the change
  have hends : ∀ d, (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place d).Nonempty →
      d = w ∨ d = w' := by
    rintro d ⟨s, hs, hsd⟩
    obtain ⟨r, hr, rfl⟩ := hJ.subset hs
    have eq : ∀ {e t}, t ∈ st.place d → t ∈ st.place e → d = e := fun h h' =>
      by_contra fun e => (st.disjoint_place _ _ e).notMem_of_mem_left h h'
    rcases hr.1.eq_or_lt with rfl | h₁
    · exact .inl (eq hsd hlo)
    rcases hr.2.eq_or_lt with rfl | h₂
    · exact .inr (eq hsd hhi)
    exact absurd (.inl (mem_iUnion.2 ⟨d, hsd⟩)) (hgap r ⟨h₁, h₂⟩)
  have hset : ({w, w'} : Set F) = {a.1, b.1} := by
    have hne : a.1 ≠ b.1 := fun e => hab (Subtype.ext e)
    rcases hends _ ha with e | e <;> rcases hends _ hb' with e' | e' <;> rw [e, e'] at hne ⊢
    exacts [absurd rfl hne, pair_comm _ _, absurd rfl hne]
  have hnab : ¬ D.Adj a.1 b.1 := fun h => by
    rcases pair_eq_pair_iff.1 hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hnD h, hnD h.symm]
  obtain ⟨ha', hb''⟩ : (a.1 = w ∨ a.1 = w') ∧ (b.1 = w ∨ b.1 = w') := ⟨hends _ ha, hends _ hb'⟩
  -- the rungs are the links at the new face
  have hlink : ∀ d : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}, d.1 = w ∨ d.1 = w' →
      (R.graphAt v).Adj (f d) n ∧
        st.childLink link (f d).1 n.1 = P.rung lab (.inl d.1) q ∧
        P.rung lab (.inl d.1) q ⊆ closure T := by
    intro d hd
    have hr : n.1.isRight :=
      isRight_of_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hface
    refine ⟨R.childAdj_iff_model.2 ⟨(f d).2.trans n.2.symm, ?_⟩, ?_, ?_⟩
    · rw [hface]
      show R.TouchAt (.inl d.1) _
      refine ⟨x, rfl, ?_⟩
      rcases hd with e | e <;> rw [e]
      exacts [.inl hu.symm, .inr hu'.symm]
    · rw [P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
        _ _ (.inr hr), hface]
      exact P.linkAt_rim lab (.inl d.1) q
    · refine subset_trans ?_ hrung
      rcases hd with e | e <;> rw [e]
      · rw [hu]; exact subset_union_left
      · rw [hu']; exact subset_union_right
  have hTv : closure T ⊆ c.C.region hp w₀ v :=
    hTz.trans (c.surface_component_subset_region hp w₀ hz.1 hzv)
  have hcl := c.closure_preimage_region hp w₀ hX (v := v) (P := T) (subset_closure.trans hTv)
  have hlift : ∀ t ∈ closure T, ∃ y : c.LiftedPiece hp w₀ v, y.1.1.2 = t := fun t ht =>
    let e := c.splitting.regionHomeomorph hp w₀ c.isManifold
      (IsSplitting.exists_nhds_loops_null hX) v
    ⟨e.symm ⟨t, hTv ht⟩, (congrArg Subtype.val (e.apply_symm_apply ⟨t, hTv ht⟩) :)⟩
  have hweb : ∀ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ T → y ∉ web (R.graphAt v)
      (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ := by
    rintro y hy (h | h)
    · obtain ⟨d, -, hd⟩ := mem_iUnion₂.1 h
      have hd' : y.1.1.2 ∈ st.childPlace place d.1 := hd
      rw [P.childPlace_newPlace] at hd'
      exact (hoff _ hy).1 _ hd'
    simp only [mem_iUnion] at h
    obtain ⟨d, -, e, -, hde, hl⟩ := h
    by_cases hr : d.1.isRight ∨ e.1.isRight
    · exact (hoff _ hy).2.1 _ _
        (surfaceAdj_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal d.1 e.1
          hde hr)
        (P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal d.1 e.1
          hr ▸ hl)
    · obtain ⟨k | k, _⟩ := d <;> [skip; simp at hr]
      obtain ⟨k' | k', _⟩ := e <;> [skip; simp at hr]
      exact (hoff _ hy).2.2 _ _ (R.newFaces.childAdj_inl_inl.1 hde).2 hl
  refine ⟨{
    face := n
    set := {y | y.1.1.2 ∈ T}
    set_subset := fun y hy =>
      ⟨connectedComponentIn_subset (p ⁻¹' c.C.surface) z (hTz (subset_closure hy)), hweb y hy⟩
    isPreconnected := c.isPreconnected_preimage_region hp w₀ hX hpre (subset_closure.trans hTv)
    arc_subset := fun y hy => hZT hy
    rim_subset := fun y hy hyb => hrimT _ hy hyb
    isOpen := fun y hy => ?_
    isCompact_closure := ?_
    frontier_subset := ?_
    meets_place := ?_
    adj_left := (hlink a ha').1
    adj_right := (hlink b hb'').1
    link_subset := ?_
    face_ne := fun d e => by
      exact Sum.inl_ne_inr ((congrArg (fun a : R.FaceAt v => R.base a.1) e).trans hface)
    eq_of_adj := fun d hd => ?_ }, rfl⟩
  · -- open over the surface off the web
    have hc : Continuous fun y : c.LiftedPiece hp w₀ v => y.1.1.2 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (hopen _ hy)] with y' hy' hS' hW'
    by_contra hn
    refine hW' (.inr ?_)
    rcases hfr ⟨hy' hS', hn⟩ with h | h
    all_goals
      obtain ⟨d, hd, he⟩ : ∃ d : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)},
          (d.1 = w ∨ d.1 = w') ∧ y'.1.1.2 ∈ P.rung lab (.inl d.1) q := by
        first
          | (rw [hu] at h
             rcases pair_eq_pair_iff.1 hset with ⟨e, -⟩ | ⟨e, -⟩
             exacts [⟨a, .inl e.symm, e ▸ h⟩, ⟨b, .inl e.symm, e ▸ h⟩])
          | (rw [hu'] at h
             rcases pair_eq_pair_iff.1 hset with ⟨-, e⟩ | ⟨-, e⟩
             exacts [⟨b, .inr e.symm, e ▸ h⟩, ⟨a, .inr e.symm, e ▸ h⟩])
      refine mem_iUnion₂.2 ⟨f d, mem_univ _, mem_iUnion₂.2 ⟨n, mem_univ _,
        mem_iUnion.2 ⟨(hlink d hd).1, ?_⟩⟩⟩
      show y'.1.1.2 ∈ st.childLink link (f d).1 n.1
      rw [(hlink d hd).2.1]
      exact he
  · rw [hcl]
    exact c.isCompact_preimage_region hp w₀ hX hK
  · rw [hcl]
    rintro y ⟨hy, hn⟩
    obtain ⟨d, hdm, hd, he⟩ : ∃ d : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)},
        (f d = f a ∨ f d = f b) ∧ (d.1 = w ∨ d.1 = w') ∧
          y.1.1.2 ∈ P.rung lab (.inl d.1) q := by
      rcases hfr ⟨hy, hn⟩ with h | h
      · rw [hu] at h
        rcases pair_eq_pair_iff.1 hset with ⟨e, -⟩ | ⟨e, -⟩
        exacts [⟨a, .inl rfl, .inl e.symm, e ▸ h⟩, ⟨b, .inr rfl, .inl e.symm, e ▸ h⟩]
      · rw [hu'] at h
        rcases pair_eq_pair_iff.1 hset with ⟨-, e⟩ | ⟨-, e⟩
        exacts [⟨b, .inr rfl, .inr e.symm, e ▸ h⟩, ⟨a, .inl rfl, .inr e.symm, e ▸ h⟩]
    refine .inr (mem_iUnion₂.2 ⟨f d, ?_, mem_iUnion₂.2 ⟨n, by simp,
      mem_iUnion.2 ⟨(hlink d hd).1, ?_⟩⟩⟩)
    · rcases hdm with e | e <;> simp [e]
    · show y.1.1.2 ∈ st.childLink link (f d).1 n.1
      rw [(hlink d hd).2.1]
      exact he
  · rw [hcl]
    intro d hd
    obtain ⟨t, ht, htd⟩ : ∃ t ∈ closure T, t ∈ st.childPlace place d.1 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hd
      have hfoot : ∀ d, d.1 = w ∨ d.1 = w' →
          ∃ t ∈ closure T, t ∈ st.childPlace place (f d).1 := fun d hd =>
        ⟨P.rungPoint lab (.inl d.1) q 0, (hlink d hd).2.2 (by
            rw [P.rung_eq]; exact mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩),
          P.rungPoint_zero_mem hrim hrv hbd hX (t := .inl d.1) ⟨x, rfl, hd.imp
            (fun e => (congrArg Sum.inl e).trans hu.symm)
            fun e => (congrArg Sum.inl e).trans hu'.symm⟩⟩
      rcases hd with rfl | rfl | rfl
      · exact hfoot a ha'
      · exact hfoot b hb''
      · exact ⟨_, hpt, by rw [P.childPlace_newPlace, hface]; exact mem_singleton _⟩
    obtain ⟨y, rfl⟩ := hlift t ht
    exact ⟨y, ht, htd⟩
  · rw [hcl]
    intro d hd d' hd' hdd y hy
    simp only [mem_insert_iff, mem_singleton_iff] at hd hd'
    have key : ∀ e : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}, (e = a ∨ e = b) →
        st.childLink link (f e).1 n.1 ⊆ closure T ∧ st.childLink link n.1 (f e).1 ⊆ closure T := by
      intro e he
      have hd : e.1 = w ∨ e.1 = w' := by rcases he with rfl | rfl <;> assumption
      have h1 : st.childLink link (f e).1 n.1 ⊆ closure T := (hlink e hd).2.1 ▸ (hlink e hd).2.2
      refine ⟨h1, ?_⟩
      have hr : n.1.isRight :=
        isRight_of_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hface
      refine subset_trans (subset_of_eq ?_) h1
      rw [P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
        _ _ (.inl hr), P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse
        hideal _ _ (.inr hr)]
      exact P.linkAt_comm lab _ _
    have nab : ¬ (R.graphAt v).Adj (f a) (f b) := fun h => hnab (f.map_adj_iff.1 h)
    rcases hd with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl
    exacts [absurd rfl hdd.ne, absurd hdd nab, (key a (.inl rfl)).1 hy,
      absurd hdd.symm nab, absurd rfl hdd.ne, (key b (.inr rfl)).1 hy,
      (key a (.inl rfl)).2 hy, (key b (.inr rfl)).2 hy, absurd rfl hdd.ne]
  · have ht := (R.childAdj_iff_model.1 hd).2
    rw [hface] at ht
    rcases (touches_apply_iff (fineBoundary_injective _)).1
      (show R.TouchAt (.inl d.1) _ from ht) with e | e
    · have e' : d.1 = w := Sum.inl_injective (e.trans hu)
      rcases pair_eq_pair_iff.1 hset with ⟨h, -⟩ | ⟨h, -⟩
      exacts [.inl (Subtype.ext (e'.trans h)), .inr (Subtype.ext (e'.trans h))]
    · have e' : d.1 = w' := Sum.inl_injective (e.trans hu')
      rcases pair_eq_pair_iff.1 hset with ⟨-, h⟩ | ⟨-, h⟩
      exacts [.inr (Subtype.ext (e'.trans h)), .inl (Subtype.ext (e'.trans h))]

omit [CompactSpace X'] in
/-- **One arc for a face.** -/
theorem mem_of_crossFace_eq :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let face := P.crossFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v
    ∀ z ∈ c.C.region hp w₀ v, ∀ z' ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z →
      c.IsCrossingPoint p z' → face z = face z' →
        z' ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro face z hzv z' hzv' hz hz' e
  obtain ⟨-, x, hx, hb₁⟩ :=
    P.crossFace_spec hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v z hzv hz
  obtain ⟨hc', x', hx', hb₂⟩ :=
    P.crossFace_spec hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v z' hzv' hz'
  simp only [face] at e
  rw [e, hb₂] at hb₁
  obtain rfl := (τ.fineNext S hb).injective (fineBoundary_injective _ (Sum.inr_injective hb₁))
  obtain ⟨_, _, -, -, -, -, h₁⟩ := hx
  obtain ⟨_, _, -, -, -, -, h₂⟩ := hx'
  rw [h₁, ← h₂]
  exact mem_connectedComponentIn (F := p ⁻¹' (c.C.surface ∩ m.cusp)) ⟨hz'.1, hc'⟩

omit [CompactSpace X'] in
/-- **New faces of arcs on two lifted surfaces are not adjacent.** -/
theorem not_adj_crossFace :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let face := P.crossFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v
    ∀ z ∈ c.C.region hp w₀ v, ∀ z' ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z →
      c.IsCrossingPoint p z' → z' ∉ connectedComponentIn (p ⁻¹' c.C.surface) z →
        ¬ (R.graphAt v).Adj (face z) (face z') := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R face z hzv z' hzv' hz hz' hn hadj
  obtain ⟨hc₁, x, hx, hb₁⟩ :=
    P.crossFace_spec hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v z hzv hz
  obtain ⟨hc₂, x', hx', hb₂⟩ :=
    P.crossFace_spec hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal v z' hzv' hz'
  have h := (R.childAdj_iff_model.1 hadj).2
  rw [hb₁, hb₂] at h
  have hfine := SimpleGraph.deleteEdges_le _ (show R.faceGraph.Adj _ _ from h)
  have at_ : ∀ {x z}, P.IsCrossChange hrim hrv hbd hX x z → c.IsCrossingPoint p z →
      p z ∈ m.cusp → P.drawing.point ((liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x)) ∈
        connectedComponentIn (p ⁻¹' c.C.surface) z := fun h hz hc =>
    (P.crossChange_mem_region hrim hrv hbd w₀ hX v h hz.1 hz.2.1 hc).2.1
      (P.crossBand_spec hrim hrv hbd hX h).2.1.2
  set q := (liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x)
  set q' := (liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x')
  have hcell : P.drawing.point q' ∈ connectedComponentIn (p ⁻¹' c.C.surface) (P.drawing.point q) :=
    ((convex_weights _).isPreconnected.image _
      (P.drawing.continuousOn _ (.inl (pair_mem_cliques hfine)))).subset_connectedComponentIn
      (P.point_mem_cell q (Finset.mem_insert_self _ _))
      ((subset_iUnion (fun _ => P.drawing.cell {q, q'}) hfine).trans
        (P.linkAt_subset_surface (τ.rimLabel S hb hrim hrv hp hbd hX) (.inr q) (.inr q')))
      (P.point_mem_cell q' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  refine hn ?_
  rw [connectedComponentIn_eq (at_ hx hz hc₁), connectedComponentIn_eq hcell,
    ← connectedComponentIn_eq (at_ hx' hz' hc₂)]
  exact mem_connectedComponentIn (F := p ⁻¹' c.C.surface) hz'.1

omit [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
include P in
/-- **Two kept faces with a new common neighbour that are not adjacent are joined by an arc.** -/
theorem exists_crossing :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let f := c.keptAt st hp w₀ R (fun _ _ => Iff.rfl) v
    ∀ a b : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}, ∀ n, a ≠ b → ¬ D.Adj a.1 b.1 →
      n ∉ range f → (R.graphAt v).Adj (f a) n → (R.graphAt v).Adj (f b) n →
      ∃ z ∈ c.C.region hp w₀ v, c.IsCrossingPoint p z ∧
        (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place a.1).Nonempty ∧
        (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place b.1).Nonempty := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R f a b n hab hnab hn hna hnb
  obtain ⟨k | n', hnv⟩ := n
  · exact absurd ⟨⟨k.1.2, (show k.1.1 = v from hnv) ▸ k.2⟩, Subtype.ext (congrArg Sum.inl
      (Subtype.ext (Prod.ext (show k.1.1 = v from hnv).symm rfl)))⟩ hn
  have h₁ := (R.childAdj_iff_model.1 hna).2
  have h₂ := (R.childAdj_iff_model.1 hnb).2
  obtain ⟨l | q, s⟩ := n'
  · exact absurd (show false = true from h₁) Bool.false_ne_true
  obtain ⟨x, hq, ha⟩ := (show R.TouchAt (.inl a.1) q from h₁)
  obtain ⟨x', hq', hb'⟩ := (show R.TouchAt (.inl b.1) q from h₂)
  have hxx : x' = x := (τ.fineNext S hb).injective (fineBoundary_injective _ (hq'.trans hq.symm))
  rw [hxx] at hb'
  have hne : τ.fineLabel S hb hrim hrv hp hbd hX x ≠
      τ.fineLabel S hb hrim hrv hp hbd hX (τ.fineNext S hb x) := fun e => by
    refine hab (Subtype.ext ?_)
    rcases ha with ha | ha <;> rcases hb' with hb' | hb' <;>
      first
        | exact Sum.inl_injective (ha.trans hb'.symm)
        | exact Sum.inl_injective (ha.trans (e.trans hb'.symm))
        | exact Sum.inl_injective (ha.trans (e.symm.trans hb'.symm))
  obtain ⟨u, u', hu, hu', huu, hlo, hhi, -, hcase⟩ := P.change_bottom hrim hrv hbd hX hne
  have hset : ∀ {d : F}, d = a.1 ∨ d = b.1 → d = u ∨ d = u' := by
    rintro d (rfl | rfl)
    · exact ha.imp (fun e => Sum.inl_injective (e.trans hu))
        fun e => Sum.inl_injective (e.trans hu')
    · exact hb'.imp (fun e => Sum.inl_injective (e.trans hu))
        fun e => Sum.inl_injective (e.trans hu')
  rcases hcase with ⟨hadj, -⟩ | ⟨-, hbot⟩
  · refine absurd ?_ hnab
    rcases hset (.inl rfl) with e | e <;> rcases hset (.inr rfl) with e' | e' <;> rw [e, e']
    exacts [absurd (Subtype.ext (e.trans e'.symm)) hab, hadj, hadj.symm,
      absurd (Subtype.ext (e.trans e'.symm)) hab]
  set C := P.changeFoot x
  have hlt : -(P.back C : ℝ) < 1 := by linarith [(Nat.cast_nonneg (P.back C) : (0 : ℝ) ≤ _)]
  obtain ⟨r, hr⟩ := nonempty_Ioo.2 hlt
  obtain ⟨hpat, hcusp, hJ, hside, -⟩ := hbot r hr
  set z := P.bottom C r
  have hzS : p z ∈ c.C.surface := (P.bottom_mem_rim hrim hrv hbd C r).1
  have hends : ∀ {d : F}, d = u ∨ d = u' →
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place d).Nonempty := by
    rintro d (rfl | rfl) <;> rw [hJ]
    exacts [⟨_, mem_image_of_mem _ (left_mem_Icc.2 hlt.le), hlo⟩,
      ⟨_, mem_image_of_mem _ (right_mem_Icc.2 hlt.le), hhi⟩]
  have hchange : P.IsCrossChange hrim hrv hbd hX x z :=
    ⟨u, u', hu, hu', huu, fun h => by
      rcases hset (.inl rfl) with e | e <;> rcases hset (.inr rfl) with e' | e'
      all_goals first
        | exact hab (Subtype.ext (e.trans e'.symm))
        | exact hnab (e ▸ e' ▸ h)
        | exact hnab (e ▸ e' ▸ h.symm), hJ⟩
  refine ⟨z, (P.crossChange_mem_region hrim hrv hbd w₀ hX v hchange hzS hpat hcusp).2.2.2 ?_,
    ⟨hzS, hpat, not_disjoint_iff.2 ⟨_, hJ.symm.subset (mem_image_of_mem _
      (left_mem_Icc.2 hlt.le)), hside⟩⟩, hends (hset (.inl rfl)), hends (hset (.inr rfl))⟩
  obtain ⟨e, he, hedge⟩ := P.place_subset hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse
    hideal ((.inr q, s) : R.New)
  refine c.C.pieceSet_subset_region hp w₀ ?_ (he (congrArg P.drawing.point hq :))
  rcases hedge with h | h <;> rw [← hnv]
  exacts [.inl (congrArg Prod.fst h).symm, .inr (congrArg Prod.fst h).symm]

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
