/-
The first properties of the places and links of the new faces over a pushed pattern.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Crossing
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceArcs
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.PushedBand
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Symmetry
import Canon.Lemmas.Manifold3.Pattern.CutRegionSymmetry

/-!
# Places and links of the new faces: symmetry and surfaces

The pushed pattern, the band and the labels move with the group, so the places and links of the
new faces do.  A face of the pattern is a point and a line a whole lifted new side, each on the
lifted surface of its edge, and a line is adjacent to faces of the pattern only, so of two adjacent
faces one is a point.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.drawing_map_smul`: the pushed pattern moves.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.place_smul`,
  `Manifold3.Pattern.Cut.Triangulation.Pushed.link_smul`: places and links move.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.place_subset`: **places are on their surfaces**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_side`: every lifted new side is a place.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.adj_point`: one of two neighbours is a point.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X}

/-- **A lifted new side is a component over the old and new sides.** -/
theorem Cut.connectedComponentIn_newSides [T2Space X] (c : Cut m m')
    (hp : Canon.IsUniversalCover p) (hX : IsTopologicalManifold 3 X) {w : W}
    (hw : p w ∈ c.newSides) :
    connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w =
      connectedComponentIn (p ⁻¹' c.newSides) w := by
  rw [preimage_union, union_comm]
  refine connectedComponentIn_union_of_disjoint
    ((c.isClosed_newSides hX hp).preimage hp.isCoveringMap.continuous)
    (c.isClosed_sides.preimage hp.isCoveringMap.continuous) (Disjoint.preimage p ?_) hw
  exact disjoint_left.2 fun x hx => hx.2.notMem_of_mem_left (mem_connectedComponentIn hx.1)

variable {G F : Type} [Group G] [DecidableEq G] [MulAction G F] {D : SimpleGraph F} {c : Cut m m'}
  {st : Stage m p G D}

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp)

omit [DecidableEq G] in
/-- The marks of the corners move with the group. -/
theorem smul_mem_marks_iff (g : G) {z : W} :
    st.deck g • z ∈ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides ↔
      z ∈ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides := by
  refine or_congr ?_ (by rw [mem_preimage, mem_preimage,
    show p (st.deck g • z) = p z from (st.deck g).2 z])
  simp only [mem_iUnion]
  refine ⟨fun ⟨u, hu⟩ => ⟨g⁻¹ • u, ?_⟩, fun ⟨u, hu⟩ => ⟨g • u, ?_⟩⟩
  · rw [st.place_smul, map_inv]
    exact mem_inv_smul_set_iff.2 hu
  · rw [st.place_smul]
    exact smul_mem_smul_set hu

/-- Going back is invariant. -/
theorem back_act (g : G) (x : P.Corner) : P.back (P.act g x) = P.back x := by
  simp only [back]
  refine congrArg sInf (Set.ext fun k => ?_)
  rw [mem_ofPred_eq, mem_ofPred_eq, P.chart_act g x _ ⟨le_rfl, zero_le_one⟩]
  exact smul_mem_marks_iff g

variable [T2Space W]

/-- **The pushed pattern moves with the group.** -/
theorem drawing_map_smul (g : G) {x : (liftedRegion τ S hb).Face → ℝ}
    (hx : x ∈ body (cliques (liftedRegion τ S hb).fineRegion.graph)) :
    P.drawing.map (x ∘ ((liftedRegion τ S hb).faceHom g).toEquiv.symm) =
      st.deck g • P.drawing.map x := by
  let R := liftedRegion τ S hb
  have h₀ : ∀ y ∈ body R.faces, (S.drawing hp).map (y ∘ (R.act g).symm) =
      st.deck g • (S.drawing hp).map y := fun y hy => by
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    exact S.drawing_translate hp g ht hyt
  have h₁ := fun y hy =>
    (S.drawing hp).subdivide_map_comp_symm (R.act g) (R.subdivide.act g) (fun _ => rfl) h₀ (x := y)
      hy
  have h₂ := fun y hy => (S.drawing hp).subdivide.subdivide_map_comp_symm (R.subdivide.act g)
    (R.subdivide.subdivide.act g) (fun _ => rfl) h₁ (x := y) hy
  have h₃ := (S.drawing hp).subdivide.subdivide.subdivide_map_comp_symm
    (R.subdivide.subdivide.act g) (R.faceHom g).toEquiv (fun _ => rfl) h₂ (x := x) hx
  show P.base.pushMap P.collar ((fineDrawing τ S hb hp).map _) =
    _ • P.base.pushMap P.collar ((fineDrawing τ S hb hp).map x)
  rw [show (fineDrawing τ S hb hp).map (x ∘ (R.faceHom g).toEquiv.symm) =
    st.deck g • (fineDrawing τ S hb hp).map x from h₃]
  exact P.push_smul g _ (support_fineDrawing_subset (mem_image_of_mem _ hx))

/-- The pushed points move with the group. -/
theorem point_smul (g : G) (q : (liftedRegion τ S hb).Face) :
    P.drawing.point ((liftedRegion τ S hb).faceHom g q) = st.deck g • P.drawing.point q := by
  rw [Drawing.point, Drawing.point,
    ← P.drawing_map_smul g (weights_subset_body (.inr (Finset.card_singleton q))
      (FinePattern.single_mem_weights (Finset.mem_singleton_self q))),
    FinePattern.single_comp_symm]
  rfl

/-- The pushed edges move with the group. -/
theorem cell_smul (g : G) {q q' : (liftedRegion τ S hb).Face}
    (h : (liftedRegion τ S hb).fineRegion.graph.Adj q q') :
    P.drawing.cell {(liftedRegion τ S hb).faceHom g q, (liftedRegion τ S hb).faceHom g q'} =
      st.deck g • P.drawing.cell {q, q'} := by
  refine ((P.drawing.image_cell_of_map_comp_symm ((liftedRegion τ S hb).faceHom g).toEquiv
    (fun x hx => P.drawing_map_smul g hx) (.inl (pair_mem_cliques h))).trans ?_).symm
  rw [Finset.image_insert, Finset.image_singleton]
  rfl

/-- **Times are invariant.** -/
theorem height_actDouble (g : G) (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    P.height ((liftedRegion τ S hb).fineRegion.actDouble g x) = P.height x := by
  let R := liftedRegion τ S hb
  have hmem : ∀ z, P.height z ∈ Ico (0 : ℝ) 1 := fun z =>
    ⟨(P.time_mem _).1.trans (P.height_mem z).1, (P.height_lt_stop z).trans_le (P.stop_le_one _)⟩
  have h := P.point_faceBoundary (R.fineRegion.actDouble g x)
  rw [show R.faceBoundary (R.fineRegion.actDouble g x) = R.faceHom g (R.faceBoundary x) from
      R.subdivide.subdivide.subdivide.bd_actPos g x, P.point_smul, P.point_faceBoundary,
    show coarse (R.fineRegion.actDouble g x) = (g * (coarse x).1, (coarse x).2) from rfl,
    P.foot_mul, chart, chart, ← P.chart_act g _ _ ⟨zero_le_one, le_rfl⟩] at h
  exact ((P.eq_of_chart_eq (hmem x) ⟨zero_le_one, le_rfl⟩ (hmem _) ⟨zero_le_one, le_rfl⟩
    h).2.1).symm

variable {label : G × Pos → F ⊕ NewSideLine c p}

/-- **Rungs move with the group**, as the labels do. -/
theorem rung_smul
    (hlabel : letI := lineAction c st.deck
      ∀ (g : G) (y : G × Pos), label (g * y.1, y.2) = Sum.map (g • ·) (g • ·) (label y))
    (g : G) (t : F ⊕ NewSideLine c p) (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) :
    letI := lineAction c st.deck
    P.rung label (Sum.map (g • ·) (g • ·) t) ((liftedRegion τ S hb).fineRegion.actDouble g x) =
      st.deck g • P.rung label t x := by
  let := lineAction c st.deck
  have hc : coarse ((liftedRegion τ S hb).fineRegion.actDouble g x) =
      (g * (coarse x).1, (coarse x).2) := rfl
  have hlow : P.lowEnd label (Sum.map (g • ·) (g • ·) t)
      ((liftedRegion τ S hb).fineRegion.actDouble g x) = P.lowEnd label t x := by
    classical
    rw [lowEnd, lowEnd, hc, hlabel, P.foot_mul, P.back_act]
    exact if_congr ⟨fun h => (MulAction.injective g).sumMap (MulAction.injective g) h,
      congrArg _⟩ rfl rfl
  rw [rung, rung, hc, P.foot_mul, hlow, P.height_actDouble, ← Set.image_smul]
  simp only [image_image]
  exact image_congr fun s hs => P.chart_act g _ _ hs

/-- The links on one side move with the group. -/
theorem linkAt_smul
    (hlabel : letI := lineAction c st.deck
      ∀ (g : G) (y : G × Pos), label (g * y.1, y.2) = Sum.map (g • ·) (g • ·) (label y))
    (g : G) (a d : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face) :
    letI := lineAction c st.deck
    P.linkAt label (Sum.map (Sum.map (g • ·) (g • ·)) ((liftedRegion τ S hb).faceHom g) a)
        (Sum.map (Sum.map (g • ·) (g • ·)) ((liftedRegion τ S hb).faceHom g) d) =
      st.deck g • P.linkAt label a d := by
  let := lineAction c st.deck
  let R := liftedRegion τ S hb
  have hbd : ∀ z, R.faceBoundary (R.fineRegion.actDouble g z) = R.faceHom g (R.faceBoundary z) :=
    fun z => R.subdivide.subdivide.subdivide.bd_actPos g z
  have side : ∀ (t : F ⊕ NewSideLine c p) (q : R.Face),
      (⋃ x ∈ {x | R.faceBoundary x = R.faceHom g q}, P.rung label (Sum.map (g • ·) (g • ·) t) x) =
        st.deck g • ⋃ x ∈ {x | R.faceBoundary x = q}, P.rung label t x := fun t q => by
    simp only [smul_set_iUnion₂]
    refine ((R.fineRegion.actDouble g).surjective.iUnion_comp _).symm.trans
      (iUnion_congr fun x => iUnion_congr_Prop ?_ fun _ => P.rung_smul hlabel g t x)
    rw [mem_ofPred_eq, mem_ofPred_eq, hbd]
    exact (R.faceHom g).injective.eq_iff
  rcases a with t | q <;> rcases d with t' | q'
  · exact (smul_set_empty).symm
  · exact side t q'
  · exact side t' q
  · show (⋃ _ : R.fineRegion.graph.Adj (R.faceHom g q) (R.faceHom g q'),
        P.drawing.cell {R.faceHom g q, R.faceHom g q'}) =
      st.deck g • ⋃ _ : R.fineRegion.graph.Adj q q', P.drawing.cell {q, q'}
    by_cases h : R.fineRegion.graph.Adj q q'
    · classical
      rw [iUnion_eq_if, iUnion_eq_if, if_pos h, if_pos ((R.faceHom g).map_rel_iff.2 h),
        P.cell_smul g h]
    · classical
      rw [iUnion_eq_if, iUnion_eq_if, if_neg h,
        if_neg fun h' => h ((R.faceHom g).map_rel_iff.1 h'), smul_set_empty]

variable [Fintype Pos]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) [T2Space X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X] (w₀ : W)
  (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)

/-- **Places move with the group.** -/
theorem place_smul :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ (g : G) (n : R.New),
      P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal (g • n) =
        st.deck g • P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
          n := by
  rintro R g ⟨l | q, s⟩
  · rfl
  · show {P.drawing.point ((liftedRegion τ S hb).faceHom g q)} = st.deck g • {P.drawing.point q}
    exact (congrArg ({·}) (P.point_smul g q)).trans (smul_set_singleton (a := st.deck g)).symm

/-- A place is a point or a lifted new side. -/
theorem place_cases :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ n : R.New,
      (∃ w, P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal n = {w}) ∨
        ∃ w ∈ p ⁻¹' c.newSides,
          P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal n =
            connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w := by
  rintro R ⟨⟨l, w, hw, rfl⟩ | q, s⟩
  · exact .inr ⟨w, hw, (c.connectedComponentIn_newSides hp hX hw).symm⟩
  · exact .inl ⟨_, rfl⟩

/-- **A place is on the lifted surface of its edge.** -/
theorem exists_surface (a : NewSideLine c p ⊕ (liftedRegion τ S hb).Face) :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    ∃ e : Canon.Piece (p w₀) c.C.surface, P.placeAt a ⊆ hp.pieceSet w₀ e ∧
      (τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse
        hideal).surfaceLevel a = (c.C.minus e, c.C.plus e) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  set R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
  rcases a with l | q
  · set Q := τ.liftedRim S hb hrim hrv hp hbd
    obtain ⟨hy, hl⟩ := Q.label_eq_inr hp hX hbd (R.exists_line l).choose_spec
    refine ⟨Q.piece hp w₀ (R.exists_line l).choose, ?_, rfl⟩
    show l.1 ⊆ _
    rw [← hl]
    exact c.C.subset_pieceSet_of_isPreconnected hp w₀ isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans fun z hz => hz.1.1)
      ⟨_, mem_connectedComponentIn hy, Q.pt_mem_pieceSet hp w₀ _⟩
  · obtain ⟨e, he, hlev⟩ := P.point_drawing_mem w₀ q
    exact ⟨e, singleton_subset_iff.2 he, hlev⟩

/-- **A place is on the lifted surface of the edge of its face.** -/
theorem place_subset :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ n : R.New, ∃ e : Canon.Piece (p w₀) c.C.surface,
      P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal n ⊆
          hp.pieceSet w₀ e ∧
        (R.newEdge n = (c.C.minus e, c.C.plus e) ∨ R.newEdge n = (c.C.plus e, c.C.minus e)) := by
  intro R n
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  obtain ⟨e, hsub, hlev⟩ :=
    P.exists_surface hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal n.1
  refine ⟨e, hsub, ?_⟩
  rw [CutRegion.newEdge, hlev]
  cases n.2
  · exact .inl rfl
  · exact .inr rfl

/-- **Every lifted new side in the region of a vertex is the place of a new face there.** -/
theorem exists_side :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ v, ∀ w ∈ p ⁻¹' c.newSides ∩ c.C.region hp w₀ v, ∃ n : R.New, (R.newEdge n).1 = v ∧
      P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal n =
        connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w := by
  rintro R v w ⟨hw, hwv⟩
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  let l : NewSideLine c p := ⟨connectedComponentIn (p ⁻¹' c.newSides) w, w, hw, rfl⟩
  obtain ⟨e, hsub, hlev⟩ :=
    P.exists_surface hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal (.inl l)
  have hplace : ∀ s, P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
      (.inl l, s) = connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w :=
    fun _ => (c.connectedComponentIn_newSides hp hX hw).symm
  rcases c.C.eq_end_of_mem_region hp w₀ (hsub (mem_connectedComponentIn (F := p ⁻¹' c.newSides) hw))
    hwv with h | h
  · refine ⟨(.inl l, false), ?_, hplace _⟩
    show (sideEdge (R.surfaceLevel (.inl l)) false).1 = v
    rw [show R.surfaceLevel (.inl l) = _ from hlev]
    exact h
  · refine ⟨(.inl l, true), ?_, hplace _⟩
    show (sideEdge (R.surfaceLevel (.inl l)) true).1 = v
    rw [show R.surfaceLevel (.inl l) = _ from hlev]
    exact h

/-- **Of a new face and a neighbour one has a point as its place.** -/
theorem adj_point :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a (n : R.New), R.newFaces.childAdj.Adj a (.inr n) →
      (∃ w, st.childPlace
        (P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal) a = {w}) ∨
      ∃ w, P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal n = {w} := by
  rintro R a ⟨l | q, s⟩ h
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  swap
  · exact .inr ⟨_, rfl⟩
  rcases a with k | ⟨l' | q, s'⟩
  · obtain ⟨-, q, hq, -⟩ := R.newFaces.childAdj_inl_inr.1 h
    exact absurd hq Sum.inl_ne_inr
  · exact absurd (R.newFaces.childAdj_inr_inr.1 h).2 R.surfaceGraph_inl_inl
  · exact .inl ⟨_, rfl⟩

/-- **Links move with the group.** -/
theorem link_smul :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ (g : G) (a d : (st.skeleton c hp w₀ hX).Kept ⊕ R.New),
      P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
          (Sum.map (g • ·) (g • ·) a) (Sum.map (g • ·) (g • ·) d) =
        st.deck g •
          P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a d := by
  intro R g a d
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  show P.linkAt R.label (R.base (Sum.map _ _ a)) (R.base (Sum.map _ _ d)) = _
  rw [R.base_smul, R.base_smul]
  exact P.linkAt_smul (label := R.label) (fun g y => R.label_act g y) g _ _

/-- **A link has no direction.** -/
theorem link_comm :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a d : (st.skeleton c hp w₀ hX).Kept ⊕ R.New,
      P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a d =
        P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal d a := by
  intro R a d
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  exact P.linkAt_comm R.label (R.base a) (R.base d)

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
