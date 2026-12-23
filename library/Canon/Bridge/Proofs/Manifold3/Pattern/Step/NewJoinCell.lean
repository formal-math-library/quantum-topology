/-
The cells of a child over the zones of edges.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildOverSurface
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewChildSurface
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewZoneCells

/-!
# The cell over the zone of an edge

The zone of an edge of the fine rim lies at a vertex as soon as the pushed point at the start of
the edge does.  There the label of the edge and the faces at its two ends are three adjacent faces
of the child, and the zone lifts to a region of their triangle.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_joinCell`: **the cell over a zone**.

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
  [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X] (w₀ : W)
  (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)
  [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  {v : Canon.Piece (p w₀) c.C.surfaceᶜ}

/-- **The cell over the zone of an edge**: at a vertex at the start of the edge its label and its
two faces are a triangle of the child, and the zone lifts to a region of it. -/
theorem exists_joinCell {x : (liftedRegion τ S hb).fineRegion.Pos × Bool} {d : ℤ}
    (hd : (P.succ ^ d) (P.foot (coarse x)) = P.foot (coarse (τ.fineNext S hb x)))
    (he : P.height (τ.fineNext S hb x) + d = P.rise x)
    (hxv : P.drawing.point ((liftedRegion τ S hb).faceBoundary x) ∈ c.C.region hp w₀ v) :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let t := τ.fineLabel S hb hrim hrv hp hbd hX x
    let U := P.chart (P.foot (coarse x)) ''
      quad (P.rungEnds lab t x 0) (P.rungEnds lab t (τ.fineNext S hb x) d)
    ∃ a n n' : R.FaceAt v, R.base a.1 = .inl t ∧
      R.base n.1 = .inr ((liftedRegion τ S hb).faceBoundary x) ∧
      R.base n'.1 = .inr ((liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x)) ∧
      (R.graphAt v).Adj a n ∧ (R.graphAt v).Adj n n' ∧ (R.graphAt v).Adj n' a ∧
      U ⊆ c.C.region hp w₀ v ∧
      {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ U} ∈
        regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (R.graphAt v)
          (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) ∧
      IsCellRegion (R.graphAt v)
        (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
        (fun a b => {y | y.1.1.2 ∈ st.childLink link a.1 b.1}) {a, n, n'}
        {y | y.1.1.2 ∈ U} := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link lab t U
  obtain ⟨h₁, h₂⟩ := τ.rimTouch_fineLabel S hb hrim hrv hp hbd hX x
  obtain ⟨d', hd', he', -, hlo, hhi⟩ := P.exists_joinZone hrim hrv hbd hX x
  have hdd : P.height (τ.fineNext S hb x) + d = P.height (τ.fineNext S hb x) + d' :=
    he.trans he'.symm
  obtain rfl : d' = d := by exact_mod_cast (add_left_cancel hdd).symm
  obtain ⟨hUp, ⟨z₀, hz₀⟩, -, hK, hS, hUb, hUo⟩ :=
    P.zone_spec hrim hrv hbd (C := P.foot (coarse x)) ⟨hlo, hhi.le⟩
      (add_lt_add_of_le_of_lt hlo hhi)
  obtain ⟨hfr, hL, hmeet⟩ := P.joinZone_spec hrim hrv hbd hX hd he
  set C := P.foot (coarse x)
  -- the faces
  have hcell : ∀ {q}, q ∈ ({(liftedRegion τ S hb).faceBoundary x,
      (liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x)} : Finset (liftedRegion τ S hb).Face) →
      P.drawing.point q ∈ closure U := fun {q} hq => hL (.inr (P.point_mem_cell q hq))
  have hreg : closure U ⊆ c.C.region hp w₀ v :=
    c.subset_region_of_surface hp w₀ hUp.closure hS (hcell (by simp)) hxv
  have hUv : U ⊆ c.C.region hp w₀ v := subset_closure.trans hreg
  have face : ∀ {q}, P.drawing.point q ∈ c.C.region hp w₀ v →
      ∃ a : R.FaceAt v, R.base a.1 = .inr q := fun hq => by
    obtain ⟨n, hn, hv⟩ :=
      P.exists_faceAt hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hq
    exact ⟨⟨.inr n, hv⟩, by show Sum.map Sum.inr id n.1 = _; rw [hn]; rfl⟩
  obtain ⟨n, hn⟩ := face hxv
  obtain ⟨n', hn'⟩ := face (hreg (hcell (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  obtain ⟨a, ha, hap⟩ :=
    P.exists_labelFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hxv t h₁
  -- they are adjacent
  have adj : ∀ {u u' : R.FaceAt v} {A A'}, R.base u.1 = A → R.base u'.1 = A' →
      R.model.Adj A A' → (R.graphAt v).Adj u u' := fun {u u'} {A A'} hu hu' h =>
    R.childAdj_iff_model.2 ⟨u.2.trans u'.2.symm, by rw [hu, hu']; exact h⟩
  have hqq : R.faceGraph.Adj ((liftedRegion τ S hb).faceBoundary x)
      ((liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x)) :=
    (R.isConvexBoundary_faceGraph.adj_iff x (τ.fineNext S hb x)).2 (.inl rfl)
  have han : (R.graphAt v).Adj a n := adj ha hn h₁
  have hnn : (R.graphAt v).Adj n n' := adj hn hn' hqq
  have hna : (R.graphAt v).Adj n' a := adj hn' ha h₂
  refine ⟨a, n, n', ha, hn, hn', han, hnn, hna, hUv, ?_⟩
  have isRight : ∀ {u : (st.skeleton c hp w₀ hX).Kept ⊕ R.New} {q}, R.base u = .inr q →
      u.isRight := fun h =>
    isRight_of_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal h
  have hlink : ∀ {u u' : R.FaceAt v} {A A'}, R.base u.1 = A → R.base u'.1 = A' →
      (u.1.isRight ∨ u'.1.isRight) → st.childLink link u.1 u'.1 = P.linkAt lab A A' :=
    fun {u u'} {A A'} hu hu' hr => by
      rw [P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
        u.1 u'.1 hr, hu, hu']
  have l₁ : st.childLink link a.1 n.1 = P.rung lab t x :=
    (hlink ha hn (.inr (isRight hn))).trans (P.linkAt_rim lab t x)
  have l₁' : st.childLink link n.1 a.1 = P.rung lab t x :=
    (hlink hn ha (.inl (isRight hn))).trans ((P.linkAt_comm _ _ _).trans (P.linkAt_rim lab t x))
  have l₂ : st.childLink link a.1 n'.1 = P.rung lab t (τ.fineNext S hb x) :=
    (hlink ha hn' (.inr (isRight hn'))).trans (P.linkAt_rim lab t _)
  have l₂' : st.childLink link n'.1 a.1 = P.rung lab t (τ.fineNext S hb x) :=
    (hlink hn' ha (.inl (isRight hn'))).trans ((P.linkAt_comm _ _ _).trans (P.linkAt_rim lab t _))
  have hfine := SimpleGraph.deleteEdges_le _ hqq
  have l₃ : st.childLink link n.1 n'.1 = P.drawing.cell {(liftedRegion τ S hb).faceBoundary x,
      (liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x)} := by
    exact (hlink hn hn' (.inr (isRight hn'))).trans (iSup_pos hfine)
  have l₃' : st.childLink link n'.1 n.1 = P.drawing.cell {(liftedRegion τ S hb).faceBoundary x,
      (liftedRegion τ S hb).faceBoundary (τ.fineNext S hb x)} := by
    exact (hlink hn' hn (.inr (isRight hn))).trans ((P.linkAt_comm _ _ _).trans (iSup_pos hfine))
  have hpl : ∀ u : R.FaceAt v, st.childPlace place u.1 = P.basePlace (R.base u.1) := fun u =>
    P.childPlace_newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal u.1
  -- the frontier
  let Pl : R.FaceAt v → Set W := fun u => st.childPlace place u.1
  let Lk : R.FaceAt v → R.FaceAt v → Set W := fun u u' => st.childLink link u.1 u'.1
  have hsub : closure U \ U ⊆ web (R.graphAt v) Pl Lk {a, n, n'} := fun z hz => by
    rcases hfr hz with h | (h | h) | h
    · exact .inl (mem_iUnion₂.2 ⟨a, mem_insert _ _, hap.symm.subset h⟩)
    all_goals refine .inr ?_
    · exact mem_iUnion₂.2 ⟨a, by simp, mem_iUnion₂.2 ⟨n, by simp, mem_iUnion.2 ⟨han,
        l₁.symm.subset h⟩⟩⟩
    · exact mem_iUnion₂.2 ⟨a, by simp, mem_iUnion₂.2 ⟨n', by simp, mem_iUnion.2 ⟨hna.symm,
        l₂.symm.subset h⟩⟩⟩
    · exact mem_iUnion₂.2 ⟨n, by simp, mem_iUnion₂.2 ⟨n', by simp, mem_iUnion.2 ⟨hnn,
        l₃.symm.subset h⟩⟩⟩
  refine ⟨?_, c.child_isCellRegion_over_surface hp w₀ hX hUv (P := Pl) (L := Lk) hK hsub ?_ ?_⟩
  · -- it is a component
    set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
      (IsSplitting.exists_nhds_loops_null hX) v
    set y₀ := e.symm ⟨z₀, hUv hz₀⟩
    have hy₀ : y₀.1.1.2 ∈ U := by
      rw [show y₀.1.1.2 = z₀ from congrArg Subtype.val (e.apply_symm_apply ⟨z₀, hUv hz₀⟩)]
      exact hz₀
    set Wb := web (R.graphAt v)
      (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ
    have hUw : ∀ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ U → y ∉ Wb := fun y hy hw => by
      obtain ⟨hshrink, -, hoff⟩ := P.zone_notMem hrim hrv hbd hX
        (fun t' x' k h' hk => P.joinZone_side hrim hrv hbd hX hd he h' hk) hy
      rcases (P.mem_web_child_iff hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
        y (hS (subset_closure hy)) (hUb _ hy)).1 hw with
        ⟨q, hq⟩ | ⟨q, q', hadj, hq⟩ | ⟨t', x', h', hq⟩
      · exact hshrink (hq ▸ P.cell_subset_shrink (.inr (Finset.card_singleton q))
          (P.point_mem_cell q (Finset.mem_singleton_self q)))
      · exact hoff (.inr q) (.inr q') (SimpleGraph.deleteEdges_le _ hadj)
          (mem_iUnion.2 ⟨SimpleGraph.deleteEdges_le _ hadj, hq⟩)
      · exact hoff (.inl t') (.inr _) h' ((P.linkAt_rim lab t' x').symm ▸ hq)
    have hfront : ∀ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ closure U → y.1.1.2 ∉ U → y ∈ Wb :=
      fun y h h' => by
        rcases hsub ⟨h, h'⟩ with hw | hw
        · obtain ⟨u, -, hu⟩ := mem_iUnion₂.1 hw
          exact .inl (mem_iUnion₂.2 ⟨u, mem_univ _, hu⟩)
        · simp only [mem_iUnion] at hw
          obtain ⟨u, -, u', -, hadj, hu⟩ := hw
          exact .inr (mem_iUnion₂.2 ⟨u, mem_univ _,
            mem_iUnion₂.2 ⟨u', mem_univ _, mem_iUnion.2 ⟨hadj, hu⟩⟩⟩)
    refine ⟨y₀, ⟨?_, hUw y₀ hy₀⟩, c.child_component_over_surface hp w₀ hX hUv hUp hUb
      (subset_closure.trans hS) hUo hUw hfront hy₀⟩
    rw [c.preimage_boundary hp w₀]
    exact .inr (hS (subset_closure hy₀))
  · -- it reaches the three places
    rintro u (rfl | rfl | rfl)
    · exact hmeet.mono (inter_subset_inter_right _ hap.symm.subset)
    · exact ⟨_, hcell (by simp), (congrArg P.basePlace hn ▸ hpl u).symm.subset rfl⟩
    · exact ⟨_, hcell (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        (congrArg P.basePlace hn' ▸ hpl u).symm.subset rfl⟩
  · -- it runs along the three links
    rintro u (rfl | rfl | rfl) u' (rfl | rfl | rfl) h
    exacts [absurd rfl h.ne, l₁.subset.trans fun _ hz => hL (.inl (.inl hz)),
      l₂.subset.trans fun _ hz => hL (.inl (.inr hz)),
      l₁'.subset.trans fun _ hz => hL (.inl (.inl hz)), absurd rfl h.ne,
      l₃.subset.trans fun _ hz => hL (.inr hz),
      l₂'.subset.trans fun _ hz => hL (.inl (.inr hz)),
      l₃'.subset.trans fun _ hz => hL (.inr hz), absurd rfl h.ne]

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
