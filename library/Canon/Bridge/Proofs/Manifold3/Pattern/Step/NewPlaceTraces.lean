/-
The new faces of a pushed pattern, their links, and the traces of the children.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceTraceRungs
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceLinks
import Canon.Lemmas.Manifold3.Pattern.CutRegionSurface

/-!
# New faces, links and traces

The link at a new face is a rung or an edge of the pushed pattern.  Between its ends it is inside
the surface with no vertex on it, and it is on the traces as soon as one point of it is, or both
ends are.  These are the conditions of a good drawing that concern traces and vertices.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.linkAt_traces`: **a link on the traces**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.link_trace`, `link_trace_full`, `link_vertices`,
  `adj_vertices`, `vertices_cover`, `trace_cover`: **the conditions on traces and vertices**.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

/-- The open cell of a vertex is its point. -/
theorem FinePattern.Drawing.eq_point_of_mem_cell {V : Type*} [DecidableEq V] {W : Type*}
    [TopologicalSpace W] {K : Set (Finset V)} (D : Drawing K W) {v : V} {w : W}
    (hw : w ∈ D.cell {v}) : w = D.point v := by
  obtain ⟨x, ⟨-, hx0, hx1⟩, rfl⟩ := hw
  refine congrArg D.map (funext fun a => ?_)
  rcases eq_or_ne a v with rfl | h
  · simpa using hx1
  · rw [Pi.single_eq_of_ne h]
    exact hx0 a (by simpa using h)

/-- A subdivided boundary has an old vertex only at an old position. -/
theorem FinePattern.eq_of_fineBoundary_eq_oldVertex {V Y : Type*} [DecidableEq V]
    {K : Set (Finset V)} {b : Y → V} {σ : Equiv.Perm Y} (h : IsBoundary K b σ) {x : Y × Bool}
    {a : V} (e : fineBoundary h x = oldVertex a) : b x.1 = a := by
  obtain ⟨y, _ | _⟩ := x <;> have e' := congrArg Subtype.val e <;>
    simp [fineBoundary, oldVertex] at e'
  exact e'

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace Cut.Triangulation.Pushed

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp)
  [Fintype Pos] [T2Space X] [T2Space W] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] [CompactSpace X] [CompactSpace X'] [ConnectedSpace X]
  [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hrim : {x : τ.K.stdRealization |
      ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} = complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) (w₀ : W) (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)

include hrim hrv hbd in
omit [CompactSpace X] [CompactSpace X'] [ConnectedSpace X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- The point of a face is on the surface off the boundary. -/
theorem point_mem_surface (q : (liftedRegion τ S hb).Face) :
    p (P.drawing.point q) ∈ c.C.surface \ boundary 3 X :=
  have h := P.drawing_support_subset hrim hrv hbd (P.drawing.cell_subset_support
    (.inr (Finset.card_singleton q)) (P.point_mem_cell q (Finset.mem_singleton_self q)))
  ⟨h.1, h.2.1⟩

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W]
  [CompactSpace X] [CompactSpace X'] [ConnectedSpace X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- A face is a trace vertex if and only if its point is on the lifted traces. -/
theorem point_mem_traceLifts_iff (q : (liftedRegion τ S hb).Face) :
    P.drawing.point q ∈ P.traceLifts ↔ q ∈ (liftedRegion τ S hb).fineRegion.traceSet () := by
  simpa using P.mem_traceLifts_iff_of_openCell (s := {q}) (.inr (Finset.card_singleton q))
    (Drawing.point_mem_openCell_singleton q)

omit [CompactSpace X] [CompactSpace X'] [ConnectedSpace X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- **Neighbours on the surface**: inside, their link is in the surface off the rim and holds no
point of a face, and it is on the traces if such a point is or all faces among them are. -/
theorem linkAt_traces {a a' : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face}
    (h : SurfaceAdj (hp := hp) hrim hrv hbd hX a a') :
    (∀ z ∈ P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) a a' \
        (P.basePlace a ∪ P.basePlace a'), z ∈ P.traceLifts →
        P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) a a' ⊆ P.traceLifts) ∧
      ((∀ q, (a = .inr q ∨ a' = .inr q) → q ∈ (liftedRegion τ S hb).fineRegion.traceSet ()) →
        P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) a a' ⊆ P.traceLifts) := by
  set lab := τ.rimLabel S hb hrim hrv hp hbd hX
  have pair : ∀ {q q'}, (liftedRegion τ S hb).fineRegion.graph.Adj q q' →
      q ∈ (liftedRegion τ S hb).fineRegion.traceSet () →
      q' ∈ (liftedRegion τ S hb).fineRegion.traceSet () →
      P.drawing.cell {q, q'} ⊆ P.traceLifts := fun {q q'} hqq hq hq' z hz => by
    obtain ⟨s, hst, hzs⟩ := P.drawing.exists_openCell hz
    refine (P.mem_traceLifts_iff_of_openCell (.inl ⟨(Finset.card_le_card hst).trans
      (pair_mem_cliques hqq).1, (pair_mem_cliques hqq).2.subset (Finset.coe_subset.2 hst)⟩) hzs).2
      fun r hr => ?_
    rcases Finset.mem_insert.1 (hst hr) with rfl | hr'
    exacts [hq, Finset.mem_singleton.1 hr' ▸ hq']
  refine ⟨fun z hz hT => ?_, fun hq => ?_⟩
  · obtain ⟨-, -, ⟨t, x, hx, e, s, hs, rfl⟩ | ⟨q, q', hqq, e, hzs⟩⟩ := P.inside_cases h hz
    · have hl : P.linkAt lab a a' = P.rung lab t x := by
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [P.linkAt_rim lab t x, (P.linkAt_comm lab _ _).trans (P.linkAt_rim lab t x)]
      exact hl.subset.trans (P.rung_subset_of_rungPoint_mem hrim hrv hbd hX hx hs hT)
    · have hl : P.linkAt lab a a' = P.drawing.cell {q, q'} := by
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [iSup_pos hqq, (P.linkAt_comm lab _ _).trans (iSup_pos hqq)]
      have hsub := (P.mem_traceLifts_iff_of_openCell (.inl (pair_mem_cliques hqq)) hzs).1 hT
      exact hl.subset.trans (pair hqq (hsub (by simp)) (hsub (by simp)))
  · rcases a with t | q <;> rcases a' with t' | q'
    · exact absurd h id
    · obtain ⟨x, rfl⟩ := Touches.mem_range h
      rw [P.linkAt_rim]
      exact P.rung_subset_traceLifts hrim hrv hbd hX h (hq _ (.inr rfl))
    · obtain ⟨x, rfl⟩ := Touches.mem_range h
      rw [P.linkAt_comm, P.linkAt_rim]
      exact P.rung_subset_traceLifts hrim hrv hbd hX h (hq _ (.inl rfl))
    · exact (iSup_pos h).subset.trans (pair h (hq _ (.inl rfl)) (hq _ (.inr rfl)))

omit [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **A link follows the traces of the child or avoids them.** -/
theorem link_trace :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a n, R.newFaces.childAdj.Adj a (.inr n) → ∀ v, (R.newEdge n).1 = v →
      {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ link a (.inr n)} ⊆ {y | y.1.1.1 ∈ m'.traces} ∨
        {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ link a (.inr n)} ∩ {y | y.1.1.1 ∈ m'.traces} ⊆
          {y | y.1.1.2 ∈ st.childPlace place a ∪ place n} := by
  let _ := vertexAction c.C hp w₀ st.deck
  let _ := lineAction c st.deck
  intro R place link a n h v _
  have hS := surfaceAdj_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a _ h
    (.inr rfl)
  by_cases hT : link a (.inr n) ⊆ P.traceLifts
  · exact .inl fun y hy => P.mem_traces (hT hy)
  refine .inr fun y ⟨hy, hyt⟩ => by_contra fun hne => ?_
  replace hne : y.1.1.2 ∉ st.childPlace place a ∪ st.childPlace place (.inr n) := hne
  rw [P.childPlace_newPlace, P.childPlace_newPlace] at hne
  exact P.notMem_traces (P.inside_cases hS ⟨hy, hne⟩).1
    (fun h' => hT ((P.linkAt_traces hrim hrv hbd hX hS).1 _ ⟨hy, hne⟩ h')) hyt

omit [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **A link follows them if both places meet them.** -/
theorem link_trace_full :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a n, R.newFaces.childAdj.Adj a (.inr n) → ∀ v, (R.newEdge n).1 = v →
      (∃ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ st.childPlace place a ∧ y.1.1.1 ∈ m'.traces) →
      (∃ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ place n ∧ y.1.1.1 ∈ m'.traces) →
      {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ link a (.inr n)} ⊆ {y | y.1.1.1 ∈ m'.traces} := by
  let _ := vertexAction c.C hp w₀ st.deck
  let _ := lineAction c st.deck
  intro R place link a n h v _ ha hn
  have hS := surfaceAdj_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a _ h
    (.inr rfl)
  refine fun z hz => P.mem_traces ((P.linkAt_traces hrim hrv hbd hX hS).2 (fun q hq => ?_) hz)
  obtain ⟨y, hy, hyt⟩ : ∃ y : c.LiftedPiece hp w₀ v,
      y.1.1.2 = P.drawing.point q ∧ y.1.1.1 ∈ m'.traces := by
    rcases hq with e | e
    · obtain ⟨y, hy, hyt⟩ := ha
      rw [P.childPlace_newPlace, e] at hy
      exact ⟨y, hy, hyt⟩
    · obtain ⟨y, hy, hyt⟩ := hn
      replace hy : y.1.1.2 ∈ st.childPlace place (.inr n) := hy
      rw [P.childPlace_newPlace, e] at hy
      exact ⟨y, hy, hyt⟩
  refine (P.point_mem_traceLifts_iff q).1 (by_contra fun hne => ?_)
  rw [← hy] at hne
  exact P.notMem_traces (hy ▸ (P.point_mem_surface hrim hrv hbd q).2) hne hyt

omit [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **On the traces it has vertices only at the places.** -/
theorem link_vertices :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a n, R.newFaces.childAdj.Adj a (.inr n) → ∀ v, (R.newEdge n).1 = v →
      {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ link a (.inr n)} ∩
          {y | y.1.1.1 ∈ m'.traces ∧ y.1.1.1 ∈ m'.vertices} ⊆
        {y | y.1.1.2 ∈ st.childPlace place a ∪ place n} := by
  let _ := vertexAction c.C hp w₀ st.deck
  let _ := lineAction c st.deck
  intro R place link a n h v _ y ⟨hy, _, hyv⟩
  have hS := surfaceAdj_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a _ h
    (.inr rfl)
  refine by_contra fun hne => ?_
  replace hne : y.1.1.2 ∉ st.childPlace place a ∪ st.childPlace place (.inr n) := hne
  rw [P.childPlace_newPlace, P.childPlace_newPlace] at hne
  obtain ⟨hbz, hno, -⟩ := P.inside_cases hS ⟨hy, hne⟩
  obtain ⟨u, -, hu⟩ := P.exists_inner_of_vertex hrim hrv hbd hyv
    ⟨((P.newLink_subset hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a n h)
      hy).1, hbz⟩
  exact hno _ hu

omit [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **A new face and a neighbour are never both at vertices.** -/
theorem adj_vertices :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a n, R.newFaces.childAdj.Adj a (.inr n) → ∀ v, (R.newEdge n).1 = v →
      Disjoint {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a}
          {y | y.1.1.1 ∈ m'.vertices} ∨
        Disjoint {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ place n} {y | y.1.1.1 ∈ m'.vertices} := by
  let _ := vertexAction c.C hp w₀ st.deck
  let _ := lineAction c st.deck
  intro R place a n h v _
  have off : ∀ {A : Set W} {q : (liftedRegion τ S hb).Face}, A = {P.drawing.point q} →
      (∀ u : G × τ.Vertex, u.2 ∉ range b → q ≠ oldVertex (oldVertex (oldVertex u))) →
      Disjoint {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ A} {y | y.1.1.1 ∈ m'.vertices} :=
    fun {A q} e hq => disjoint_left.2 fun y hy hyv => by
      have hy' : y.1.1.2 = P.drawing.point q := (e ▸ hy : y.1.1.2 ∈ ({P.drawing.point q} : Set W))
      obtain ⟨u, hu, hyu⟩ := P.exists_inner_of_vertex hrim hrv hbd hyv
        (hy' ▸ P.point_mem_surface hrim hrv hbd q)
      exact hq u hu (P.point_injective (hy'.symm.trans hyu))
  have rim : ∀ (x : (liftedRegion τ S hb).fineRegion.Pos × Bool) (u : G × τ.Vertex),
      u.2 ∉ range b →
      (liftedRegion τ S hb).faceBoundary x ≠ oldVertex (oldVertex (oldVertex u)) := by
    intro x u hu e
    exact hu ⟨x.1.1.1.2, congrArg Prod.snd
      (eq_of_fineBoundary_eq_oldVertex (liftedRegion τ S hb).isBoundary
        (eq_of_fineBoundary_eq_oldVertex (liftedRegion τ S hb).subdivide.isBoundary
          (eq_of_fineBoundary_eq_oldVertex (liftedRegion τ S hb).fineRegion.isBoundary e)))⟩
  show _ ∨ Disjoint {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place (.inr n)} _
  rw [P.childPlace_newPlace, P.childPlace_newPlace]
  have hS := surfaceAdj_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a _ h
    (.inr rfl)
  rcases ha : R.base a with t | q <;> rcases hn : R.base (.inr n) with t' | q' <;>
    rw [ha, hn] at hS
  · exact absurd hS id
  · obtain ⟨x, rfl⟩ := Touches.mem_range hS
    exact .inr (off rfl (rim x))
  · obtain ⟨x, rfl⟩ := Touches.mem_range hS
    exact .inl (off rfl (rim x))
  by_cases hq : ∀ u : G × τ.Vertex, u.2 ∉ range b → q ≠ oldVertex (oldVertex (oldVertex u))
  · exact .inl (off rfl hq)
  refine .inr (off rfl fun u hu e => hq fun u' hu' e' => ?_)
  subst e e'
  exact fineGraph_adj.1 hS

include hX in
omit [Fintype Pos] [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X] in
/-- The side at which a connected part of the surface is seen from a vertex. -/
theorem exists_side_of_mem {v : Canon.Piece (p w₀) c.C.surfaceᶜ} (y : c.LiftedPiece hp w₀ v)
    {J : Set W} (hJ : IsPreconnected J) (hJS : J ⊆ p ⁻¹' c.C.surface) (hy : y.1.1.2 ∈ J) :
    ∃ side, ∀ q : (liftedRegion τ S hb).Face, P.drawing.point q ∈ J →
      (sideEdge ((liftedRegion τ S hb).faceLevel (S.plane hp w₀) q) side).1 = v := by
  obtain ⟨e, hye, hev⟩ : ∃ e, y.1.1.2 ∈ hp.pieceSet w₀ e ∧ (c.C.minus e = v ∨ c.C.plus e = v) :=
    ((c.C.mem_region_iff hp w₀).1 (c.mem_region hp w₀ hX y)).resolve_left
      fun ⟨h, _⟩ => h (hJS hy)
  obtain ⟨side, hside⟩ : ∃ side, (sideEdge (c.C.minus e, c.C.plus e) side).1 = v := by
    rcases hev with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  refine ⟨side, fun q hq => ?_⟩
  obtain ⟨e', ⟨_, he'⟩, hlev⟩ := P.point_drawing_mem w₀ q
  obtain ⟨_, he⟩ := c.C.subset_pieceSet_of_isPreconnected hp w₀ hJ hJS ⟨_, hy, hye⟩ hq
  rw [hlev, he'.symm.trans he]
  exact hside

/-- **The vertices inside the surface are places of new faces.** -/
theorem vertices_cover :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ v, ∀ y : c.LiftedPiece hp w₀ v, y.1.1.1 ∈ m'.vertices →
      p y.1.1.2 ∈ c.C.surface \ boundary 3 X →
      ∃ n, (R.newEdge n).1 = v ∧ y.1.1.2 ∈ place n := by
  let _ := vertexAction c.C hp w₀ st.deck
  let _ := lineAction c st.deck
  intro R place v y hyv hyS
  obtain ⟨u, -, hu⟩ := P.exists_inner_of_vertex hrim hrv hbd hyv hyS
  obtain ⟨side, hside⟩ := P.exists_side_of_mem w₀ hX y (J := {y.1.1.2}) isPreconnected_singleton
    (singleton_subset_iff.2 hyS.1) rfl
  exact ⟨(.inr (oldVertex (oldVertex (oldVertex u))), side), hside _ hu.symm, hu⟩

/-- **The traces inside the surface are in places and links of new faces.** -/
theorem trace_cover :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ v, ∀ y : c.LiftedPiece hp w₀ v, y.1.1.1 ∈ m'.traces →
      p y.1.1.2 ∈ c.C.surface \ boundary 3 X →
      (∃ n, (R.newEdge n).1 = v ∧ y.1.1.2 ∈ place n) ∨
        ∃ a n, R.newFaces.childAdj.Adj a (.inr n) ∧ (R.newEdge n).1 = v ∧
          {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ link a (.inr n)} ⊆ {z | z.1.1.1 ∈ m'.traces} ∧
          y.1.1.2 ∈ link a (.inr n) := by
  let _ := vertexAction c.C hp w₀ st.deck
  let _ := lineAction c st.deck
  intro R place link v y hyt hyS
  have hT : y.1.1.2 ∈ P.traceLifts := by_contra fun h => P.notMem_traces hyS.2 h hyt
  rcases hT with ⟨w, hw, hwy⟩ | hT
  · -- above the band the trace runs along pushed edges
    have hsupp : y.1.1.2 ∈ P.drawing.support := by
      rw [P.support_drawing hX, ← hwy, ← P.base.image_pushMap P.collar]
      exact mem_image_of_mem _ (P.preimage_trace_subset_support hw)
    rw [Drawing.support_eq] at hsupp
    obtain ⟨t, ht, hyt'⟩ := mem_iUnion₂.1 hsupp
    obtain ⟨s, hst, hys⟩ := P.drawing.exists_openCell hyt'
    have hsne := Drawing.nonempty_of_mem_openCell P.drawing hys
    have hs : s ∈ simplices (cliques (liftedRegion τ S hb).fineRegion.graph) := by
      rcases ht with h | h
      · exact .inl ⟨(Finset.card_le_card hst).trans h.1, h.2.subset (Finset.coe_subset.2 hst)⟩
      · exact .inr (le_antisymm ((Finset.card_le_card hst).trans h.le) hsne.card_pos)
    have hZ := (P.mem_traceLifts_iff_of_openCell hs hys).1 (.inl ⟨w, hw, hwy⟩)
    obtain ⟨q, hq⟩ := hsne
    by_cases hone : ∀ r ∈ s, r = q
    · have hyq := P.drawing.eq_point_of_mem_cell (P.drawing.cell_mono
        (fun r hr => Finset.mem_singleton.2 (hone r hr)) (P.drawing.openCell_subset _ hys))
      obtain ⟨side, hside⟩ := P.exists_side_of_mem w₀ hX y (J := {y.1.1.2})
        isPreconnected_singleton (singleton_subset_iff.2 hyS.1) rfl
      exact .inl ⟨(.inr q, side), hside _ hyq.symm, hyq⟩
    push Not at hone
    obtain ⟨q', hq', hne⟩ := hone
    have hadj : ∀ {r r'}, r ∈ s → r' ∈ s → r ≠ r' →
        (liftedRegion τ S hb).fineRegion.graph.Adj r r' := fun {r r'} hr hr' hne =>
      hs.elim (fun h => h.2 hr hr' hne) fun h =>
        absurd (Finset.card_le_one.1 h.le r hr r' hr') hne
    have hqq := hadj hq hq' hne.symm
    have hpair : s ⊆ {q, q'} := fun r hr => by
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact traceVertices_triangleFree (hZ hq) (hZ hq') (hZ hr) hqq
        (hadj hq' hr (Ne.symm hn.2)) (hadj hq hr (Ne.symm hn.1))
    have hface : R.faceGraph.Adj q q' := by
      refine SimpleGraph.deleteEdges_adj.2 ⟨hqq, fun hE => ?_⟩
      obtain ⟨r, r', t', a, a', e, hr, hr', -⟩ := hsparse.1 _ hE
      rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact notMem_traceSet_of_inner hr (hZ hq)
      · exact notMem_traceSet_of_inner hr (hZ hq')
    have hmem : ({q, q'} : Finset _) ∈
        simplices (cliques (liftedRegion τ S hb).fineRegion.graph) := .inl (pair_mem_cliques hqq)
    have hycell : y.1.1.2 ∈ P.drawing.cell {q, q'} :=
      P.drawing.cell_mono hpair (P.drawing.openCell_subset _ hys)
    obtain ⟨side, hside⟩ := P.exists_side_of_mem w₀ hX y
      ((convex_weights _).isPreconnected.image P.drawing.map (P.drawing.continuousOn _ hmem))
      (fun z hz => (P.drawing_support_subset hrim hrv hbd
        (P.drawing.cell_subset_support hmem hz)).1) hycell
    refine .inr ⟨.inr (.inr q, side), (.inr q', side), R.childAdj_face side hface,
      hside q' (P.drawing.cell_mono (by simp) (P.drawing.openCell_subset _
        (Drawing.point_mem_openCell_singleton q'))), fun z hz => P.mem_traces ?_,
      mem_iUnion.2 ⟨hqq, hycell⟩⟩
    refine (P.linkAt_traces hrim hrv hbd hX
      (surfaceAdj_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal _ _
        (R.childAdj_face side hface) (.inr rfl))).2 (fun r hr => ?_) hz
    rcases hr with e | e <;> obtain rfl := Sum.inr_injective e
    exacts [hZ hq, hZ hq']
  · -- in the band it runs along the rung at its position
    obtain ⟨y', hy', _, ⟨s, hs, rfl⟩, hzy⟩ := mem_iUnion₂.1 hT
    set x : (liftedRegion τ S hb).fineRegion.Pos × Bool := (((y', false), false), false)
    set lab := τ.rimLabel S hb hrim hrv hp hbd hX
    have hx : τ.rimTouch S hb hrim hrv hp hbd hX (lab y') x :=
      (rimTouch_seat hrim hrv hbd hX y' _).2 rfl
    have hin : y.1.1.2 ∈ P.rung lab (lab y') x :=
      (P.rung_eq lab (lab y') x).symm.subset
        ⟨s, hs, (P.rungPoint_seat hrim hrv hbd hX hy' s).trans hzy⟩
    have hpre : IsPreconnected (P.rung lab (lab y') x) :=
      (P.rung_eq lab (lab y') x).symm ▸
        isPreconnected_Icc.image _ (P.continuousOn_rungPoint lab (lab y') x)
    obtain ⟨side, hside⟩ := P.exists_side_of_mem w₀ hX y hpre (by
      rw [← P.linkAt_rim lab (lab y') x]
      exact P.linkAt_subset_surface lab _ _) hin
    have hv : (R.newEdge ((.inr ((liftedRegion τ S hb).faceBoundary x), side) : R.New)).1 = v := by
      show (sideEdge ((liftedRegion τ S hb).faceLevel (S.plane hp w₀)
        ((liftedRegion τ S hb).faceBoundary x)) side).1 = v
      refine hside _ ?_
      rw [P.rung_eq]
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, P.rungPoint_one lab (lab y') x⟩
    obtain ⟨a, ha, hbase⟩ : ∃ a : (st.skeleton c hp w₀ hX).Kept ⊕ R.New,
        R.newFaces.childAdj.Adj a (.inr (.inr ((liftedRegion τ S hb).faceBoundary x), side)) ∧
          R.base a = .inl (lab y') := by
      rcases hl : lab y' with u | l
      · have htouch : R.Touch u ((.inr ((liftedRegion τ S hb).faceBoundary x), side) : R.New) :=
          ⟨_, rfl, hl ▸ hx⟩
        refine ⟨.inl ⟨(v, u), hv ▸ (R.mem_of_touch htouch).1⟩,
          R.newFaces.childAdj_inl_inr.2 ⟨hv.symm, htouch⟩, rfl⟩
      · rw [hl] at hx
        exact ⟨.inr (.inl l, side), R.newFaces.childAdj_inr_inr.2 ⟨rfl, hx⟩, rfl⟩
    have hlk : link a (.inr (.inr ((liftedRegion τ S hb).faceBoundary x), side)) =
        P.rung lab (lab y') x := by
      show P.linkAt lab (R.base a) _ = _
      rw [hbase]
      exact P.linkAt_rim lab (lab y') x
    refine .inr ⟨a, _, ha, hv, fun z hz => P.mem_traces ?_, hlk ▸ hin⟩
    exact P.rung_seat_subset hrim hrv hbd hX hy' (hlk ▸ hz)

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
