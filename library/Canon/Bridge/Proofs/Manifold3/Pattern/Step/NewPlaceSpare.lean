/-
An ideal vertex in each part of a child off the traces inside the surface.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildOldRegions
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlace
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.PushedBand
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.SpareSquare

/-!
# The spare squares of a pushed pattern

In a child a new face off the trace vertices is off the traces, the four faces of a chosen square
are in one part off them, and a part that reaches the surface holds such a square.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.disjoint_newPlace_traces`: a face off the traces.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_part_square`: **a chosen square in one part**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.spare`: the field of a good drawing.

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
  {hp : Canon.IsUniversalCover p} (P : Pushed τ S hb hp)

variable [Fintype Pos]
  (hrim : {x : τ.K.stdRealization |
      ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} = complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a) (hbd : IsClosed (boundary 3 X))
  [T2Space X] [T2Space W] [LocallyPathConnectedSpace W] [LocallyCompactSpace W]
  [CompactSpace X] [CompactSpace X'] [ConnectedSpace X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] (hX : IsTopologicalManifold 3 X) (w₀ : W)

include hrim hrv hbd in
omit [CompactSpace X] [CompactSpace X'] [ConnectedSpace X]
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- The pushed pattern lies in the pushed surface, off the boundary. -/
theorem drawing_support_subset {z : W} (hz : z ∈ P.drawing.support) :
    p z ∈ c.C.surface ∧ p z ∉ boundary 3 X ∧ z ∈ (P.base.shrink P.collar).support := by
  have hsh : z ∈ (P.base.shrink P.collar).support := by
    rw [drawing, Drawing.support_pushed] at hz
    rw [← P.base.image_pushMap P.collar]
    exact image_mono P.support_fineDrawing_subset_base hz
  refine ⟨?_, P.shrink_notMem_boundary hrim hrv hbd hsh, hsh⟩
  show z ∈ p ⁻¹' c.C.surface
  rw [← P.support_base]
  exact (P.base.image_pushMap P.collar ▸ (P.base.mapsTo_pushMap P.collar).image_subset) hsh

omit [Fintype Pos] [T2Space X] [T2Space W] [LocallyCompactSpace W] [CompactSpace X]
  [CompactSpace X'] [ConnectedSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- Inside the surface the traces of a child lie over the lifted traces. -/
theorem notMem_traces {z : LiftedCut c.q p} (hbdz : p z.1.2 ∉ boundary 3 X)
    (hΓ : z.1.2 ∉ P.traceLifts) : z.1.1 ∉ m'.traces := by
  intro h
  rw [P.traces_eq] at h
  rcases h with h | h
  · exact hbdz (z.2 ▸ c.trace_subset (closure_minimal (fun _ hy => hy.1) c.isClosed_trace
      (map_mem_closure c.splitting.continuous h fun y hy => hy)))
  · exact hΓ (P.mem_traceLifts_of_proj (z.2 ▸ h))

variable {v : Canon.Piece (p w₀) c.C.surfaceᶜ}

include hX in
omit [Fintype Pos] [T2Space W] [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X] in
/-- **A connected set on the surface off the traces lies in one part of the child.** -/
theorem preimage_subset_part {J : Set W} (hJ : IsPreconnected J) (hJS : J ⊆ p ⁻¹' c.C.surface)
    (hJΓ : Disjoint J P.traceLifts) {y : c.LiftedPiece hp w₀ v} (hyJ : y.1.1.2 ∈ J)
    (hy : y.1.1.1 ∉ m'.traces) (hbdJ : ∀ j ∈ J, j ≠ y.1.1.2 → p j ∉ boundary 3 X) :
    {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ J} ⊆
      connectedComponentIn {z : c.LiftedPiece hp w₀ v |
        p z.1.1.2 ∈ m.patterned ∪ c.C.surface ∧ z.1.1.1 ∉ m'.traces} y := by
  have hreg : J ⊆ c.C.region hp w₀ v := by
    rcases (c.C.mem_region_iff hp w₀).1 (c.mem_region hp w₀ hX y) with ⟨h, -⟩ | ⟨e, he, hev⟩
    · exact absurd (hJS hyJ) h
    · exact (c.C.subset_pieceSet_of_isPreconnected hp w₀ hJ hJS ⟨_, hyJ, he⟩).trans
        (c.C.pieceSet_subset_region hp w₀ hev)
  refine (c.isPreconnected_preimage_region hp w₀ hX hJ hreg).subset_connectedComponentIn hyJ
    fun z hz => ⟨.inr (hJS hz), ?_⟩
  by_cases hzy : z.1.1.2 = y.1.1.2
  · rwa [(c.splitting.regionHomeomorph hp w₀ c.isManifold
      (IsSplitting.exists_nhds_loops_null hX) v).injective (a₁ := z) (a₂ := y) (Subtype.ext hzy)]
  · exact P.notMem_traces (hbdJ _ hz hzy) (hJΓ.notMem_of_mem_left hz)

include hrim hrv hbd in
omit [CompactSpace X] [CompactSpace X'] [ConnectedSpace X]
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- An open cell with a vertex off the trace vertices is off the traces and the boundary. -/
theorem openCell_subset_off {s : Finset (liftedRegion τ S hb).Face}
    (hs : s ∈ simplices (cliques (liftedRegion τ S hb).fineRegion.graph))
    (hsZ : ¬ (s : Set (liftedRegion τ S hb).Face) ⊆
      (liftedRegion τ S hb).fineRegion.traceSet ()) :
    P.drawing.openCell s ⊆ {w | p w ∈ c.C.surface ∧ p w ∉ boundary 3 X ∧ w ∉ P.traceLifts} :=
  fun w hw => by
    obtain ⟨h₁, h₂, -⟩ := P.drawing_support_subset hrim hrv hbd
      (P.drawing.cell_subset_support hs (P.drawing.openCell_subset s hw))
    exact ⟨h₁, h₂, fun h => hsZ ((P.mem_traceLifts_iff_of_openCell hs hw).1 h)⟩

omit [T2Space X] [T2Space W] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] [CompactSpace X]
  [CompactSpace X'] [ConnectedSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [Fintype Pos] in
/-- An inner vertex is no trace vertex, a middle only of a marked edge. -/
theorem notMem_traceSet_of_inner {n : (liftedRegion τ S hb).Face}
    {t : Finset (liftedRegion τ S hb).fineRegion.Vert}
    {a : (liftedRegion τ S hb).fineRegion.Vert} (hn : n.1 = .inner t a) :
    n ∉ (liftedRegion τ S hb).fineRegion.traceSet () := by
  rintro (⟨c, h, -⟩ | ⟨e, -, h⟩) <;> rw [hn] at h <;> cases h

omit [T2Space X] [T2Space W] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] [CompactSpace X]
  [CompactSpace X'] [ConnectedSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [Fintype Pos] in
/-- A middle of the trace is that of a trace edge. -/
theorem isMarkedEdge_of_mid {n : (liftedRegion τ S hb).Face}
    {e : Finset (liftedRegion τ S hb).fineRegion.Vert} (hn : n.1 = .mid e)
    (h : n ∈ (liftedRegion τ S hb).fineRegion.traceSet ()) :
    (liftedRegion τ S hb).IsMarkedEdge e := by
  rcases h with ⟨a, ha, -⟩ | ⟨e', he', h⟩
  · rw [hn] at ha; cases ha
  · rw [hn] at h
    obtain rfl := Node.mid.inj h
    exact .inr ⟨(), he'⟩

variable (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)

include hrim hrv hbd in
omit [CompactSpace X] [CompactSpace X'] [ConnectedSpace X]
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **A face off the trace vertices is off the traces of its child.** -/
theorem disjoint_newPlace_traces {q : (liftedRegion τ S hb).Face}
    (hq : q ∉ (liftedRegion τ S hb).fineRegion.traceSet ()) :
    Disjoint {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ P.placeAt (.inr q)}
      {z | z.1.1.1 ∈ m'.traces} := by
  refine disjoint_left.2 fun z hz hzt => ?_
  obtain ⟨-, h₂, h₃⟩ := P.openCell_subset_off hrim hrv hbd (s := {q}) (.inr (Finset.card_singleton q))
    (by simpa using hq) (Drawing.point_mem_openCell_singleton q)
  have hz' : z.1.1.2 = P.drawing.point q := hz
  rw [← hz'] at h₂ h₃
  exact P.notMem_traces h₂ h₃ hzt

include hrim hrv hbd hX in
omit [CompactSpace X] [ConnectedSpace X] in
/-- **The four faces of a chosen square are in one part of each child at it.** -/
theorem exists_part_square {t : Finset (liftedRegion τ S hb).fineRegion.Vert}
    {a a' e : (liftedRegion τ S hb).fineRegion.Vert} {q q' r r' : (liftedRegion τ S hb).Face}
    (hq : q.1 = .inner t a) (hq' : q'.1 = .inner t a') (hr : r.1 = .inner t e)
    (hr' : r'.1 = .mid {a, a'}) (haa : a ≠ a')
    (hfree : ¬ (liftedRegion τ S hb).IsMarkedEdge {a, a'})
    (hv : P.drawing.point q ∈ c.C.region hp w₀ v) :
    ∃ z₀, ∀ n, n = q ∨ n = r ∨ n = q' ∨ n = r' →
      {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ P.placeAt (.inr n)} ⊆
        connectedComponentIn {z : c.LiftedPiece hp w₀ v |
          p z.1.1.2 ∈ m.patterned ∪ c.C.surface ∧ z.1.1.1 ∉ m'.traces} z₀ := by
  set A := {w | p w ∈ c.C.surface ∧ p w ∉ boundary 3 X ∧ w ∉ P.traceLifts}
  have hA : ∀ s ∈ simplices (cliques (liftedRegion τ S hb).fineRegion.graph),
      ¬ (s : Set _) ⊆ (liftedRegion τ S hb).fineRegion.traceSet () →
      P.drawing.openCell s ⊆ A := fun s hs hsZ => P.openCell_subset_off hrim hrv hbd hs hsZ
  have hq₀ := notMem_traceSet_of_inner hq
  have hqA : P.drawing.point q ∈ A := hA {q} (.inr (Finset.card_singleton q))
    (by simpa using hq₀) (Drawing.point_mem_openCell_singleton q)
  -- neighbours off the trace vertices are in one part
  have step : ∀ {n : (liftedRegion τ S hb).Face},
      (liftedRegion τ S hb).fineRegion.graph.Adj q n →
      n ∉ (liftedRegion τ S hb).fineRegion.traceSet () →
      P.drawing.point n ∈ connectedComponentIn A (P.drawing.point q) := by
    intro n hadj hn
    have hmem : ({q, n} : Finset (liftedRegion τ S hb).Face) ∈
        simplices (cliques (liftedRegion τ S hb).fineRegion.graph) := .inl (pair_mem_cliques hadj)
    have hsub := hA _ hmem fun h => hq₀ (h (by simp))
    have hnA : P.drawing.point n ∈ A := hA {n} (.inr (Finset.card_singleton n))
      (by simpa using hn) (Drawing.point_mem_openCell_singleton n)
    obtain ⟨x, hx⟩ : (P.drawing.openCell {q, n}).Nonempty := closure_nonempty_iff.1
      ⟨_, P.drawing.cell_subset_closure_openCell hmem
        (P.drawing.cell_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self q {n}))
          (P.drawing.openCell_subset _ (Drawing.point_mem_openCell_singleton q)))⟩
    rw [← connectedComponentIn_eq
      (Drawing.point_mem_connectedComponentIn hmem hsub (Finset.mem_insert_self q {n}) hqA hx)]
    exact Drawing.point_mem_connectedComponentIn hmem hsub
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self n)) hnA hx
  have inner : ∀ {n : (liftedRegion τ S hb).Face} {u : (liftedRegion τ S hb).fineRegion.Vert},
      n.1 = .inner t u → P.drawing.point n ∈ connectedComponentIn A (P.drawing.point q) := by
    intro n u hu
    rcases eq_or_ne u a with rfl | hne
    · rw [show n = q from Subtype.ext (hu.trans hq.symm)]
      exact mem_connectedComponentIn hqA
    · refine step ?_ (notMem_traceSet_of_inner hu)
      show q.1.Adjacent n.1
      rw [hq, hu]
      exact ⟨rfl, hne.symm⟩
  have hall : ∀ n, n = q ∨ n = r ∨ n = q' ∨ n = r' →
      P.drawing.point n ∈ connectedComponentIn A (P.drawing.point q) := by
    rintro n (rfl | rfl | rfl | rfl)
    · exact inner hq
    · exact inner hr
    · exact inner hq'
    · refine step ?_ fun h => hfree (isMarkedEdge_of_mid hr' h)
      show q.1.Adjacent n.1
      rw [hq, hr']
      have h₁ : Node.IsValid (liftedRegion τ S hb).fineRegion.faces (.inner t a) := hq ▸ q.2
      have h₂ : Node.IsValid (liftedRegion τ S hb).fineRegion.faces (.inner t a') := hq' ▸ q'.2
      exact ⟨Finset.insert_subset h₁.2.2 (Finset.singleton_subset_iff.2 h₂.2.2),
        Finset.mem_insert_self _ _⟩
  set J := connectedComponentIn A (P.drawing.point q)
  have hJA : J ⊆ A := connectedComponentIn_subset _ _
  set e₀ := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  have hy : (e₀.symm ⟨_, hv⟩).1.1.2 = P.drawing.point q :=
    congrArg Subtype.val (e₀.apply_symm_apply ⟨_, hv⟩)
  refine ⟨e₀.symm ⟨_, hv⟩, fun n hn z hz => P.preimage_subset_part hX w₀
    isPreconnected_connectedComponentIn (fun w hw => (hJA hw).1)
    (disjoint_left.2 fun w hw => (hJA hw).2.2) (by rw [hy]; exact mem_connectedComponentIn hqA) ?_
    (fun w hw _ => (hJA hw).2.1) ?_⟩
  · exact P.notMem_traces (by rw [hy]; exact hqA.2.1) (by rw [hy]; exact hqA.2.2)
  · show z.1.1.2 ∈ J
    rw [show z.1.1.2 = P.drawing.point n from hz]
    exact hall n hn

include hrim hrv in
/-- **A part off the traces inside the surface has an ideal vertex that shares no side.** -/
theorem spare
    (hchoice : ∀ t ∈ (τ.liftedRegion S hb).fineRegion.faces, t.card = 3 →
      ∃ (q q' : (τ.liftedRegion S hb).Face) (a a' : (τ.liftedRegion S hb).fineRegion.Vert),
        s(q, q') ∈ ideal ∧ q.1 = .inner t a ∧ q'.1 = .inner t a' ∧ a ≠ a' ∧
          ¬ (τ.liftedRegion S hb).IsMarkedEdge {a, a'})
    (v : Canon.Piece (p w₀) c.C.surfaceᶜ) (y : c.LiftedPiece hp w₀ v)
    (hy : p y.1.1.2 ∈ m.patterned ∪ c.C.surface) (hyt : y.1.1.1 ∉ m'.traces)
    (hover : ∀ z ∈ connectedComponentIn {z : c.LiftedPiece hp w₀ v |
        p z.1.1.2 ∈ m.patterned ∪ c.C.surface ∧ z.1.1.1 ∉ m'.traces} y,
      p z.1.1.2 ∈ c.C.surface) :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∃ a a' d d' : R.FaceAt v, IsIsolated (R.graphAt v) a a' d d' ∧
      ∀ u, u = a ∨ u = a' ∨ u = d ∨ u = d' →
        {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ st.childPlace
            (P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal) u.1} ⊆
          connectedComponentIn {z : c.LiftedPiece hp w₀ v |
            p z.1.1.2 ∈ m.patterned ∪ c.C.surface ∧ z.1.1.1 ∉ m'.traces} y := by
  let _ := vertexAction c.C hp w₀ st.deck
  let _ := lineAction c st.deck
  intro R
  have hyS : p y.1.1.2 ∈ c.C.surface := hover y (mem_connectedComponentIn ⟨hy, hyt⟩)
  have hyΓ : y.1.1.2 ∉ P.traceLifts := fun h => hyt (by
    rw [P.traces_eq]
    exact .inr ⟨_, h, y.1.2.symm⟩)
  obtain ⟨J, hJc, hyJ, hJS, hJΓ, hJbd, w, hwJ, hw⟩ :=
    P.exists_joined_pushed hrim hrv hbd hyS hyΓ
  obtain ⟨e, hye, hev⟩ : ∃ e, y.1.1.2 ∈ hp.pieceSet w₀ e ∧ (c.C.minus e = v ∨ c.C.plus e = v) :=
    ((c.C.mem_region_iff hp w₀).1 (c.mem_region hp w₀ hX y)).resolve_left fun ⟨h, _⟩ => h hyS
  have hJe := c.C.subset_pieceSet_of_isPreconnected hp w₀ hJc hJS ⟨_, hyJ, hye⟩
  have hwD : w ∈ P.drawing.support := (P.support_drawing hX).symm ▸ hw
  rw [Drawing.support_eq] at hwD
  obtain ⟨t₀, ht₀, hwt₀⟩ := mem_iUnion₂.1 hwD
  obtain ⟨s, hst, hws⟩ := P.drawing.exists_openCell hwt₀
  have hs : s ∈ simplices (cliques (liftedRegion τ S hb).fineRegion.graph) := by
    rcases ht₀ with h | h
    · exact .inl ⟨(Finset.card_le_card hst).trans h.1, h.2.subset (Finset.coe_subset.2 hst)⟩
    · exact .inr (le_antisymm ((Finset.card_le_card hst).trans h.le)
        (Drawing.nonempty_of_mem_openCell P.drawing hws).card_pos)
  have hsZ : ¬ (s : Set _) ⊆ (liftedRegion τ S hb).fineRegion.traceSet () := fun h =>
    hJΓ.notMem_of_mem_left hwJ ((P.mem_traceLifts_iff_of_openCell hs hws).2 h)
  -- the vertices of the cell are at the vertex on one side
  obtain ⟨side, hside⟩ : ∃ side, (sideEdge (c.C.minus e, c.C.plus e) side).1 = v := by
    rcases hev with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  have hvs : ∀ n ∈ s, (R.newEdge ((.inr n, side) : R.New)).1 = v := by
    intro n hn
    obtain ⟨e', he', hlev⟩ := P.point_drawing_mem w₀ n
    have hcell : P.drawing.cell s ⊆ hp.pieceSet w₀ e :=
      c.C.subset_pieceSet_of_isPreconnected hp w₀
        ((convex_weights s).isPreconnected.image P.drawing.map (P.drawing.continuousOn s hs))
        (fun z hz => (P.drawing_support_subset hrim hrv hbd (P.drawing.cell_subset_support hs hz)).1)
        ⟨w, P.drawing.openCell_subset s hws, hJe hwJ⟩
    obtain ⟨h₁, he₁⟩ := hcell (P.drawing.cell_mono (Finset.singleton_subset_iff.2 hn)
      (P.drawing.openCell_subset _ (Drawing.point_mem_openCell_singleton n)))
    obtain ⟨h₂, he₂⟩ := he'
    show (sideEdge ((liftedRegion τ S hb).faceLevel (S.plane hp w₀) n) side).1 = v
    have hee : e' = e := he₂.symm.trans he₁
    rw [hlev, hee]
    exact hside
  set A := {w | p w ∈ c.C.surface ∧ p w ∉ boundary 3 X ∧ w ∉ P.traceLifts}
  obtain ⟨hedge, hvert⟩ := exists_triangle_fineRegion τ S hb hrim hX
  obtain ⟨a, a', d, d', hiso, hpt⟩ := R.exists_isIsolated_connectedComponentIn P.drawing
    (Z := (liftedRegion τ S hb).fineRegion.traceSet ()) (A := A)
    (fun s hs hsZ => P.openCell_subset_off hrim hrv hbd hs hsZ)
    (fun n t a hn => notMem_traceSet_of_inner hn) (fun n e hn h => isMarkedEdge_of_mid hn h)
    hchoice hedge hvert hs hsZ hws side hvs
  refine ⟨a, a', d, d', hiso, fun u hu z hz => ?_⟩
  obtain ⟨n, hun, hn⟩ := hpt u hu
  rw [hun] at hz
  have hwA : w ∈ A := P.openCell_subset_off hrim hrv hbd hs hsZ hws
  set J' := connectedComponentIn A w
  refine P.preimage_subset_part hX w₀ (J := J ∪ J')
    (hJc.union w hwJ (mem_connectedComponentIn hwA) isPreconnected_connectedComponentIn)
    (union_subset hJS fun j hj => (connectedComponentIn_subset A w hj).1)
    (disjoint_union_left.2 ⟨hJΓ, disjoint_left.2 fun j hj =>
      (connectedComponentIn_subset A w hj).2.2⟩) (.inl hyJ) hyt ?_ ?_
  · rintro j (hj | hj) hne
    exacts [hJbd j hj hne, (connectedComponentIn_subset A w hj).2.1]
  · show z.1.1.2 ∈ J ∪ J'
    rw [show z.1.1.2 = P.drawing.point n from hz]
    exact .inr hn

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
