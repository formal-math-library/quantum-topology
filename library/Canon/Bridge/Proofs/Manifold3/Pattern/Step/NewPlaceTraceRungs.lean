/-
Rungs and pushed edges against the traces on the lifted surfaces.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceArcs
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.PushedSquares

/-!
# Rungs along the traces

A trace enters the band at a pushed face on the rim and runs straight to the corner of its
position, which is marked.  So it is the rung from the label of that position, and it meets no
other rung above the bottom.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.rung_subset_traceLifts`,
  `Manifold3.Pattern.Cut.Triangulation.Pushed.rung_subset_of_rungPoint_mem`: **a rung on the traces
  at its face or between its ends is on them**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_seat_of_rungPoint_mem`: it runs to a seat.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_inner_of_vertex`: vertices off the rim.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

/-- The point of an old vertex of a subdivision is its point. -/
theorem FinePattern.Drawing.point_oldVertex {V : Type*} [DecidableEq V] {W : Type*}
    [TopologicalSpace W] {K : Set (Finset V)} (D : Drawing K W) (a : V) :
    D.subdivide.point (oldVertex a : FineVertex K) = D.point a := by
  refine congrArg D.map (funext fun v => ?_)
  rw [fineWeights_eq_sum (single_mem_weights (Finset.mem_singleton_self _))]
  simp [oldVertex, nodeWeight, Pi.single_apply]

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

/-- Over the lifted traces the cut manifold has traces. -/
theorem mem_traces {z : LiftedCut c.q p} (h : z.1.2 ∈ P.traceLifts) :
    z.1.1 ∈ m'.traces := by
  rw [P.traces_eq]
  exact .inr ⟨_, h, z.2.symm⟩

/-- The segment of a trace in the band. -/
theorem chart_seat_mem_traceLifts {y : G × Pos} (hy : ∃ s ∈ τ.T, b y.2 ∈ s) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : P.chart (P.foot y) (t * P.time y, t) ∈ P.traceLifts :=
  .inr (mem_biUnion (x := y) hy ⟨_, ⟨t, ht, rfl⟩, rfl⟩)

variable [Fintype Pos] [T2Space X] [T2Space W] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W]
  (hrim : {x : τ.K.stdRealization |
      ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} = complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X))

include hrim hrv hbd in
/-- **The corner where a trace ends is marked.** -/
theorem seat_marked {y : G × Pos} (hy : ∃ s ∈ τ.T, b y.2 ∈ s) :
    P.chart (P.foot y) (0, 0) ∈ (⋃ u, st.place u) ∪ p ⁻¹' c.newSides := by
  set z := P.chart (P.foot y) (0, 0)
  obtain ⟨x, hx⟩ := c.splitting.surjective (p z)
  have hz : z ∈ P.traceLifts := by
    simpa [z] using P.chart_seat_mem_traceLifts hy (t := 0) ⟨le_rfl, zero_le_one⟩
  have hrimz := P.bottom_mem_rim hrim hrv hbd (P.foot y) 0
  have hxt : x ∈ m'.traces := by
    rw [P.traces_eq]
    exact .inr ⟨z, hz, hx.symm⟩
  have hxr : x ∈ c.q ⁻¹' (c.C.surface ∩ boundary 3 X) := by
    rw [mem_preimage, hx]
    exact hrimz
  rcases c.vertices_old_rim ⟨c.vertices_rim ⟨hxt, hxr⟩, hxr⟩ with h | h
  · rw [mem_preimage, hx] at h
    exact .inl (st.vertices_cover h)
  · rw [c.sides_eq, mem_preimage, hx] at h
    rcases h with h | h
    · obtain ⟨u, hu⟩ := st.exists_side z h
      exact .inl (mem_iUnion.2 ⟨u, hu ▸ mem_connectedComponentIn (F := p ⁻¹' m.sides) h⟩)
    · exact .inr h

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] in
/-- The face at a position is at its time. -/
theorem height_seat (y : G × Pos) : P.height (((y, false), false), false) = P.time y := by
  rw [P.height_eq, show subTime (S := S) (hb := hb) (((y, false), false), false) 0 = 0 by
    norm_num [subTime], P.rimTime_zero]

/-- It touches the label of its position alone. -/
theorem rimTouch_seat (hX : IsTopologicalManifold 3 X) (y : G × Pos)
    (t : F ⊕ NewSideLine c p) :
    τ.rimTouch S hb hrim hrv hp hbd hX t (((y, false), false), false) ↔
      t = τ.rimLabel S hb hrim hrv hp hbd hX y :=
  touches_centre (fineBoundary_injective (liftedRegion τ S hb).fineRegion.isBoundary) y

include hrim hrv hbd in
omit [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] in
/-- The rung of the end of a trace starts at its corner. -/
theorem lowEnd_seat [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W]
    (hX : IsTopologicalManifold 3 X) {y : G × Pos} (hy : ∃ s ∈ τ.T, b y.2 ∈ s) :
    P.lowEnd (τ.rimLabel S hb hrim hrv hp hbd hX) (τ.rimLabel S hb hrim hrv hp hbd hX y)
      (((y, false), false), false) = 0 := by
  rw [lowEnd, if_pos rfl, P.back_eq_zero (P.seat_marked hrim hrv hbd hy)]
  simp

/-- A point of that rung is one of the segment. -/
theorem rungPoint_seat (hX : IsTopologicalManifold 3 X) {y : G × Pos}
    (hy : ∃ s ∈ τ.T, b y.2 ∈ s) (r : ℝ) :
    P.rungPoint (τ.rimLabel S hb hrim hrv hp hbd hX) (τ.rimLabel S hb hrim hrv hp hbd hX y)
      (((y, false), false), false) r = P.chart (P.foot y) (r * P.time y, r) := by
  simp only [rungPoint, P.lowEnd_seat hrim hrv hbd hX hy, P.height_seat, mul_zero, zero_add]

/-- **The rung of the end of a trace is the segment of the trace.** -/
theorem rung_seat_subset (hX : IsTopologicalManifold 3 X) {y : G × Pos}
    (hy : ∃ s ∈ τ.T, b y.2 ∈ s) :
    P.rung (τ.rimLabel S hb hrim hrv hp hbd hX) (τ.rimLabel S hb hrim hrv hp hbd hX y)
      (((y, false), false), false) ⊆ P.traceLifts := by
  rw [P.rung_eq]
  rintro _ ⟨r, hr, rfl⟩
  rw [P.rungPoint_seat hrim hrv hbd hX hy r]
  exact P.chart_seat_mem_traceLifts hy hr

/-- **A rung to a face on the traces is on them.** -/
theorem rung_subset_traceLifts (hX : IsTopologicalManifold 3 X) {t : F ⊕ NewSideLine c p}
    {x : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x)
    (hq : (liftedRegion τ S hb).faceBoundary x ∈ (liftedRegion τ S hb).fineRegion.traceSet ()) :
    P.rung (τ.rimLabel S hb hrim hrv hp hbd hX) t x ⊆ P.traceLifts := by
  obtain ⟨y, rfl, e, he, hye⟩ := (liftedRegion τ S hb).position_of_mem_trace
    (fun y => rim_edge_notMem_traceEdges (S := S) (hb := hb) hrim () y) hq
  obtain rfl := (rimTouch_seat hrim hrv hbd hX y t).1 h
  exact P.rung_seat_subset hrim hrv hbd hX ⟨_, he.1, Finset.mem_image_of_mem Prod.snd hye⟩

/-- **A rung on the traces between its ends runs to the end of a trace.** -/
theorem exists_seat_of_rungPoint_mem (hX : IsTopologicalManifold 3 X) {t : F ⊕ NewSideLine c p}
    {x : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hmem : P.rungPoint (τ.rimLabel S hb hrim hrv hp hbd hX) t x s ∈ P.traceLifts) :
    ∃ y : G × Pos, (∃ e ∈ τ.T, b y.2 ∈ e) ∧ x = (((y, false), false), false) ∧
      t = τ.rimLabel S hb hrim hrv hp hbd hX y := by
  rcases hmem with ⟨u, hu, e⟩ | hmem
  · refine absurd ?_ (P.rungPoint_off hrim hrv hbd (label := τ.rimLabel S hb hrim hrv hp hbd hX)
      (t := t) (x := x) hs).2
    rw [← e, ← P.base.image_pushMap P.collar]
    exact mem_image_of_mem _ (P.preimage_trace_subset_support hu)
  obtain ⟨y, hy, _, ⟨r, hr, rfl⟩, e⟩ := mem_iUnion₂.1 hmem
  obtain ⟨rfl, rfl⟩ := P.rungPoint_inj hrim hrv hbd hX h
    ((rimTouch_seat hrim hrv hbd hX y _).2 rfl) hs hr
    (e.symm.trans (P.rungPoint_seat hrim hrv hbd hX hy r).symm)
  exact ⟨y, hy, rfl, rfl⟩

/-- **A rung on the traces between its ends is the segment of one.** -/
theorem rung_subset_of_rungPoint_mem (hX : IsTopologicalManifold 3 X) {t : F ⊕ NewSideLine c p}
    {x : (liftedRegion τ S hb).fineRegion.Pos × Bool}
    (h : τ.rimTouch S hb hrim hrv hp hbd hX t x) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hmem : P.rungPoint (τ.rimLabel S hb hrim hrv hp hbd hX) t x s ∈ P.traceLifts) :
    P.rung (τ.rimLabel S hb hrim hrv hp hbd hX) t x ⊆ P.traceLifts := by
  obtain ⟨y, hy, rfl, rfl⟩ := P.exists_seat_of_rungPoint_mem hrim hrv hbd hX h hs hmem
  exact P.rung_seat_subset hrim hrv hbd hX hy

include hrim hrv hbd in
/-- **A vertex of the cut manifold over the surface off the rim is a pushed inner vertex.** -/
theorem exists_inner_of_vertex {z : LiftedCut c.q p} (hv : z.1.1 ∈ m'.vertices)
    (hz : p z.1.2 ∈ c.C.surface \ boundary 3 X) :
    ∃ u : G × τ.Vertex, u.2 ∉ range b ∧ z.1.2 = P.drawing.point
      (oldVertex (oldVertex (oldVertex u)) : (liftedRegion τ S hb).Face) := by
  have hAB : z.1.1 ∈ c.A ∪ c.B := c.splitting.preimage_eq.subset
    (show c.q z.1.1 ∈ c.C.surface from z.2.symm ▸ hz.1)
  rcases P.vertices_eq z.1.2 ⟨_, ⟨hv, hAB⟩, z.2⟩ with ⟨u, hu, he⟩ | ⟨y, -, he⟩
  · refine ⟨u, hu, ?_⟩
    rw [← he, ← S.drawing_point hp u, ← Drawing.point_oldVertex (S.drawing hp),
      ← Drawing.point_oldVertex (S.drawing hp).subdivide,
      ← Drawing.point_oldVertex (S.drawing hp).subdivide.subdivide]
    rfl
  · rw [← he, P.rimPoint_eq] at hz
    exact absurd (P.bottom_mem_rim hrim hrv hbd (P.foot y) (P.time y)).2 hz.2

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
