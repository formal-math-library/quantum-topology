/-
The cells at an edge of two kept faces of a stage.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CrossedCount
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimCircles
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimTriangles
import Canon.Lemmas.Manifold3.Pattern.KeptCells

/-!
# The cells at an edge of two kept faces of a stage

Two adjacent faces of a stage cross at most one lifted surface together, and follow each other
once along its rim; then their two triangles are at its two ends and no square is at them.  Two
faces that follow each other without being adjacent are the two sides of a crossed cusp component,
so a common neighbour is opposite another one in a square.  In a square all four faces lie in one
piece, or one opposite pair is off the traces and the other follows each other along each lifted
surface that both cross.  So the cut region has two cells at each edge of two kept faces.

## Main results

* `Manifold3.Pattern.Stage.square_vertices`: the vertices of the faces of a square.
* `Manifold3.Pattern.Cut.Triangulation.square_changes`: their changes on the rim.
* `Manifold3.Pattern.Cut.Triangulation.kept_cells`: two cells at an edge of two kept faces.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F}

namespace Stage

variable (st : Stage m p G D) (c : Cut m m') (hp : Canon.IsUniversalCover p) [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W]
  (hX : IsTopologicalManifold 3 X) (w₀ : W)

omit [CompactSpace X] [ConnectedSpace X] [LocallyCompactSpace W] in
include hX in
/-- A face in a component of the patterned part off the traces is at the vertex of its piece. -/
theorem vertexSet_of_subset_component {u : F} {w : W}
    (hu : st.place u ⊆ connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) w) :
    ∃ k, c.C.vertexSet hp w₀ (st.place u) = {k} ∧
      connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) w ⊆ hp.pieceSet w₀ k := by
  have hb : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  obtain ⟨z, hz⟩ := st.place_nonempty u
  set K := connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) w
  have hoff : Disjoint K (p ⁻¹' c.C.surface) := disjoint_left.2 fun y hy hyS =>
    have hy' := connectedComponentIn_subset (p ⁻¹' (m.patterned \ m.traces)) w hy
    hy'.2 (c.rim_subset ⟨hyS, closure_minimal sdiff_subset hb hy'.1⟩)
  obtain ⟨k, hk⟩ := c.C.exists_subset_pieceSet_compl hp w₀ isPreconnected_connectedComponentIn
    hoff (hu hz)
  refine ⟨k, eq_singleton_iff_unique_mem.2 ⟨⟨z, hz, .inl (hk (hu hz))⟩, ?_⟩, hk⟩
  rintro v ⟨y, hy, hyv⟩
  rcases (c.C.mem_region_iff hp w₀).1 hyv with ⟨_, h⟩ | ⟨e, he, -⟩
  · exact h.symm.trans (hk (hu hy)).2
  · exact absurd he.1 (hk (hu hy)).1

/-- **The vertices of the faces of a square.**  All four faces are at one vertex, or two opposite
faces are off the traces, each at one vertex, and the other two are sides of one cusp component. -/
theorem square_vertices {a b d e : F} (h : IsSquare D a b d e) :
    letI := vertexAction c.C hp w₀ st.deck
    letI σ := st.skeleton c hp w₀ hX
    (∀ z, (a ∈ σ.S z ↔ b ∈ σ.S z) ∧ (a ∈ σ.S z → d ∈ σ.S z ∧ e ∈ σ.S z)) ∨
    ((∀ {z z'}, b ∈ σ.S z → b ∈ σ.S z' → z = z') ∧ (∀ {z z'}, e ∈ σ.S z → e ∈ σ.S z' → z = z') ∧
        ∃ w, st.place a ∪ st.place d ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w) ∨
    ((∀ {z z'}, a ∈ σ.S z → a ∈ σ.S z' → z = z') ∧ (∀ {z z'}, d ∈ σ.S z → d ∈ σ.S z' → z = z') ∧
        ∃ w, st.place b ∪ st.place e ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w) := by
  let := vertexAction c.C hp w₀ st.deck
  let σ := st.skeleton c hp w₀ hX
  have one : ∀ {u}, Disjoint (st.place u) (p ⁻¹' m.traces) → ∀ {z z'}, u ∈ σ.S z → u ∈ σ.S z' →
      z = z' := fun hu _ _ hz hz' => c.eq_of_mem_vertexSet_of_disjoint st hp w₀ hX hu hz hz'
  rcases st.square_cases a b d e h with ⟨w, hw⟩ | ⟨w, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
  · refine .inl fun z => ?_
    obtain ⟨z₀, hz₀⟩ := st.place_nonempty a
    obtain ⟨k, ha, hk⟩ := st.vertexSet_of_subset_component c hp hX w₀ (hw a (.inl rfl))
    have same : ∀ u, u = a ∨ u = b ∨ u = d ∨ u = e → (u ∈ σ.S z ↔ z = k) := fun u hu => by
      obtain ⟨k', hu', hk'⟩ := st.vertexSet_of_subset_component c hp hX w₀ (hw u hu)
      obtain rfl : k' = k :=
        (hk' (hw a (.inl rfl) hz₀)).2.symm.trans (hk (hw a (.inl rfl) hz₀)).2
      exact show z ∈ c.C.vertexSet hp w₀ (st.place u) ↔ z = k' by rw [hu']; exact mem_singleton_iff
    rw [same a (.inl rfl), same b (.inr (.inl rfl)), same d (.inr (.inr (.inl rfl))),
      same e (.inr (.inr (.inr rfl)))]
    exact ⟨Iff.rfl, fun h => ⟨h, h⟩⟩
  · obtain ⟨hb, he⟩ := disjoint_union_left.1 hd
    exact .inr (.inl ⟨one hb, one he, w, hs⟩)
  · obtain ⟨ha, hd⟩ := disjoint_union_left.1 hd
    exact .inr (.inr ⟨one ha, one hd, w, hs⟩)

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] in
/-- Two adjacent faces cross at most one lifted surface together. -/
theorem eq_of_adj_crossing {u v : F} (h : D.Adj u v) {e e' : Canon.Piece (p w₀) c.C.surface}
    (hu : (st.place u ∩ hp.pieceSet w₀ e).Nonempty)
    (hu' : (st.place u ∩ hp.pieceSet w₀ e').Nonempty)
    (hv : (st.place v ∩ hp.pieceSet w₀ e).Nonempty)
    (hv' : (st.place v ∩ hp.pieceSet w₀ e').Nonempty) : e = e' := by
  have point : ∀ {s : Set W} {z : W}, s = {z} → (s ∩ hp.pieceSet w₀ e).Nonempty →
      (s ∩ hp.pieceSet w₀ e').Nonempty → e = e' := by
    rintro _ z rfl ⟨_, rfl, hy⟩ ⟨_, rfl, hy'⟩
    exact hy.2.symm.trans hy'.2
  exact (st.adj_point u v h).elim (fun ⟨_, hs⟩ => point hs hu hu')
    fun ⟨_, hs⟩ => point hs hv hv'

include hX in
/-- **A common neighbour of two sides of a crossed cusp component** is opposite another face in a
square with them. -/
theorem exists_square_of_common_neighbour {u v q : F} {w : W} (hne : u ≠ v)
    (hu : st.place u ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    (hv : st.place v ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    {e : Canon.Piece (p w₀) c.C.surface} (hue : (st.place u ∩ hp.pieceSet w₀ e).Nonempty)
    (huq : D.Adj u q) (hvq : D.Adj v q) : ∃ d, IsSquare D u q v d := by
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have := c.locallyConnectedSpace_sides
  have := hp.simplyConnectedSpace
  have : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
  obtain ⟨-, -, honly, -⟩ := st.crossed_cusp c hp hX w₀ hne hu hv hue
  obtain ⟨t, ⟨htP, hte⟩, htb, htpat⟩ := st.exists_crossing_point c hp hX w₀ hu hue
  have htU : t ∈ p ⁻¹' boundary 3 X \ web D st.place st.link univ :=
    ⟨htb, fun h => htpat (st.web_subset univ h)⟩
  set r := connectedComponentIn (p ⁻¹' boundary 3 X \ web D st.place st.link univ) t
  have hr : r ∈ regions p D st.place st.link := ⟨t, htU, rfl⟩
  have htr : t ∈ r := mem_connectedComponentIn htU
  rcases st.region_cases r hr with ⟨s, hs, hcell⟩ | ⟨y, hy, hnc, hry⟩
  swap
  · refine absurd hvq (st.not_adj_of_not_isCompact c hp hX w₀ hne hu hv hue ?_ huq)
    rwa [connectedComponentIn_eq htP, ← connectedComponentIn_eq (hry.le htr).1]
  obtain ⟨a, b, x, y, hsq, rfl, hab, -, -⟩ :=
    c.exists_crossed_square st hp hr hs hcell htr hte.1
  obtain ⟨ha, hb⟩ := union_subset_iff.1 hab
  rw [← connectedComponentIn_eq htP] at ha hb
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := id hsq
  have hxy := fun h h' => st.isSurfacePattern.eq_or_eq_of_adj a x b y hsq q h h'
  rcases honly a ha with rfl | rfl <;> rcases honly b hb with rfl | rfl
  · exact absurd rfl h₅
  · rcases hxy huq hvq with rfl | rfl
    exacts [⟨y, hsq⟩, ⟨x, h₄.symm, h₃.symm, h₂.symm, h₁.symm, h₅, h₆.symm, h₇,
      fun h => h₈ h.symm⟩]
  · rcases hxy hvq huq with rfl | rfl
    exacts [⟨y, h₂.symm, h₁.symm, h₄.symm, h₃.symm, h₅.symm, h₆, fun h => h₇ h.symm, h₈⟩,
      ⟨x, h₃, h₄, h₁, h₂, h₅.symm, h₆.symm, fun h => h₇ h.symm, fun h => h₈ h.symm⟩]
  · exact absurd rfl h₅

end Stage

namespace Cut.Triangulation

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable [DecidableEq G] {c : Cut m m'} {st : Stage m p G D}
  (τ : c.Triangulation st.placeMarks) (S : LiftedSurface c.C st.deck τ.K τ.e) {Pos : Type}
  [Fintype Pos] {b : Pos → τ.Vertex} {next : Equiv.Perm Pos}
  (hb : IsBoundary (smallFaces τ.K) b next)
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hp : Canon.IsUniversalCover p) (hbd : IsClosed (boundary 3 X)) [T2Space X] [T2Space W]
  [LocallyPathConnectedSpace W] [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X]
  (w₀ : W) (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion τ S hb).Vert → (liftedRegion τ S hb).Vert →
    (liftedRegion τ S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion τ S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion τ S hb).act g u)
    ((liftedRegion τ S hb).act g v) ((liftedRegion τ S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)

/-- **The vertices of the faces of a square and the rim between them**: all at one vertex, or one
opposite pair is at one vertex each and the other follows each other wherever both cross. -/
theorem square_changes {a₁ a₂ a₃ a₄ : F} (hsq : IsSquare D a₁ a₂ a₃ a₄) :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let σ := st.skeleton c hp w₀ hX
    (∀ z, (a₁ ∈ σ.S z ↔ a₂ ∈ σ.S z) ∧ (a₁ ∈ σ.S z → a₃ ∈ σ.S z ∧ a₄ ∈ σ.S z)) ∨
    (∀ {z z'}, a₂ ∈ σ.S z → a₂ ∈ σ.S z' → z = z') ∧
        (∀ {z z'}, a₄ ∈ σ.S z → a₄ ∈ σ.S z' → z = z') ∧
        (∀ {x y}, σ.T.Adj x y → a₁ ∈ σ.S x → a₃ ∈ σ.S x → a₁ ∈ σ.S y → a₃ ∈ σ.S y → ∃ i,
          R.IsChange a₁ a₃ i ∧
            (R.plane (R.region.bd i) = (x, y) ∨ R.plane (R.region.bd i) = (y, x))) ∨
    (∀ {z z'}, a₁ ∈ σ.S z → a₁ ∈ σ.S z' → z = z') ∧
        (∀ {z z'}, a₃ ∈ σ.S z → a₃ ∈ σ.S z' → z = z') ∧
        ∀ {x y}, σ.T.Adj x y → a₂ ∈ σ.S x → a₄ ∈ σ.S x → a₂ ∈ σ.S y → a₄ ∈ σ.S y → ∃ i,
          R.IsChange a₂ a₄ i ∧
            (R.plane (R.region.bd i) = (x, y) ∨ R.plane (R.region.bd i) = (y, x)) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have := c.locallyConnectedSpace_sides
  intro R σ
  set Q := τ.liftedRim S hb hrim hrv hp hbd
  have hcut : ∀ {a d : F} {w : W}, a ≠ d →
      st.place a ∪ st.place d ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w →
      ∀ {x y}, (st.skeleton c hp w₀ hX).T.Adj x y → a ∈ (st.skeleton c hp w₀ hX).S x →
        d ∈ (st.skeleton c hp w₀ hX).S x → a ∈ (st.skeleton c hp w₀ hX).S y →
        d ∈ (st.skeleton c hp w₀ hX).S y →
        ∃ i, R.IsChange a d i ∧
          (R.plane (R.region.bd i) = (x, y) ∨ R.plane (R.region.bd i) = (y, x)) := by
    intro a d w hne hs x y hxy hax hdx hay hdy
    obtain ⟨e, he⟩ : ∃ e, ((c.C.minus e = x ∧ c.C.plus e = y) ∨
        (c.C.minus e = y ∧ c.C.plus e = x)) :=
      ((c.C.graph_adj_iff (IsSplitting.exists_nhds_loops_null hX)).1 hxy).elim
        (fun ⟨d, h⟩ => ⟨d, .inl h⟩) fun ⟨d, h⟩ => ⟨d, .inr h⟩
    have cross : ∀ {u : F}, u ∈ (st.skeleton c hp w₀ hX).S x →
        u ∈ (st.skeleton c hp w₀ hX).S y → (st.place u ∩ hp.pieceSet w₀ e).Nonempty := by
      intro u hx hy
      refine (st.mem_skeleton_ends_iff c hp w₀ hX u e).1 ?_
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hx, hy⟩, ⟨hy, hx⟩]
    obtain ⟨i, hi, hlab⟩ := Q.exists_label_next_of_cusp hp hX hbd w₀ hne hs
      (cross hax hay) (cross hdx hdy)
    refine ⟨i, hlab, ?_⟩
    show (c.C.minus (Q.piece hp w₀ i), c.C.plus (Q.piece hp w₀ i)) = (x, y) ∨
      (c.C.minus (Q.piece hp w₀ i), c.C.plus (Q.piece hp w₀ i)) = (y, x)
    rw [hi]
    exact he.imp (fun h => Prod.ext h.1 h.2) fun h => Prod.ext h.1 h.2
  rcases st.square_vertices c hp hX w₀ hsq with h | ⟨h₁, h₂, w, hw⟩ | ⟨h₁, h₂, w, hw⟩
  · exact .inl h
  · exact .inr (.inl ⟨h₁, h₂, hcut hsq.2.2.2.2.1 hw⟩)
  · exact .inr (.inr ⟨h₁, h₂, hcut hsq.2.2.2.2.2.1 hw⟩)

/-- **The cut region of a stage has two cells at each edge of two kept faces**, as soon as it has
one further common neighbour where the rim crosses a cusp. -/
theorem kept_cells :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    (∀ (n : R.New) (k k' : (st.skeleton c hp w₀ hX).Kept), k ≠ k' →
      R.newFaces.childAdj.Adj (.inl k) (.inr n) → R.newFaces.childAdj.Adj (.inl k') (.inr n) →
      ¬ D.Adj k.1.2 k'.1.2 →
      {d | R.newFaces.childAdj.Adj (.inl k) d ∧ R.newFaces.childAdj.Adj (.inl k') d}.encard = 2) →
    ∀ k k' : (st.skeleton c hp w₀ hX).Kept, R.newFaces.childAdj.Adj (.inl k) (.inl k') →
      {d | R.newFaces.childAdj.Adj (.inl k) d ∧ R.newFaces.childAdj.Adj (.inl k') d}.encard +
        {e : ((st.skeleton c hp w₀ hX).Kept ⊕ R.New) × ((st.skeleton c hp w₀ hX).Kept ⊕ R.New) |
          IsSquare R.newFaces.childAdj (.inl k) (.inl k') e.1 e.2}.encard = 2 := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have := c.locallyConnectedSpace_sides
  have hloc := IsSplitting.exists_nhds_loops_null hX
  intro R hcrossed
  set Q := τ.liftedRim S hb hrim hrv hp hbd
  have hsingle := τ.sameCycle_of_piece_eq S hb hrim hrv hp hbd w₀ hX
  have hline := Q.not_isCompact_line hp hX w₀ hsingle
  have harc := fun w hw => (c.rim_arc W p hp w hw).1
  -- a face at both ends of an edge crosses its surface
  have ends : ∀ {x y : Canon.Piece (p w₀) c.C.surfaceᶜ}, (c.C.graph (p w₀)).Adj x y →
      ∃ e, ((c.C.minus e = x ∧ c.C.plus e = y) ∨ (c.C.minus e = y ∧ c.C.plus e = x)) := by
    intro x y hxy
    exact ((c.C.graph_adj_iff hloc).1 hxy).elim (fun ⟨d, h⟩ => ⟨d, .inl h⟩)
      fun ⟨d, h⟩ => ⟨d, .inr h⟩
  have cross : ∀ {u : F} {x y e}, ((c.C.minus e = x ∧ c.C.plus e = y) ∨
      (c.C.minus e = y ∧ c.C.plus e = x)) → u ∈ (st.skeleton c hp w₀ hX).S x →
        u ∈ (st.skeleton c hp w₀ hX).S y → (st.place u ∩ hp.pieceSet w₀ e).Nonempty := by
    intro u x y e he hx hy
    refine (st.mem_skeleton_ends_iff c hp w₀ hX u e).1 ?_
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hx, hy⟩, ⟨hy, hx⟩]
  have hmemQ : ∀ {i : G × Pos} {u : F}, Q.label hp hX hbd i = .inl u →
      (st.place u ∩ hp.pieceSet w₀ (Q.piece hp w₀ i)).Nonempty := fun {i u} hi => by
    rw [← Q.piece_root hp hX hbd w₀ i]
    exact ⟨_, (Q.label_eq_inl_iff hp hX hbd).1 hi, Q.pt_mem_pieceSet hp w₀ _⟩
  refine R.kept_cells_of_parent ?_ ?_ ?_ ?_ ?_ st.isSurfacePattern.eq_or_eq_of_adj hcrossed
    st.isSurfacePattern.two_cells
  · intro u v x y hD hxy hux hvx huy hvy
    obtain ⟨e, he⟩ := ends hxy
    obtain ⟨hno, wm, wp, hN, h₁, h₂, h₃, h₄⟩ :=
      st.crossing_neighbours c hp hX harc hline w₀ hD (cross he hux huy) (cross he hvx hvy)
    refine ⟨hno, ?_⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨wm, wp, hN, h₁, h₂, h₃, h₄⟩
    · exact ⟨wp, wm, hN.trans (Set.pair_comm wm wp), h₃, h₄, h₁, h₂⟩
  · intro u v x y y' hD hxy hxy' hux hvx huy hvy huy' hvy'
    obtain ⟨e, he⟩ := ends hxy
    obtain ⟨e', he'⟩ := ends hxy'
    obtain rfl := st.eq_of_adj_crossing c hp w₀ hD (cross he hux huy) (cross he' hux huy')
      (cross he hvx hvy) (cross he' hvx hvy')
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases he' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    exacts [h₂.symm.trans h₄, absurd (h₁.symm.trans h₃) hxy'.ne,
      absurd (h₂.symm.trans h₄) hxy'.ne, h₁.symm.trans h₃]
  · intro u v w w' hne h h' hP
    exact Q.eq_of_change hp hX hbd w₀ hsingle hne h h'
      (c.C.ends_injective hloc (congrArg Prod.fst hP) (congrArg Prod.snd hP))
  · intro u w v i hne hna hi huv hwv _
    obtain ⟨z, hz, hue⟩ : ∃ z, st.place u ∪ st.place w ⊆
        p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) z ∧
        ∃ e, (st.place u ∩ hp.pieceSet w₀ e).Nonempty := by
      rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain ⟨z, hz⟩ := Q.exists_cusp_of_label_next hp hX hbd h₁ h₂ hne hna
        exact ⟨z, hz, _, hmemQ h₁⟩
      · obtain ⟨z, hz⟩ := Q.exists_cusp_of_label_next hp hX hbd h₁ h₂ hne.symm fun h => hna h.symm
        exact ⟨z, union_comm _ _ ▸ hz, _, hmemQ h₂⟩
    obtain ⟨e, hue⟩ := hue
    exact st.exists_square_of_common_neighbour c hp hX w₀ hne (subset_union_left.trans hz)
      (subset_union_right.trans hz) hue huv hwv
  · intro a b d e hsq
    exact τ.square_changes S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
      hsq

end Cut.Triangulation

end Manifold3.Pattern

end
