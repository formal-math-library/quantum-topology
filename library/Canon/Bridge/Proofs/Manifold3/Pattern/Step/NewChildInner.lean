/-
The regions of a child inside a pushed pattern.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildOverSurface
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewChildSurface
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewInner
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceSpare

/-!
# Regions of a child inside a pushed pattern

The pushed rim is in the web of a child, so a region of the child at a point of the pushed surface
stays on it and is what lies over a region of the pushed pattern without the deleted edges.  It is
the region of a cell of new faces at points, and each such cell has one of them.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.child_inner_region`: **the cell of a region inside**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_child_inner`: every cell has one.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.child_inner_unique`: and only one.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  Cut.Triangulation.Pushed.decEq

/-- An injective view that keeps adjacency in a cell takes it to a cell. -/
theorem IsCell.image {F F' : Type} {D : SimpleGraph F} {D' : SimpleGraph F'} {s : Set F}
    (hs : IsCell D s) (g : F → F') (hg : InjOn g s)
    (hadj : ∀ a ∈ s, ∀ b ∈ s, (D'.Adj (g a) (g b) ↔ D.Adj a b)) : IsCell D' (g '' s) := by
  rcases hs with ⟨a, b, c, hab, hbc, hca, rfl⟩ | ⟨a, b, c, d, hsq, rfl⟩
  · exact .inl ⟨g a, g b, g c, (hadj a (by simp) b (by simp)).2 hab,
      (hadj b (by simp) c (by simp)).2 hbc, (hadj c (by simp) a (by simp)).2 hca,
      by simp [image_insert_eq, image_singleton]⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hsq
    exact .inr ⟨g a, g b, g c, g d, ⟨(hadj a (by simp) b (by simp)).2 h₁,
      (hadj b (by simp) c (by simp)).2 h₂, (hadj c (by simp) d (by simp)).2 h₃,
      (hadj d (by simp) a (by simp)).2 h₄, fun e => h₅ (hg (by simp) (by simp) e),
      fun e => h₆ (hg (by simp) (by simp) e), fun e => h₇ ((hadj a (by simp) c (by simp)).1 e),
      fun e => h₈ ((hadj b (by simp) d (by simp)).1 e)⟩,
      by simp [image_insert_eq, image_singleton]⟩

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
  {v : Canon.Piece (p w₀) c.C.surfaceᶜ}

/-- A new face at a point is at an end of the surface of the point. -/
theorem point_mem_region :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ (a : R.FaceAt v) {q}, R.base a.1 = .inr q → P.drawing.point q ∈ c.C.region hp w₀ v := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  rintro R ⟨k | ⟨l | q, s⟩, hv⟩ q' h
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inl_ne_inr
  obtain rfl := Sum.inr_injective h
  obtain ⟨e, he, hlev⟩ := P.point_drawing_mem w₀ q
  have hv' : (sideEdge ((liftedRegion τ S hb).faceLevel (S.plane hp w₀) q) s).1 = v := hv
  rw [hlev] at hv'
  refine c.C.pieceSet_subset_region hp w₀ ?_ he
  cases s
  exacts [.inl hv', .inr hv']

include hrim hrv hbd hX in
omit [ConnectedSpace X] in
/-- The band and the boundary meet the pushed pattern in edges of the rim. -/
theorem exists_rim_edge {z : W} (hz : z ∈ P.drawing.support)
    (hzB : z ∈ P.base.band P.collar ∪ p ⁻¹' boundary 3 X) :
    ∃ x, z ∈ P.drawing.cell {(liftedRegion τ S hb).faceBoundary x,
      (liftedRegion τ S hb).faceBoundary
        (doublePerm (liftedRegion τ S hb).fineRegion.next x)} := by
  rw [P.support_drawing hX] at hz
  rcases hzB with hzB | hzB
  · obtain ⟨x, y, hy, rfl⟩ := mem_iUnion.1 hzB |>.imp fun x hx => hx
    have h1 : y.2 = 1 := by_contra fun h =>
      P.base.bandChart_notMem_shrink P.collar ⟨hy.2.1, lt_of_le_of_ne hy.2.2 h⟩ hz
    exact mem_iUnion.1 ((P.rim_drawing hrim hrv hbd).symm.subset
      (mem_iUnion.2 ⟨x, mem_image_of_mem _ ⟨hy.1, h1⟩⟩))
  · exact absurd hzB (P.shrink_notMem_boundary hrim hrv hbd hz)

variable [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **A component of a child at a point of the pushed pattern** is over a component of the pushed
pattern off its graph. -/
theorem inner_component :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let A := (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web (R.graphAt v)
      (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ
    let A₀ := P.drawing.support \
      web R.faceGraph (fun q => {P.drawing.point q}) (fun q q' => P.drawing.cell {q, q'}) univ
    ∀ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ P.drawing.support →
      (y ∈ A ↔ y.1.1.2 ∈ A₀) ∧ (y ∈ A →
        connectedComponentIn A₀ y.1.1.2 ⊆ c.C.region hp w₀ v ∧
        connectedComponentIn A y = {u | u.1.1.2 ∈ connectedComponentIn A₀ y.1.1.2}) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link A A₀
  set Ω := P.drawing.support
  set lab := τ.rimLabel S hb hrim hrv hp hbd hX
  have hΩ : ∀ z ∈ Ω, p z ∈ c.C.surface ∧ p z ∉ boundary 3 X := fun z hz =>
    ⟨(P.drawing_support_subset hrim hrv hbd hz).1, (P.drawing_support_subset hrim hrv hbd hz).2.1⟩
  have hA : ∀ u : c.LiftedPiece hp w₀ v, u.1.1.2 ∈ Ω → (u ∈ A ↔ u.1.1.2 ∈ A₀) := by
    intro u hu
    have hiff := P.mem_web_child_iff hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse
      hideal u (hΩ _ hu).1 (hΩ _ hu).2
    refine ⟨fun hA => ⟨hu, fun h => hA.2 (hiff.2 ?_)⟩, fun hA => ⟨?_, fun h => hA.2 ?_⟩⟩
    · rcases h with h | h
      · obtain ⟨q, -, hq⟩ := mem_iUnion₂.1 h
        exact .inl ⟨q, hq⟩
      · simp only [mem_iUnion] at h
        obtain ⟨q, -, q', -, hqq, hq⟩ := h
        exact .inr (.inl ⟨q, q', hqq, hq⟩)
    · rw [c.preimage_boundary hp w₀]
      exact .inr (hΩ _ hu).1
    · rcases hiff.1 h with ⟨q, hq⟩ | ⟨q, q', hqq, hq⟩ | ⟨t, x, ht, hq⟩
      · exact .inl (mem_biUnion (mem_univ q) hq)
      · exact .inr (mem_biUnion (mem_univ q) (mem_biUnion (mem_univ q')
          (mem_iUnion.2 ⟨hqq, hq⟩)))
      · rw [P.rung_eq] at hq
        obtain ⟨s, hs, e⟩ := hq
        have hs1 : s = 1 := by
          by_contra hne
          rcases hs.1.eq_or_lt with rfl | h0
          · exact (hΩ _ hu).2 (c.labelPlace_subset_boundary st hbd t
              (e ▸ P.rungPoint_zero_mem hrim hrv hbd hX ht))
          · exact (P.rungPoint_off hrim hrv hbd ⟨h0, lt_of_le_of_ne hs.2 hne⟩).2
              (by rw [e, ← P.support_drawing hX]; exact hu)
        rw [hs1, P.rungPoint_one] at e
        exact .inl (mem_biUnion (mem_univ _) e.symm)
  intro y hy
  refine ⟨hA y hy, fun hyA => ?_⟩
  set C₀ := connectedComponentIn A₀ y.1.1.2
  have hC₀ : C₀ ⊆ A₀ := connectedComponentIn_subset _ _
  have hy₀ : y.1.1.2 ∈ C₀ := mem_connectedComponentIn ((hA y hy).1 hyA)
  have hreg : C₀ ⊆ c.C.region hp w₀ v := c.subset_region_of_surface hp w₀
    isPreconnected_connectedComponentIn (fun z hz => (hΩ z (hC₀ hz).1).1) hy₀
    (c.mem_region hp w₀ hX y)
  refine ⟨hreg, Subset.antisymm ?_ ?_⟩
  · have hc : Continuous fun u : c.LiftedPiece hp w₀ v => u.1.1.2 := by fun_prop
    set C := connectedComponentIn A y
    have hCA : C ⊆ A := connectedComponentIn_subset A y
    have hdisj : ∀ u ∈ C, u.1.1.2 ∈ Ω →
        u.1.1.2 ∉ P.base.band P.collar ∪ p ⁻¹' boundary 3 X := fun u hu huΩ hB => by
      obtain ⟨x, hx⟩ := P.exists_rim_edge hrim hrv hbd hX huΩ hB
      refine ((hA u huΩ).1 (hCA hu)).2 (.inr (mem_biUnion (mem_univ _) (mem_biUnion (mem_univ _)
        (mem_iUnion.2 ⟨R.adj_faceGraph_iff_fine.2 ?_, hx⟩))))
      exact (R.isConvexBoundary_faceGraph.adj_iff x _).2 (.inl rfl) |>
        SimpleGraph.deleteEdges_le _
    have hCΩ : ∀ u ∈ C, u.1.1.2 ∈ Ω := fun u hu => by
      by_contra hn
      obtain ⟨x, hxC, hx₁, hx₂⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
        ((fun u : c.LiftedPiece hp w₀ v => u.1.1.2) ⁻¹' Ω)
        ((fun u : c.LiftedPiece hp w₀ v => u.1.1.2) ⁻¹'
          (P.base.band P.collar ∪ p ⁻¹' boundary 3 X))
        (IsClosed.preimage hc (by
          rw [show Ω = _ from P.support_drawing hX]
          exact P.base.isClosed_support_shrink P.collar P.locallyFinite))
        (((P.base.isClosed_band P.collar P.locallyFinite).union
          (hbd.preimage hp.isCoveringMap.continuous)).preimage hc)
        (fun x hx => by
          have hxb : x ∈ {y : c.LiftedPiece hp w₀ v | p y.1.1.2 ∈ boundary 3 X ∪ c.C.surface} :=
            (c.preimage_boundary hp w₀).subset (hCA hx).1
          rcases hxb with h | h
          · exact .inr (.inr h)
          · rcases P.base.support_subset_shrink_union_band P.collar
              (P.support_base.symm.subset h) with h' | h'
            · exact .inl (show x.1.1.2 ∈ Ω by rw [show Ω = _ from P.support_drawing hX]; exact h')
            · exact .inr (.inl h'))
        ⟨y, mem_connectedComponentIn hyA, hy⟩
        ⟨u, hu, by
          have hub : u ∈ {y : c.LiftedPiece hp w₀ v | p y.1.1.2 ∈ boundary 3 X ∪ c.C.surface} :=
            (c.preimage_boundary hp w₀).subset (hCA hu).1
          rcases hub with h | h
          · exact .inr h
          · rcases P.base.support_subset_shrink_union_band P.collar
              (P.support_base.symm.subset h) with h' | h'
            · exact absurd (show u.1.1.2 ∈ Ω by
                rw [show Ω = _ from P.support_drawing hX]; exact h') hn
            · exact .inl h'⟩
      exact hdisj x hxC hx₁ hx₂
    intro u hu
    exact (isPreconnected_connectedComponentIn.image _ hc.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hyA))
      (image_subset_iff.2 fun x hx => (hA x (hCΩ x hx)).1 (hCA hx))
      (mem_image_of_mem _ hu)
  · exact (c.isPreconnected_preimage_region hp w₀ hX isPreconnected_connectedComponentIn
      hreg).subset_connectedComponentIn hy₀ fun u hu => (hA u (hC₀ hu).1).2 (hC₀ hu)

/-- The cell of a region of the pushed pattern in the child. -/
theorem inner_transfer :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ (s₀ : Set (liftedRegion τ S hb).Face) (U : Set W), IsCell R.faceGraph s₀ →
      IsCellRegion R.faceGraph (fun q => {P.drawing.point q})
        (fun q q' => P.drawing.cell {q, q'}) s₀ U → U ⊆ c.C.region hp w₀ v →
      ∃ s : Set (R.FaceAt v), IsCell (R.graphAt v) s ∧
        IsCellRegion (R.graphAt v)
          (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) s
          {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ U} ∧
        (∀ a, a ∈ s ↔ ∃ q ∈ s₀, R.base a.1 = .inr q) ∧
        ∀ q ∈ s₀, ∃ a ∈ s, R.base a.1 = .inr q := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link s₀ U hs hU hUv
  have hat : ∀ q, ∃ a : Option (R.FaceAt v),
      q ∈ s₀ → ∃ a' : R.FaceAt v, a = some a' ∧ R.base a'.1 = .inr q := fun q => by
    by_cases hq : q ∈ s₀
    · obtain ⟨z, hz, rfl⟩ := hU.meets_place q hq
      obtain ⟨n, hn, hnv⟩ := P.exists_faceAt hrim hrv hbd w₀ hX positive hpos hpos_act ideal
        hsparse hideal (closure_minimal hUv (c.C.isClosed_region hp w₀ v) hz)
      exact ⟨some ⟨.inr n, hnv⟩, fun _ => ⟨_, rfl,
        by show Sum.map Sum.inr id n.1 = _; rw [hn]; rfl⟩⟩
    · exact ⟨none, fun h => absurd h hq⟩
  choose g₀ hg₀ using hat
  obtain ⟨q₀, hq₀⟩ : s₀.Nonempty := by
    rcases hs with ⟨a, _, _, -, -, -, rfl⟩ | ⟨a, _, _, _, -, rfl⟩ <;> exact ⟨a, mem_insert a _⟩
  obtain ⟨a₀, -⟩ := hg₀ q₀ hq₀
  let g : (liftedRegion τ S hb).Face → R.FaceAt v := fun q => (g₀ q).getD a₀
  have hg : ∀ q ∈ s₀, R.base (g q).1 = .inr q := fun q hq => by
    obtain ⟨a, ha, hb'⟩ := hg₀ q hq
    show R.base ((g₀ q).getD a₀).1 = _
    rw [ha]
    exact hb'
  have hmem : ∀ a : R.FaceAt v, (a ∈ g '' s₀ ↔ ∃ q ∈ s₀, R.base a.1 = .inr q) := fun a =>
    ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, e ▸ hg q hq⟩, fun ⟨q, hq, e⟩ => ⟨q, hq, Subtype.ext
      (R.base_injective ((g q).2.trans a.2.symm) ((hg q hq).trans e.symm))⟩⟩
  have hadj : ∀ q ∈ s₀, ∀ q' ∈ s₀,
      ((R.graphAt v).Adj (g q) (g q') ↔ R.faceGraph.Adj q q') := fun q hq q' hq' => by
    refine R.childAdj_iff_model.trans ⟨fun h => ?_, fun h => ⟨(g q).2.trans (g q').2.symm, ?_⟩⟩
    · have := h.2
      rw [hg q hq, hg q' hq'] at this
      exact this
    · rw [hg q hq, hg q' hq']
      exact h
  have hlink : ∀ q ∈ s₀, ∀ q' ∈ s₀, st.childLink link (g q).1 (g q').1 =
      P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) (.inr q) (.inr q') := fun q hq q' hq' => by
    rw [P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal (g q).1
      (g q').1 (.inl (isRight_of_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
        (hg q hq))), hg q hq, hg q' hq']
    rfl
  have hpl : ∀ q ∈ s₀, st.childPlace place (g q).1 = {P.drawing.point q} := fun q hq => by
    rw [P.childPlace_newPlace, hg q hq]
    rfl
  refine ⟨g '' s₀, hs.image g (fun q hq q' hq' e => ?_) hadj,
    c.child_isCellRegion_over_surface hp w₀ hX hUv (D' := R.graphAt v)
      (P := fun a => st.childPlace place a.1) (L := fun a b => st.childLink link a.1 b.1)
      hU.isCompact_closure (fun z hz => ?_) ?_ ?_, hmem,
    fun q hq => ⟨g q, mem_image_of_mem g hq, hg q hq⟩⟩
  · exact Sum.inr_injective ((hg q hq).symm.trans (e ▸ hg q' hq'))
  · rcases hU.frontier_subset hz with h | h
    · obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 h
      exact .inl (mem_iUnion₂.2 ⟨g q, mem_image_of_mem g hq, (hpl q hq).symm.subset hzq⟩)
    · simp only [mem_iUnion] at h
      obtain ⟨q, hq, q', hq', hqq, hzq⟩ := h
      exact .inr (mem_iUnion₂.2 ⟨g q, mem_image_of_mem g hq, mem_iUnion₂.2 ⟨g q',
        mem_image_of_mem g hq', mem_iUnion.2 ⟨(hadj q hq q' hq').2 hqq,
          (hlink q hq q' hq').symm.subset
            (mem_iUnion.2 ⟨SimpleGraph.deleteEdges_le _ hqq, hzq⟩)⟩⟩⟩)
  · rintro _ ⟨q, hq, rfl⟩
    rw [hpl q hq]
    exact hU.meets_place q hq
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h z hz
    rw [hlink q hq q' hq'] at hz
    exact hU.link_subset q hq q' hq' ((hadj q hq q' hq').1 h) (mem_iUnion.1 hz).2

/-- **The region of a child at a point of the pushed pattern** is that of a cell of points and
stays on the pattern. -/
theorem child_inner_region :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let A := (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web (R.graphAt v)
      (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ
    ∀ y ∈ A, y.1.1.2 ∈ (P.base.shrink P.collar).support →
      ∃ s, IsCell (R.graphAt v) s ∧ IsCellRegion (R.graphAt v)
          (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) s
          (connectedComponentIn A y) ∧
        (∀ u ∈ connectedComponentIn A y,
          u.1.1.2 ∈ (P.base.shrink P.collar).support ∧ p u.1.1.2 ∈ c.C.surface) ∧
        ∀ a ∈ s, ∃ q, R.base a.1 = .inr q := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link A y hy hyS
  rw [← P.support_drawing hX] at hyS
  obtain ⟨hiff, hcomp⟩ := P.inner_component hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse
    hideal y hyS
  obtain ⟨hreg, hC⟩ := hcomp hy
  obtain ⟨s₀, hs₀, hU, hsub, -⟩ := exists_isCellRegion_inner P.drawing ideal Subset.rfl
    subset_union_left isClosed_empty P.locallyFiniteCells_drawing
    (liftedRegion τ S hb).subdivide.subdivide.subdivide.isBoundary
    (liftedRegion τ S hb).faceBoundary_ne_inner (by simp) inter_subset_left Subset.rfl hsparse
    (isClosedComplex_cliques _) hyS (hiff.1 hy).2
  obtain ⟨s, hs, hsU, hmem, -⟩ := P.inner_transfer hrim hrv hbd w₀ hX positive hpos hpos_act ideal
    hsparse hideal s₀ _ hs₀ hU hreg
  refine ⟨s, hs, hC.symm ▸ hsU, fun u hu => ?_, fun a ha => ?_⟩
  · rw [← P.support_drawing hX]
    have hu' := hsub (hC.subset hu)
    exact ⟨hu', (P.drawing_support_subset hrim hrv hbd hu').1⟩
  · obtain ⟨q, -, hq⟩ := (hmem a).1 ha
    exact ⟨q, hq⟩

/-- **Each cell of points of a child has a region on the pushed pattern.** -/
theorem exists_child_inner :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let A := (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web (R.graphAt v)
      (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ
    ∀ s, IsCell (R.graphAt v) s → (∀ a ∈ s, ∃ q, R.base a.1 = .inr q) →
      ∃ y ∈ A, y.1.1.2 ∈ (P.base.shrink P.collar).support ∧ IsCellRegion (R.graphAt v)
          (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) s
          (connectedComponentIn A y) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link A s hs hall
  obtain ⟨a₀, ha₀⟩ : s.Nonempty := by
    rcases hs with ⟨a, _, _, -, -, -, rfl⟩ | ⟨a, _, _, _, -, rfl⟩ <;> exact ⟨a, mem_insert a _⟩
  obtain ⟨q₀, hq₀⟩ := hall a₀ ha₀
  let g : R.FaceAt v → (liftedRegion τ S hb).Face := fun a =>
    Sum.elim (fun _ => q₀) id (R.base a.1)
  have hg : ∀ a ∈ s, R.base a.1 = .inr (g a) := fun a ha => by
    obtain ⟨q, hq⟩ := hall a ha
    show R.base a.1 = .inr (Sum.elim (fun _ => q₀) id (R.base a.1))
    rw [hq]
    rfl
  have hinj : InjOn g s := fun a ha a' ha' e => Subtype.ext (R.base_injective (a.2.trans a'.2.symm)
    ((hg a ha).trans ((congrArg Sum.inr e).trans (hg a' ha').symm)))
  have hs₀ : IsCell R.faceGraph (g '' s) := hs.image g hinj fun a ha a' ha' => by
    refine ⟨fun h => R.childAdj_iff_model.2 ⟨a.2.trans a'.2.symm, ?_⟩, fun h => ?_⟩
    · rw [hg a ha, hg a' ha']
      exact h
    · have := (R.childAdj_iff_model.1 h).2
      rw [hg a ha, hg a' ha'] at this
      exact this
  set wf := web R.faceGraph (fun q => {P.drawing.point q})
    (fun q q' => P.drawing.cell {q, q'}) univ
  obtain ⟨z, hz, hzw, hU⟩ := exists_region_inner P.drawing ideal (A := P.drawing.support)
    (w := wf) Subset.rfl
    subset_union_left isClosed_empty P.locallyFiniteCells_drawing
    (liftedRegion τ S hb).subdivide.subdivide.subdivide.isBoundary
    (liftedRegion τ S hb).faceBoundary_ne_inner (by simp) inter_subset_left Subset.rfl hsparse
    (isClosedComplex_cliques _) hs₀
  have hzU : z ∈ connectedComponentIn (P.drawing.support \ wf) z :=
    mem_connectedComponentIn ⟨hz, hzw⟩
  have hsurf : ∀ t ∈ P.drawing.support, p t ∈ c.C.surface := fun t ht =>
    (P.drawing_support_subset hrim hrv hbd ht).1
  have hclS : closure (connectedComponentIn (P.drawing.support \ wf) z) ⊆ p ⁻¹' c.C.surface :=
    closure_minimal (fun t ht => hsurf t (connectedComponentIn_subset _ _ ht).1)
      (c.C.isCompact.isClosed.preimage hp.isCoveringMap.continuous)
  obtain ⟨t, htU, rfl⟩ := hU.meets_place (g a₀) (mem_image_of_mem g ha₀)
  have hzv : z ∈ c.C.region hp w₀ v := c.subset_region_of_surface hp w₀
    isPreconnected_connectedComponentIn.closure hclS htU
    (P.point_mem_region hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a₀
      (hg a₀ ha₀)) (subset_closure hzU)
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  have hey : (e.symm ⟨z, hzv⟩).1.1.2 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzv⟩)
  have hyD : (e.symm ⟨z, hzv⟩).1.1.2 ∈ P.drawing.support := mem_of_eq_of_mem hey hz
  obtain ⟨hiff, hcomp⟩ := P.inner_component hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse
    hideal (e.symm ⟨z, hzv⟩) hyD
  have hyA : e.symm ⟨z, hzv⟩ ∈ A := hiff.2 (mem_of_eq_of_mem hey ⟨hz, hzw⟩)
  obtain ⟨hreg, hC⟩ := hcomp hyA
  rw [hey] at hreg hC
  obtain ⟨s', -, hsU, hmem, -⟩ := P.inner_transfer hrim hrv hbd w₀ hX positive hpos hpos_act ideal
    hsparse hideal _ _ hs₀ hU hreg
  have hss : s' = s := Set.ext fun a => (hmem a).trans ⟨fun ⟨_, ⟨a', ha', rfl⟩, hq⟩ =>
    (Subtype.ext (R.base_injective (a'.2.trans a.2.symm) ((hg a' ha').trans hq.symm)) : a' = a) ▸
      ha', fun ha => ⟨g a, mem_image_of_mem g ha, hg a ha⟩⟩
  refine ⟨_, hyA, (P.support_drawing hX).subset hyD, ?_⟩
  rw [hC, ← hss]
  exact hsU

/-- **A cell has only one region on the pushed pattern.** -/
theorem child_inner_unique :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let A := (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web (R.graphAt v)
      (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ
    ∀ s, IsCell (R.graphAt v) s → ∀ y ∈ A, ∀ y' ∈ A,
      y.1.1.2 ∈ (P.base.shrink P.collar).support → y'.1.1.2 ∈ (P.base.shrink P.collar).support →
      IsCellRegion (R.graphAt v)
          (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) s
          (connectedComponentIn A y) →
      IsCellRegion (R.graphAt v)
          (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) s
          (connectedComponentIn A y') →
      connectedComponentIn A y = connectedComponentIn A y' := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link A s hs y hy y' hy' hyS hyS' hr hr'
  set A₀ := P.drawing.support \
    web R.faceGraph (fun q => {P.drawing.point q}) (fun q q' => P.drawing.cell {q, q'}) univ
  -- the faces of the cell are the points at the closure
  have key : ∀ y ∈ A, y.1.1.2 ∈ (P.base.shrink P.collar).support →
      IsCellRegion (R.graphAt v)
          (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) s
          (connectedComponentIn A y) →
      connectedComponentIn A y = {u | u.1.1.2 ∈ connectedComponentIn A₀ y.1.1.2} ∧
      y.1.1.2 ∈ A₀ ∧ ∃ s₀, IsCell R.faceGraph s₀ ∧
        (∀ q, P.drawing.point q ∈ closure (connectedComponentIn A₀ y.1.1.2) → q ∈ s₀) ∧
        ∀ q, q ∈ s₀ ↔ ∃ a ∈ s, R.base a.1 = .inr q := by
    intro y hy hyS hr
    rw [← P.support_drawing hX] at hyS
    obtain ⟨hiff, hcomp⟩ := P.inner_component hrim hrv hbd w₀ hX positive hpos hpos_act ideal
      hsparse hideal y hyS
    obtain ⟨hreg, hC⟩ := hcomp hy
    obtain ⟨s₀, hs₀, hU, hsub, hpts⟩ := exists_isCellRegion_inner P.drawing ideal Subset.rfl
      subset_union_left isClosed_empty P.locallyFiniteCells_drawing
      (liftedRegion τ S hb).subdivide.subdivide.subdivide.isBoundary
      (liftedRegion τ S hb).faceBoundary_ne_inner (by simp) inter_subset_left Subset.rfl hsparse
      (isClosedComplex_cliques _) hyS (hiff.1 hy).2
    obtain ⟨s', hs', -, hmem, hall⟩ := P.inner_transfer hrim hrv hbd w₀ hX positive hpos hpos_act
      ideal hsparse hideal s₀ _ hs₀ hU hreg
    have hss : s = s' := IsCell.eq_of_subset hs hs' fun a ha => by
      obtain ⟨u, hu, hua⟩ := hr.meets_place a ha
      rw [hC, c.closure_preimage_region hp w₀ hX hreg] at hu
      have huD : u.1.1.2 ∈ P.drawing.support := closure_minimal hsub (by
        rw [P.support_drawing hX]
        exact P.base.isClosed_support_shrink P.collar P.locallyFinite) hu
      have hua' : u.1.1.2 ∈ st.childPlace place a.1 := hua
      rw [P.childPlace_newPlace] at hua'
      rcases hb' : R.base a.1 with t | q <;> rw [hb'] at hua'
      · exact absurd (c.labelPlace_subset_boundary st hbd t hua')
          (P.drawing_support_subset hrim hrv hbd huD).2.1
      · refine (hmem a).2 ⟨q, hpts q ?_, hb'⟩
        rw [← show u.1.1.2 = P.drawing.point q from hua']
        exact hu
    subst hss
    refine ⟨hC, hiff.1 hy, s₀, hs₀, hpts, fun q => ⟨hall q, fun ⟨a, ha, hq⟩ => ?_⟩⟩
    obtain ⟨q', hq', e⟩ := (hmem a).1 ha
    exact Sum.inr_injective (hq.symm.trans e) ▸ hq'
  obtain ⟨hC, hyA, s₀, hs₀, hpts, hmem⟩ := key y hy hyS hr
  obtain ⟨hC', hyA', s₁, -, hpts', hmem'⟩ := key y' hy' hyS' hr'
  have he : s₁ = s₀ := Set.ext fun q => (hmem' q).trans (hmem q).symm
  rw [hC, hC']
  refine congrArg (fun C : Set W => {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ C})
    (component_eq_of_cell P.drawing ideal Subset.rfl
    subset_union_left isClosed_empty P.locallyFiniteCells_drawing
    (liftedRegion τ S hb).subdivide.subdivide.subdivide.isBoundary
    (liftedRegion τ S hb).faceBoundary_ne_inner (by simp) inter_subset_left Subset.rfl hsparse
    (isClosedComplex_cliques _) hs₀ hyA.1 hyA.2 hyA'.1 hyA'.2 hpts (he ▸ hpts'))


end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
