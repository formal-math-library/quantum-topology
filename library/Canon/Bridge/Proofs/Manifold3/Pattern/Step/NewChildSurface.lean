/-
The web of a child over the surface, for the new faces over a pushed pattern.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildCrossed
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceBasic
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceLinks

/-!
# The web of a child over the surface

At a vertex beside a lifted surface a face of the pushed pattern on it is a new face, and a label
that touches it is a kept face or a line there.  So off the boundary of the parent the web of the
child over the surface consists of the pushed points, the pushed edges that are not deleted and
the rungs.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_faceAt`: **faces at their vertices**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_labelFace`: **labels at their vertices**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.mem_web_child_iff`: **the web over the surface**.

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

omit [DecidableEq G] in
/-- A connected set over the surface at a closed region lies in it. -/
theorem Cut.subset_region_of_surface [LocallyPathConnectedSpace W] (c : Cut m m')
    (hp : Canon.IsUniversalCover p) (w₀ : W) {v : Canon.Piece (p w₀) c.C.surfaceᶜ} {J : Set W}
    (hJ : IsPreconnected J) (hJS : J ⊆ p ⁻¹' c.C.surface) {z : W} (hz : z ∈ J)
    (hzv : z ∈ c.C.region hp w₀ v) : J ⊆ c.C.region hp w₀ v :=
  (hJ.subset_connectedComponentIn hz hJS).trans
    (c.surface_component_subset_region hp w₀ (hJS hz) hzv)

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

/-- **A face of the pattern at a vertex is a new face there.** -/
theorem exists_faceAt {q : (liftedRegion τ S hb).Face}
    (hq : P.drawing.point q ∈ c.C.region hp w₀ v) :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∃ n : R.New, n.1 = .inr q ∧ (R.newEdge n).1 = v := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R
  obtain ⟨e, he, hlev⟩ := P.point_drawing_mem w₀ q
  rcases c.C.eq_end_of_mem_region hp w₀ he hq with h | h
  · refine ⟨((.inr q, false) : R.New), rfl, ?_⟩
    show (sideEdge ((liftedRegion τ S hb).faceLevel (S.plane hp w₀) q) false).1 = v
    rw [hlev]
    exact h
  · refine ⟨((.inr q, true) : R.New), rfl, ?_⟩
    show (sideEdge ((liftedRegion τ S hb).faceLevel (S.plane hp w₀) q) true).1 = v
    rw [hlev]
    exact h

/-- **A label that touches a face at a vertex is a kept face or a line there.** -/
theorem exists_labelFace {q : (liftedRegion τ S hb).Face}
    (hq : P.drawing.point q ∈ c.C.region hp w₀ v) :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ t, R.TouchAt t q → ∃ a : R.FaceAt v,
      R.base a.1 = .inl t ∧ st.childPlace place a.1 = c.labelPlace st t := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place t ht
  obtain ⟨⟨a, s⟩, hn, hv⟩ :=
    P.exists_faceAt hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hq
  simp only at hn
  subst hn
  rcases t with u | l
  · have hT : R.Touch u ((.inr q, s) : R.New) := ⟨q, rfl, ht⟩
    refine ⟨⟨.inl ⟨(v, u), ?_⟩, rfl⟩, rfl, rfl⟩
    have := (R.mem_of_touch hT).1
    rwa [show (R.newEdge ((.inr q, s) : R.New)).1 = v from hv] at this
  · refine ⟨⟨.inr ((.inl l, s) : R.New), ?_⟩, rfl, rfl⟩
    show (sideEdge (R.surfaceLevel (.inl l)) s).1 = v
    rw [R.surfaceLevel_eq_of_adj (show R.surfaceGraph.Adj (.inl l) (.inr q) from ht)]
    exact hv

/-- A face of a child seen as a face of the pattern is new. -/
theorem isRight_of_base :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ {a : (st.skeleton c hp w₀ hX).Kept ⊕ R.New} {q}, R.base a = .inr q → a.isRight := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  rintro R (k | n) q h
  · exact absurd h Sum.inl_ne_inr
  · rfl

variable [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **Off the boundary of the parent the web of a child over the surface** consists of the pushed
points, the pushed edges that are not deleted and the rungs. -/
theorem mem_web_child_iff :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ y : c.LiftedPiece hp w₀ v, p y.1.1.2 ∈ c.C.surface → p y.1.1.2 ∉ boundary 3 X →
      (y ∈ web (R.graphAt v)
          (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ ↔
        (∃ q, y.1.1.2 = P.drawing.point q) ∨
          (∃ q q', R.faceGraph.Adj q q' ∧ y.1.1.2 ∈ P.drawing.cell {q, q'}) ∨
          ∃ t x, τ.rimTouch S hb hrim hrv hp hbd hX t x ∧
            y.1.1.2 ∈ P.rung (τ.rimLabel S hb hrim hrv hp hbd hX) t x) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link y hyS hyb
  have hyv : y.1.1.2 ∈ c.C.region hp w₀ v := c.mem_region hp w₀ hX y
  constructor
  · rintro (h | h)
    · obtain ⟨a, -, ha⟩ := mem_iUnion₂.1 h
      have ha' : y.1.1.2 ∈ st.childPlace place a.1 := ha
      rw [P.childPlace_newPlace] at ha'
      rcases hb' : R.base a.1 with t | q <;> rw [hb'] at ha'
      · exact absurd (c.labelPlace_subset_boundary st hbd t ha') hyb
      · exact .inl ⟨q, ha'⟩
    simp only [mem_iUnion] at h
    obtain ⟨a, -, d, -, had, hl⟩ := h
    have hl' : y.1.1.2 ∈ st.childLink link a.1 d.1 := hl
    have had' : R.newFaces.childAdj.Adj a.1 d.1 := had
    by_cases hr : a.1.isRight ∨ d.1.isRight
    · rw [P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a.1
        d.1 hr] at hl'
      have hm := (R.childAdj_iff_model.1 had').2
      have rungCase : ∀ {t q}, R.TouchAt t q →
          y.1.1.2 ∈ P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) (.inl t) (.inr q) →
          ∃ t x, τ.rimTouch S hb hrim hrv hp hbd hX t x ∧
            y.1.1.2 ∈ P.rung (τ.rimLabel S hb hrim hrv hp hbd hX) t x := by
        rintro t _ ⟨z, rfl, hz⟩ h
        exact ⟨t, _, ⟨z, rfl, hz⟩, P.linkAt_rim _ t _ ▸ h⟩
      rcases ha : R.base a.1 with t | q <;> rcases hd : R.base d.1 with t' | q' <;>
        rw [ha, hd] at hm hl'
      · exact (hl' : y.1.1.2 ∈ (∅ : Set W)).elim
      · exact .inr (.inr (rungCase hm hl'))
      · exact .inr (.inr (rungCase hm (P.linkAt_comm _ _ _ ▸ hl')))
      · exact .inr (.inl ⟨q, q', hm, (mem_iUnion.1 hl').2⟩)
    · obtain ⟨k | n, _⟩ := a <;> [skip; simp at hr]
      obtain ⟨k' | n', _⟩ := d <;> [skip; simp at hr]
      exact absurd (closure_minimal sdiff_subset hbd
        (st.link_subset _ _ (R.newFaces.childAdj_inl_inl.1 had').2 hl')) hyb
  · have face : ∀ {q}, P.drawing.point q ∈ c.C.region hp w₀ v →
        ∃ a : R.FaceAt v, R.base a.1 = .inr q := fun hq => by
      obtain ⟨n, hn, hv⟩ :=
        P.exists_faceAt hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hq
      exact ⟨⟨.inr n, hv⟩, by show Sum.map Sum.inr id n.1 = _; rw [hn]; rfl⟩
    have edge : ∀ {a d : R.FaceAt v} {A E}, R.base a.1 = A → R.base d.1 = .inr E →
        R.model.Adj A (.inr E) →
        y.1.1.2 ∈ P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) A (.inr E) →
        y ∈ web (R.graphAt v)
          (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ := by
      intro a d A E ha hd hadj hy
      have h : R.newFaces.childAdj.Adj a.1 d.1 :=
        R.childAdj_iff_model.2 ⟨a.2.trans d.2.symm, by rw [ha, hd]; exact hadj⟩
      refine .inr (mem_iUnion₂.2 ⟨a, mem_univ _, mem_iUnion₂.2 ⟨d, mem_univ _,
        mem_iUnion.2 ⟨h, ?_⟩⟩⟩)
      show y.1.1.2 ∈ st.childLink link a.1 d.1
      rw [P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a.1
        d.1 (.inr (isRight_of_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
          hd)), ha, hd]
      exact hy
    rintro (⟨q, hq⟩ | ⟨q, q', hqq, hy⟩ | ⟨t, x, ht, hy⟩)
    · obtain ⟨a, ha⟩ := face (hq ▸ hyv)
      refine .inl (mem_iUnion₂.2 ⟨a, mem_univ _, ?_⟩)
      show y.1.1.2 ∈ st.childPlace place a.1
      rw [P.childPlace_newPlace, ha]
      exact hq
    · have hfine := SimpleGraph.deleteEdges_le _ hqq
      have hy' : y.1.1.2 ∈ P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) (.inr q) (.inr q') :=
        mem_iUnion.2 ⟨hfine, hy⟩
      have hsub : P.drawing.cell {q, q'} ⊆ p ⁻¹' c.C.surface :=
        (subset_iUnion (fun _ => P.drawing.cell {q, q'}) hfine).trans
          (P.linkAt_subset_surface (τ.rimLabel S hb hrim hrv hp hbd hX) (.inr q) (.inr q'))
      have hreg := c.subset_region_of_surface hp w₀
        ((convex_weights _).isPreconnected.image _
          (P.drawing.continuousOn _ (.inl (pair_mem_cliques hfine)))) hsub hy hyv
      obtain ⟨a, ha⟩ := face (hreg (P.point_mem_cell q (Finset.mem_insert_self _ _)))
      obtain ⟨d, hd⟩ := face (hreg (P.point_mem_cell q'
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      exact edge ha hd hqq hy'
    · set lab := τ.rimLabel S hb hrim hrv hp hbd hX
      have hy' : y.1.1.2 ∈ P.linkAt lab (.inl t) (.inr ((liftedRegion τ S hb).faceBoundary x)) :=
        (P.linkAt_rim lab t x).symm ▸ hy
      have hsub : P.rungPoint lab t x '' Icc 0 1 ⊆ p ⁻¹' c.C.surface := by
        rw [← P.rung_eq, ← P.linkAt_rim lab t x]
        exact P.linkAt_subset_surface _ _ _
      have hreg := c.subset_region_of_surface hp w₀
        (isPreconnected_Icc.image _ (P.continuousOn_rungPoint lab t x)) hsub
        (P.rung_eq lab t x ▸ hy) hyv
      have hpt : P.drawing.point ((liftedRegion τ S hb).faceBoundary x) ∈ c.C.region hp w₀ v :=
        hreg ⟨1, ⟨zero_le_one, le_rfl⟩, P.rungPoint_one lab t x⟩
      obtain ⟨d, hd⟩ := face hpt
      obtain ⟨a, ha, -⟩ :=
        P.exists_labelFace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal hpt t ht
      exact edge ha hd ht hy'

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
