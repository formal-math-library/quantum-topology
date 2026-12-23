/-
The links at the new faces of a cut region over a pushed pattern.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewPlaceArcs
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildLink
import Canon.Lemmas.Manifold3.Pattern.CutRegionModel

/-!
# Links at new faces over a pushed pattern

Seen on the surface, neighbours in a child one of which is new are neighbours there, and at one
vertex the view is injective.  So the links at new faces are arcs on the lifted surface of their
edge, and in one child they meet places, each other and the kept links only at their ends, the
kept ones lying in the boundary.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.disjoint_newPlace`: places of new faces.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.newLink_arc`,
  `Manifold3.Pattern.Cut.Triangulation.Pushed.newLink_subset`: links of new faces.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.disjoint_newLink_place`,
  `Manifold3.Pattern.Cut.Triangulation.Pushed.disjoint_newLink`: they meet only at their ends.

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

/-- The place of a face of a child is that of what it is seen as. -/
theorem childPlace_newPlace :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a, st.childPlace place a = P.basePlace (R.base a) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  rintro R place (k | ⟨l | q, s⟩) <;> rfl

/-- A link at a new face is that of what the faces are seen as. -/
theorem childLink_newLink :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a b, (a.isRight ∨ b.isRight) → st.childLink link a b =
      P.linkAt (τ.rimLabel S hb hrim hrv hp hbd hX) (R.base a) (R.base b) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  rintro R link (k | n) (k' | n') h
  · simp at h
  all_goals rfl

/-- Neighbours one of which is new are neighbours on the surface. -/
theorem surfaceAdj_base :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a b, R.newFaces.childAdj.Adj a b → (a.isRight ∨ b.isRight) →
      SurfaceAdj (hp := hp) hrim hrv hbd hX (R.base a) (R.base b) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R a b hab hr
  have h := (R.childAdj_iff_model.1 hab).2
  rcases a with k | ⟨l | q, s⟩ <;> rcases b with k' | ⟨l' | q', s'⟩
  all_goals first
    | exact h
    | exact SimpleGraph.deleteEdges_le _ h
    | exact absurd (show false = true from h) Bool.false_ne_true
    | simp at hr

/-- **A new face has its own place at its vertex.** -/
theorem disjoint_newPlace :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a n, R.vertexAt a = (R.newEdge n).1 → a ≠ .inr n →
      Disjoint (st.childPlace place a) (place n) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place a n hv hne
  show Disjoint _ (st.childPlace place (.inr n))
  rw [P.childPlace_newPlace, P.childPlace_newPlace]
  exact P.disjoint_basePlace hrim hrv hbd fun e => hne (R.base_injective hv e)

/-- **The link at a new face is an arc from the one place to the other.** -/
theorem newLink_arc :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a n, R.newFaces.childAdj.Adj a (.inr n) → ∃ f : unitInterval → W, Continuous f ∧
      Function.Injective f ∧ range f = link a (.inr n) ∧ f ⁻¹' st.childPlace place a = {0} ∧
        f ⁻¹' place n = {1} := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link a n h
  obtain ⟨f, hc, hi, hr, h₀, h₁⟩ := P.linkAt_arc
    (surfaceAdj_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a _ h
      (.inr rfl))
  refine ⟨f, hc, hi, hr, ?_, ?_⟩
  · rw [P.childPlace_newPlace]
    exact h₀
  · show f ⁻¹' st.childPlace place (.inr n) = _
    rw [P.childPlace_newPlace]
    exact h₁

omit [Fintype Pos] [T2Space X] [LocallyPathConnectedSpace W] [LocallyCompactSpace W]
  [CompactSpace X] [ConnectedSpace X] in
/-- Links on the surface are over the surface. -/
theorem linkAt_subset_surface (label : G × Pos → F ⊕ NewSideLine c p)
    (a a' : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face) :
    P.linkAt label a a' ⊆ p ⁻¹' c.C.surface := by
  have rung : ∀ t x, P.rung label t x ⊆ p ⁻¹' c.C.surface := fun t x => by
    rw [← P.support_base, rung, image_image]
    rintro _ ⟨s, hs, rfl⟩
    exact P.base.band_subset_support P.collar (P.base.bandChart_mem_band P.collar _ hs)
  rcases a with t | q <;> rcases a' with t' | q'
  · exact empty_subset _
  · exact iUnion₂_subset fun x _ => rung _ x
  · exact iUnion₂_subset fun x _ => rung _ x
  · refine iUnion_subset fun h => (P.cell_subset_shrink (.inl (pair_mem_cliques h))).trans ?_
    rw [← P.support_base, ← P.base.image_pushMap P.collar]
    exact (P.base.mapsTo_pushMap P.collar).image_subset

/-- **The link at a new face is on the lifted surface of its edge.** -/
theorem newLink_subset :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a n, R.newFaces.childAdj.Adj a (.inr n) →
      link a (.inr n) ⊆ p ⁻¹' c.C.surface ∩ c.C.region hp w₀ (R.newEdge n).1 := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R link a n h
  have hS := surfaceAdj_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a _ h
    (.inr rfl)
  obtain ⟨f, hc, -, hr, h₀, h₁⟩ := P.linkAt_arc hS
  have hsub : link a (.inr n) ⊆ p ⁻¹' c.C.surface := P.linkAt_subset_surface _ _ _
  refine subset_inter hsub ?_
  obtain ⟨q, r, s, hsr, hsv, hq⟩ : ∃ (q : (liftedRegion τ S hb).Face)
      (r : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face) (s : Bool),
      r = .inr q ∧
        (sideEdge ((liftedRegion τ S hb).faceLevel (S.plane hp w₀) q) s).1 = (R.newEdge n).1 ∧
        (R.base a = r ∨ R.base (.inr n) = r) := by
    obtain ⟨l | q, s⟩ := n
    · rcases a with k | ⟨l' | q', s'⟩
      · exact hS.elim
      · exact hS.elim
      · exact ⟨q', _, s', rfl, congrArg Prod.fst
          (R.newEdge_eq_of_adj (R.newFaces.childAdj_inr_inr.1 h)), .inl rfl⟩
    · exact ⟨q, _, s, rfl, rfl, .inr rfl⟩
  subst hsr
  obtain ⟨e, hqe, hlev⟩ := P.point_drawing_mem w₀ q
  have hmem : P.drawing.point q ∈ link a (.inr n) := by
    refine hr.subset ?_
    rcases hq with hq | hq
    · rw [hq] at h₀
      exact ⟨0, (h₀.symm.subset (mem_singleton _) : f 0 ∈ ({P.drawing.point q} : Set W))⟩
    · rw [hq] at h₁
      exact ⟨1, (h₁.symm.subset (mem_singleton _) : f 1 ∈ ({P.drawing.point q} : Set W))⟩
  have hpre : IsPreconnected (link a (.inr n)) := by
    rw [show link a (.inr n) = range f from hr.symm]
    exact isPreconnected_range hc
  refine (c.C.subset_pieceSet_of_isPreconnected hp w₀ hpre hsub ⟨_, hmem, hqe⟩).trans
    (c.C.pieceSet_subset_region hp w₀ ?_)
  rw [hlev] at hsv
  cases s
  exacts [.inl hsv, .inr hsv]

include hrim hrv hbd in
omit [CompactSpace X] [ConnectedSpace X] in
/-- A place of what is seen on the surface is off the places of kept faces and links. -/
theorem notMem_patterned_of_basePlace {z : W}
    {a : (F ⊕ NewSideLine c p) ⊕ (liftedRegion τ S hb).Face} (ha : ∀ u, a ≠ .inl (.inl u))
    (hz : z ∈ P.basePlace a) : p z ∉ m.patterned := fun hpat => by
  rcases a with (u | ⟨l, w, hw, rfl⟩) | q
  · exact ha u rfl
  · exact c.notMem_newSides hp hpat (connectedComponentIn_subset _ _ hz : z ∈ p ⁻¹' c.newSides)
  · obtain rfl : z = P.drawing.point q := hz
    exact P.shrink_notMem_boundary hrim hrv hbd (P.cell_subset_shrink
      (.inr (Finset.card_singleton q)) (P.point_mem_cell q (Finset.mem_singleton_self q)))
      (closure_minimal sdiff_subset hbd hpat)

/-- **A link and a place of one child, one of the three faces new, meet only at the ends.** -/
theorem disjoint_newLink_place :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a b d, R.newFaces.childAdj.Adj a b → R.vertexAt d = R.vertexAt a →
      (a.isRight ∨ b.isRight ∨ d.isRight) →
      Disjoint (st.childLink link a b \ (st.childPlace place a ∪ st.childPlace place b))
        (st.childPlace place d) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link a b d hab _ hr
  by_cases h : a.isRight ∨ b.isRight
  · rw [P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a b h,
      P.childPlace_newPlace, P.childPlace_newPlace, P.childPlace_newPlace]
    exact P.disjoint_inside_place
      (surfaceAdj_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a b hab h) _
  rcases a with k | n <;> [skip; simp at h]
  rcases b with k' | n' <;> [skip; simp at h]
  rcases d with k'' | ⟨l, s⟩ <;> [simp at hr; skip]
  refine disjoint_left.2 fun z hz hd => ?_
  rw [P.childPlace_newPlace] at hd
  refine P.notMem_patterned_of_basePlace hrim hrv hbd (fun u e => ?_) hd
    (st.link_subset _ _ (R.newFaces.childAdj_inl_inl.1 hab).2 hz.1)
  rcases l with l | q
  · exact Sum.inr_ne_inl (Sum.inl_injective e)
  · exact Sum.inr_ne_inl e

/-- **Two links of one child, one at a new face, meet only at the ends.** -/
theorem disjoint_newLink :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ a b a' b', R.newFaces.childAdj.Adj a b → R.newFaces.childAdj.Adj a' b' →
      R.vertexAt a = R.vertexAt a' → s(a, b) ≠ s(a', b') →
      (a.isRight ∨ b.isRight ∨ a'.isRight ∨ b'.isRight) →
      Disjoint (st.childLink link a b \ (st.childPlace place a ∪ st.childPlace place b))
        (st.childLink link a' b' \ (st.childPlace place a' ∪ st.childPlace place b')) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link a b a' b' hab hab' hv hne hr
  have old : ∀ a b, R.newFaces.childAdj.Adj a b → ¬ (a.isRight ∨ b.isRight) →
      st.childLink link a b ⊆ p ⁻¹' boundary 3 X := by
    rintro (k | n) (k' | n') hab h <;> [skip; simp at h; simp at h; simp at h]
    exact (st.link_subset _ _ (R.newFaces.childAdj_inl_inl.1 hab).2).trans
      (preimage_mono (closure_minimal sdiff_subset hbd))
  have new : ∀ a b, R.newFaces.childAdj.Adj a b → (a.isRight ∨ b.isRight) → ∀ z ∈
      st.childLink link a b \ (st.childPlace place a ∪ st.childPlace place b),
        p z ∉ boundary 3 X := fun a b hab h z hz => by
    rw [P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a b h,
      P.childPlace_newPlace, P.childPlace_newPlace] at hz
    exact (P.inside_cases
      (surfaceAdj_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a b hab h)
      hz).1
  by_cases h : a.isRight ∨ b.isRight <;> by_cases h' : a'.isRight ∨ b'.isRight
  · rw [P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a b h,
      P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a' b' h',
      P.childPlace_newPlace, P.childPlace_newPlace, P.childPlace_newPlace, P.childPlace_newPlace]
    refine P.disjoint_inside
      (surfaceAdj_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a b hab h)
      (surfaceAdj_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a' b' hab'
        h') fun e => hne ?_
    have hv' : R.vertexOf a = R.vertexOf a' := hv
    have ha : R.vertexOf a = R.vertexOf b := (R.childAdj_iff_model.1 hab).1
    have hb : R.vertexOf a' = R.vertexOf b' := (R.childAdj_iff_model.1 hab').1
    rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [R.base_injective hv' e₁, R.base_injective (ha.symm.trans (hv'.trans hb)) e₂]
    · rw [R.base_injective (hv'.trans hb) e₁, R.base_injective (ha.symm.trans hv') e₂]
      exact Sym2.eq_swap
  · exact disjoint_left.2 fun z hz hz' => new a b hab h z hz (old a' b' hab' h' hz'.1)
  · exact disjoint_left.2 fun z hz hz' => new a' b' hab' h' z hz' (old a b hab h hz.1)
  · tauto

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
