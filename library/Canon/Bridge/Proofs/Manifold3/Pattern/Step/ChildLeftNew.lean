/-
The left sides of a child at the links inside the cut surface.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildLeftInner
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildLeftSign
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewChildInner
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewWebFacts

/-!
# Left signs inside the cut surface

A traced link of two new faces of the pattern is not on the rim of the pushed pattern, as a trace
enters the band only at the middle of a position.  So near its middle each region of the child that
runs along it holds an open triangle of the pushed pattern on it, and the left clause there is the
one for that triangle.  With the rungs between lines and faces this is all the links of two new
faces.

## Main results

* `Manifold3.Pattern.Cut.Triangulation.Pushed.exists_triangle_region`: the triangle in a region.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation.isLeftSignAt_faces`: **the left clause
  at a link of two faces of the pattern**.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.Orientation.isLeftSignAt_of_isRight`: **at a link of
  two new faces**.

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
  {v : Canon.Piece (p w₀) c.C.surfaceᶜ}

/-- **A region along a traced link of two faces holds a triangle on it.** -/
theorem exists_triangle_region :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let pl := fun a : R.FaceAt v => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1}
    let ln := fun a a' : R.FaceAt v =>
      {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 a'.1}
    ∀ (a a' : R.FaceAt v) (q q' : (liftedRegion τ S hb).Face) (s : Set (R.FaceAt v)) C,
      R.base a.1 = .inr q → R.base a'.1 = .inr q' → (R.graphAt v).Adj a a' → a ∈ s → a' ∈ s →
      C ∈ regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (R.graphAt v) pl ln →
      IsCellRegion (R.graphAt v) pl ln s C →
      ln a a' ⊆ (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.traces →
      ∃ r, (liftedRegion τ S hb).fineRegion.graph.Adj q r ∧
        (liftedRegion τ S hb).fineRegion.graph.Adj q' r ∧
        {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ P.drawing.openCell {q, q', r}} ⊆ C := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link pl ln a a' q q' s C ha ha' had has ha's hC hcell htr
  have hright := isRight_of_base hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal ha
  have hm := (R.childAdj_iff_model.1 had).2
  rw [ha, ha'] at hm
  have hqq : (liftedRegion τ S hb).fineRegion.graph.Adj q q' := SimpleGraph.deleteEdges_le _ hm
  have hln : ln a a' = {y | y.1.1.2 ∈ P.drawing.cell {q, q'}} := by
    have e : st.childLink link a.1 a'.1 = P.drawing.cell {q, q'} := by
      refine (P.childLink_newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
        a.1 a'.1 (.inl hright)).trans ?_
      rw [ha, ha']
      exact iSup_pos hqq
    exact congrArg (fun U => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ U}) e
  have h2 : ({q, q'} : Finset (liftedRegion τ S hb).Face) ∈
      simplices (cliques (liftedRegion τ S hb).fineRegion.graph) := .inl (pair_mem_cliques hqq)
  have hsurf : ∀ z ∈ P.drawing.cell {q, q'}, p z ∈ c.C.surface ∧ p z ∉ boundary 3 X := fun z hz =>
    have h := P.drawing_support_subset hrim hrv hbd (P.drawing.cell_subset_support h2 hz)
    ⟨h.1, h.2.1⟩
  have hreg : P.drawing.cell {q, q'} ⊆ c.C.region hp w₀ v :=
    c.subset_region_of_surface hp w₀
      ((convex_weights _).isPreconnected.image _ (P.drawing.continuousOn _ h2))
      (fun z hz => (hsurf z hz).1) (P.point_mem_cell q (by simp))
      (P.point_mem_region hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a ha)
  set φ := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  have hφ : ∀ z (hz : z ∈ c.C.region hp w₀ v), (φ.symm ⟨z, hz⟩).1.1.2 = z :=
    fun z hz => congrArg Subtype.val (φ.apply_symm_apply ⟨z, hz⟩)
  -- both ends are on the traces
  have hend : ∀ i ∈ ({q, q'} : Finset _), i ∈ (liftedRegion τ S hb).fineRegion.traceSet () := by
    intro i hi
    have hz := P.point_mem_cell i hi
    let y := φ.symm ⟨P.drawing.point i, hreg hz⟩
    have hy : y.1.1.2 = P.drawing.point i := hφ _ _
    refine (P.point_mem_traceLifts_iff i).1 (hy ▸ ?_)
    by_contra hne
    exact P.notMem_traces (hy ▸ (hsurf _ hz).2) hne
      (htr (hln.symm.subset (show y.1.1.2 ∈ _ from hy ▸ hz)))
  -- the middle of the link
  set z := P.drawing.map (edgeWeight q q' midTime)
  have hzc : z ∈ P.drawing.cell {q, q'} := mem_image_of_mem _ (edgeWeight_mem q q' midTime)
  have hzo : z ∈ P.drawing.openCell {q, q'} := by
    refine mem_image_of_mem _ ⟨edgeWeight_mem q q' midTime, fun x hx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num [edgeWeight, midTime, hqq.ne, hqq.ne']
  have hoff : z ∉ P.base.band P.collar ∪ p ⁻¹' boundary 3 X := fun hB => by
    obtain ⟨x, hx⟩ := P.exists_rim_edge hrim hrv hbd hX (P.drawing.cell_subset_support h2 hzc) hB
    have hsub := P.drawing.subset_of_openCell_inter_cell h2
      (.inl ((liftedRegion τ S hb).subdivide.subdivide.subdivide.isBoundary.edge_mem x)) hzo hx
    have h₁ := hsub (Finset.mem_insert_self q _)
    have h₂ := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q'))
    replace h₁ := (Finset.mem_insert.1 h₁).imp id Finset.mem_singleton.1
    replace h₂ := (Finset.mem_insert.1 h₂).imp id Finset.mem_singleton.1
    have hx' : (liftedRegion τ S hb).faceBoundary x ∈
          (liftedRegion τ S hb).fineRegion.traceSet () ∧
        (liftedRegion τ S hb).faceBoundary
          (doublePerm (liftedRegion τ S hb).fineRegion.next x) ∈
          (liftedRegion τ S hb).fineRegion.traceSet () := by
      rcases h₁ with e | e <;> rcases h₂ with e' | e' <;>
        first
          | exact absurd (e.trans e'.symm) hqq.ne
          | exact ⟨mem_of_eq_of_mem e.symm (hend q (by simp)),
              mem_of_eq_of_mem e'.symm (hend q' (by simp))⟩
          | exact ⟨mem_of_eq_of_mem e'.symm (hend q' (by simp)),
              mem_of_eq_of_mem e.symm (hend q (by simp))⟩
    obtain ⟨y, rfl, -⟩ := (liftedRegion τ S hb).position_of_mem_trace
      (fun y => rim_edge_notMem_traceEdges (S := S) (hb := hb) hrim () y) hx'.1
    obtain ⟨y', h', -⟩ := (liftedRegion τ S hb).position_of_mem_trace
      (fun y => rim_edge_notMem_traceEdges (S := S) (hb := hb) hrim () y) hx'.2
    exact Bool.noConfusion (congrArg Prod.snd h')
  -- a neighbourhood that meets only cells at the middle
  set far := ⋃ t ∈ {t ∈ simplices (cliques (liftedRegion τ S hb).fineRegion.graph) |
    z ∉ P.drawing.cell t}, P.drawing.cell t
  have hfar : z ∉ far := fun h => by
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 h
    exact ht.2 hzt
  have hcl : IsClosed (P.base.band P.collar ∪ p ⁻¹' boundary 3 X ∪ far) :=
    ((P.base.isClosed_band P.collar P.locallyFinite).union
      (hbd.preimage hp.isCoveringMap.continuous)).union
      (P.locallyFiniteCells_drawing.isClosed_biUnion fun t ht => ht.1)
  let y := φ.symm ⟨z, hreg hzc⟩
  have hy : y.1.1.2 = z := hφ _ _
  have hyC : y ∈ closure C := hcell.link_subset a has a' ha's had
    (hln.symm.subset (show y.1.1.2 ∈ _ from hy ▸ hzc))
  obtain ⟨u, huU, huC⟩ := mem_closure_iff.1 hyC
    ((fun u : c.LiftedPiece hp w₀ v => u.1.1.2) ⁻¹'
      (P.base.band P.collar ∪ p ⁻¹' boundary 3 X ∪ far)ᶜ)
    (hcl.isOpen_compl.preimage (by fun_prop))
    (fun h => (hy ▸ h : z ∈ P.base.band P.collar ∪ p ⁻¹' boundary 3 X ∪ far).elim hoff hfar)
  obtain ⟨w, -, rfl⟩ := hC
  rw [connectedComponentIn_eq huC]
  have huA := connectedComponentIn_subset _ _ huC
  have hub := (c.preimage_boundary hp w₀).subset huA.1
  have huS : u.1.1.2 ∈ P.drawing.support := by
    rcases hub with h | h
    · exact absurd (.inl (.inr h)) huU
    · rcases P.base.support_subset_shrink_union_band P.collar
        (P.support_base.symm.subset h) with h' | h'
      · rw [P.support_drawing hX]
        exact h'
      · exact absurd (.inl (.inl h')) huU
  have hiff := fun y (hy : y.1.1.2 ∈ P.drawing.support) =>
    (P.inner_component hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
      (v := v) y hy).1
  obtain ⟨t, ht, hut⟩ := mem_iUnion₂.1 ((P.drawing.support_eq).subset huS)
  obtain ⟨t₀, hsub, hut₀⟩ := P.drawing.exists_openCell hut
  have ht₀ : t₀ ∈ simplices (cliques (liftedRegion τ S hb).fineRegion.graph) := by
    rcases ht with ht | ht
    · exact .inl ⟨(Finset.card_le_card hsub).trans ht.1, ht.2.subset (Finset.coe_subset.2 hsub)⟩
    · refine .inr (le_antisymm ((Finset.card_le_card hsub).trans ht.le) (Finset.card_pos.2 ?_))
      refine Finset.nonempty_iff_ne_empty.2 fun e => ?_
      obtain ⟨x, hx, -⟩ := hut₀
      simp [e, openWeights, weights] at hx
  have hq2 : {q, q'} ⊆ t₀ := P.drawing.subset_of_openCell_inter_cell h2 ht₀ hzo
    (by_contra fun hn =>
      huU (.inr (mem_biUnion (x := t₀) ⟨ht₀, hn⟩ (P.drawing.openCell_subset _ hut₀))))
  have hu0 := ((hiff u huS).1 huA).2
  have hne : t₀ ≠ {q, q'} := fun e => hu0 (.inr (mem_biUnion (mem_univ q)
    (mem_biUnion (mem_univ q') (mem_iUnion.2 ⟨hm, show u.1.1.2 ∈ P.drawing.cell {q, q'} from
      P.drawing.openCell_subset _ (e ▸ hut₀)⟩))))
  obtain ⟨r, hr, hr'⟩ := Finset.exists_of_ssubset (hq2.ssubset_of_ne hne.symm)
  have hrq : r ≠ q := fun e => hr' (Finset.mem_insert.2 (.inl e))
  have hrq' : r ≠ q' := fun e =>
    hr' (Finset.mem_insert.2 (.inr (Finset.mem_singleton.2 e)))
  have h3 : ({q, q', r} : Finset (liftedRegion τ S hb).Face).card = 3 :=
    Finset.card_eq_three.2 ⟨q, q', r, hqq.ne, hrq.symm, hrq'.symm, rfl⟩
  have hle : ({q, q', r} : Finset (liftedRegion τ S hb).Face) ⊆ t₀ := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hq2 (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hq2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact Finset.mem_singleton.1 hi ▸ hr
  obtain ⟨hcard, hclique⟩ : t₀ ∈ cliques (liftedRegion τ S hb).fineRegion.graph := by
    refine ht₀.resolve_right fun h => ?_
    have := Finset.card_le_card hle
    rw [h3, show t₀.card = 1 from h] at this
    omega
  obtain rfl : ({q, q', r} : Finset (liftedRegion τ S hb).Face) = t₀ :=
    Finset.eq_of_subset_of_card_le hle (hcard.trans h3.ge)
  refine ⟨r, hclique (by simp) (by simp) hrq.symm, hclique (by simp) (by simp) hrq'.symm,
    (c.isPreconnected_preimage_region hp w₀ hX (P.drawing.isPreconnected_openCell ht₀)
      ((P.drawing.openCell_subset _).trans ?_)).subset_connectedComponentIn hut₀ ?_⟩
  · exact c.subset_region_of_surface hp w₀
      ((convex_weights _).isPreconnected.image _ (P.drawing.continuousOn _ ht₀))
      (fun z hz =>
        (P.drawing_support_subset hrim hrv hbd (P.drawing.cell_subset_support ht₀ hz)).1)
      (P.point_mem_cell q (Finset.mem_insert_self q _))
      (P.point_mem_region hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal a ha)
  intro y hy
  have hyS := P.drawing.cell_subset_support ht₀ (P.drawing.openCell_subset _ hy)
  refine (hiff y hyS).2 ⟨hyS, fun hw => ?_⟩
  rcases hw with h | h
  · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h
    have hi' : y.1.1.2 ∈ P.drawing.cell {i} :=
      mem_of_eq_of_mem (mem_singleton_iff.1 hi) (P.point_mem_cell i (Finset.mem_singleton_self i))
    have := (Finset.card_le_card (P.drawing.subset_of_openCell_inter_cell ht₀
      (.inr (Finset.card_singleton i)) hy hi')).trans_eq (Finset.card_singleton i)
    omega
  · simp only [mem_iUnion] at h
    obtain ⟨i, -, j, -, hij, hi⟩ := h
    have hij' := SimpleGraph.deleteEdges_le _ hij
    have := (Finset.card_le_card (P.drawing.subset_of_openCell_inter_cell ht₀
      (.inl (pair_mem_cliques hij')) hy hi)).trans Finset.card_le_two
    omega

end Cut.Triangulation.Pushed

namespace Cut.Triangulation.Pushed.Orientation

variable {τ : c.Triangulation st.placeMarks} {S : LiftedSurface c.C st.deck τ.K τ.e} {Pos : Type}
  {b : Pos → τ.Vertex} {next : Equiv.Perm Pos} {hb : IsBoundary (smallFaces τ.K) b next}
  {hp : Canon.IsUniversalCover p} {A : τ.Pushed S hb hp} {ι : Type} [Fintype ι] [DecidableEq ι]
  {L : AbstractSimplicialComplex ι} {e₀ : L.stdRealization ≃ₜ c.C.surface}
  {R T : Set (Finset ι)} {O : ι → ι → ι → Prop} (or : A.Orientation e₀ R T O)
  [T2Space X] [T2Space W] [LocallyPathConnectedSpace W] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] (w₀ : W)
  (hrule : ∀ i j k, O i j k → ∀ (d : Canon.Piece (p w₀) c.C.surface) (side : Bool)
    (α : unitInterval → L.stdRealization) (a g : unitInterval → LiftedCut c.q p),
    Continuous a → Continuous g → (∀ t, (α t : ι → ℝ) ∈ closedFace {i, j}) →
    StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, p (a t).1.2 = (e₀ (α t) : X)) →
    (∀ t, (a t).1.2 ∈ hp.pieceSet w₀ d) →
    (∀ t, c.splitting.vertex hp w₀ c.isManifold (a t) =
      if side then c.C.minus d else c.C.plus d) →
    g 0 = a midTime → ({i, j} : Finset ι) ∈ T →
    (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
      (g t).1.2 ∈ hp.pieceSet w₀ d ∧ ∃ z : L.stdRealization, p (g t).1.2 = (e₀ z : X) ∧
        (z : ι → ℝ) ∈ closedFace {i, j, k} ∧ (z : ι → ℝ) k ≠ 0) →
    ((fun t => (a t).1.1, fun t => (g t).1.1) ∈ m'.left ↔ side) ∧
      ((fun t => (a (unitInterval.symm t)).1.1, fun t => (g t).1.1) ∈ m'.left ↔ side = false))
  [Fintype Pos] [LocallyCompactSpace W] [CompactSpace X] [ConnectedSpace X]
  (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart τ.R)
  (hrv : ∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a)
  (hbd : IsClosed (boundary 3 X)) (hX : IsTopologicalManifold 3 X)
  (ideal : Set (Sym2 (liftedRegion τ S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion τ S hb).faceHom g) ∈ ideal)

include hrule in
/-- **The left clause at a link of two faces of the pattern.** -/
theorem isLeftSignAt_faces :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let Rg := τ.cutRegion S hb hrim hrv hp hbd w₀ hX
      (liftPositive (smallFaces τ.K) S.shift or.positive)
      (isOrientation_liftPositive or.isOrientation) (fun g _ _ _ => liftPositive_smul g)
      ideal hsparse hideal
    let place := A.newPlace hrim hrv hbd w₀ hX (liftPositive (smallFaces τ.K) S.shift or.positive)
      (isOrientation_liftPositive or.isOrientation) (fun g _ _ _ => liftPositive_smul g)
      ideal hsparse hideal
    let link := A.newLink hrim hrv hbd w₀ hX (liftPositive (smallFaces τ.K) S.shift or.positive)
      (isOrientation_liftPositive or.isOrientation) (fun g _ _ _ => liftPositive_smul g)
      ideal hsparse hideal
    ∀ v (τ' : F → F → F → SignType), Rg.IsCellular → Rg.IsTied τ' st.sign →
      ∀ (a a' : Rg.FaceAt v) (q q' : (liftedRegion τ S hb).Face),
        Rg.base a.1 = .inr q → Rg.base a'.1 = .inr q' →
        IsLeftSignAt m' (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (Rg.graphAt v)
          (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a a' => {y | y.1.1.2 ∈ st.childLink link a.1 a'.1})
          (fun a a' d => Rg.cornerSign τ' st.sign a.1 a'.1 d.1) a a' := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro Rg place link v τ' hS hT a a' q q' ha ha' d s C hc hs has ha's hds hC hcell htr
  exact or.exists_child_left_of_new w₀ hrule hrim hrv hbd hX ideal hsparse hideal v τ' hS hT
    (fun x t y hy hys => c.mem_of_mem_web_child st hp w₀ Rg v
      (A.disjoint_newPlace hrim hrv hbd w₀ hX _ _ _ ideal hsparse hideal)
      (A.disjoint_newLink_place hrim hrv hbd w₀ hX _ _ _ ideal hsparse hideal) x t y hy hys)
    a a' d s C q q' ha ha' hc hs has ha's hds hC hcell htr
    (A.exists_triangle_region hrim hrv hbd w₀ hX _ _ _ ideal hsparse hideal a a' q q' s C ha ha'
      hc.1 has ha's hC hcell htr)

include hrule in
/-- **The left clause at a link of two new faces**, if each cell of a child has one region: the
hypothesis of the assembly of the left sign of the children. -/
theorem isLeftSignAt_of_isRight (hO : FinePattern.IsOrientation L.faces O) :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let Rg := τ.cutRegion S hb hrim hrv hp hbd w₀ hX
      (liftPositive (smallFaces τ.K) S.shift or.positive)
      (isOrientation_liftPositive or.isOrientation) (fun g _ _ _ => liftPositive_smul g)
      ideal hsparse hideal
    let place := A.newPlace hrim hrv hbd w₀ hX (liftPositive (smallFaces τ.K) S.shift or.positive)
      (isOrientation_liftPositive or.isOrientation) (fun g _ _ _ => liftPositive_smul g)
      ideal hsparse hideal
    let link := A.newLink hrim hrv hbd w₀ hX (liftPositive (smallFaces τ.K) S.shift or.positive)
      (isOrientation_liftPositive or.isOrientation) (fun g _ _ _ => liftPositive_smul g)
      ideal hsparse hideal
    ∀ v (τ' : F → F → F → SignType), Rg.IsCellular → Rg.IsTied τ' st.sign →
      (∀ s : Set (Rg.FaceAt v), IsCell (Rg.graphAt v) s →
        ∃! C, C ∈ regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (Rg.graphAt v)
            (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
            (fun a a' => {y | y.1.1.2 ∈ st.childLink link a.1 a'.1}) ∧
          IsCellRegion (Rg.graphAt v)
            (fun a : Rg.FaceAt v => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
            (fun a a' => {y | y.1.1.2 ∈ st.childLink link a.1 a'.1}) s C) →
      ∀ a a' : Rg.FaceAt v, a.1.isRight → a'.1.isRight →
        IsLeftSignAt m' (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (Rg.graphAt v)
          (fun a => {y | y.1.1.2 ∈ st.childPlace place a.1})
          (fun a a' => {y | y.1.1.2 ∈ st.childLink link a.1 a'.1})
          (fun a a' d => Rg.cornerSign τ' st.sign a.1 a'.1 d.1) a a' := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro Rg place link v τ' hS hT hcells a a' hr hr' d s C hc
  have rung := fun u u' t q => or.isLeftSignAt_rung hrim hrv hbd w₀ hX _ _ _ ideal hsparse hideal
    hO hrule hS τ' v hcells u u' t q
  rcases ha : Rg.base a.1 with t | q <;> rcases ha' : Rg.base a'.1 with t' | q'
  · have hm := (Rg.childAdj_iff_model.1 hc.1).2
    rw [ha, ha'] at hm
    obtain ⟨_, _, e, -, -⟩ := Rg.exists_inl_of_labelGraph hm
    rcases a with ⟨k | ⟨l | i, side⟩, hv⟩
    · exact absurd hr (by simp)
    · exact absurd ((Sum.inl_injective ha).trans e) Sum.inr_ne_inl
    · exact absurd ha Sum.inr_ne_inl
  · exact (rung a a' t q' ha ha').1 d s C hc
  · exact (rung a' a t' q ha' ha).2 d s C hc
  · exact or.isLeftSignAt_faces w₀ hrule hrim hrv hbd hX ideal hsparse hideal v τ' hS hT a a' q q'
      ha ha' d s C hc

end Cut.Triangulation.Pushed.Orientation

end Manifold3.Pattern

end
