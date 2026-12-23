/-
The regions of a child over a pushed pattern that stay on the surface.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CuspPieces
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewCrossingBands

/-!
# Regions of a child that stay on the surface

From a point of the rim in the cusps off the patterned part a region of a child goes on into the
piece.  So a region that stays over the surface is at a point of the pushed pattern, in the zone
of an edge or in the zone of a change between adjacent parent faces.

## Main results

* `Manifold3.Pattern.Cut.exists_off_surface`: the rim in the cusps is left.
* `Manifold3.Pattern.Cut.Triangulation.Pushed.surface_region_cases`: **the three places**.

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
/-- **A component of a child at a point of the rim off the patterned part leaves the surface**,
if off the surface the web of the child is that of the parent. -/
theorem Cut.exists_off_surface [T2Space X] [CompactSpace X'] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W] (c : Cut m m') (st : Stage m p G D)
    (hp : Canon.IsUniversalCover p) (w₀ : W) (hX : IsTopologicalManifold 3 X)
    {v : Canon.Piece (p w₀) c.C.surfaceᶜ} {Wb : Set (c.LiftedPiece hp w₀ v)}
    (hweb' : ∀ u ∈ Wb, p u.1.1.2 ∉ c.C.surface → u.1.1.2 ∈ web D st.place st.link univ)
    {x : c.LiftedPiece hp w₀ v}
    (hx : x ∈ (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ Wb)
    (hxb : p x.1.1.2 ∈ boundary 3 X) (hxn : p x.1.1.2 ∉ m.patterned) :
    ∃ u ∈ connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ Wb)
      x, p u.1.1.2 ∉ c.C.surface := by
  set A := (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ Wb
  set Q := (connectedComponentIn (p ⁻¹' m.cusp) x.1.1.2 ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned
  have hzQ : x.1.1.2 ∈ closure Q :=
    c.mem_closure_cuspPiece hp w₀ hX hxb hxn (c.mem_region hp w₀ hX x)
  have hQv : Q ⊆ c.C.region hp w₀ v := fun t ht => .inl ht.1.2
  have hxQ : x ∈ closure {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ Q} := by
    rw [c.closure_preimage_region hp w₀ hX hQv]
    exact hzQ
  obtain ⟨u, hu⟩ := closure_nonempty_iff.1 ⟨x, hxQ⟩
  have hQA : {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ Q} ⊆ A := fun u hu => by
    refine ⟨?_, fun hw => hu.2 (st.web_subset univ (hweb' u hw hu.1.2.1))⟩
    rw [c.preimage_boundary hp w₀]
    exact .inl (c.cusp_subset (connectedComponentIn_subset (p ⁻¹' m.cusp) _ hu.1.1))
  refine ⟨u, ?_, hu.1.2.1⟩
  have hpre := c.isPreconnected_preimage_region hp w₀ hX
    (c.isPreconnected_cuspPiece hp w₀ (m.mem_cusp_of_notMem_patterned hxb hxn) v) hQv
  exact (hpre.subset_closure (subset_insert x _)
    (insert_subset hxQ subset_closure)).subset_connectedComponentIn (mem_insert x _)
      (insert_subset hx hQA) (mem_insert_of_mem x hu)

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

omit [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Off the surface the web of a child is that of the parent.** -/
theorem child_web_off :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ y ∈ web (R.graphAt v)
        (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
        (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ,
      p y.1.1.2 ∉ c.C.surface → y.1.1.2 ∈ web D st.place st.link univ := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link y hy
  exact c.web_child_subset st hp w₀ R v
    (P.place_subset hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
    (P.link_comm hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal)
    (P.newLink_subset hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal) hy

/-- **A region over the surface is at the pushed pattern or in the zone of an edge or of a change
between adjacent parents.** -/
theorem surface_region_cases :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := τ.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let place := P.newPlace hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let link := P.newLink hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    let A := (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ web (R.graphAt v)
      (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ
    let lab := τ.rimLabel S hb hrim hrv hp hbd hX
    let lbl := τ.fineLabel S hb hrim hrv hp hbd hX
    ∀ y ∈ A, (∀ u ∈ connectedComponentIn A y, p u.1.1.2 ∈ c.C.surface) →
      y.1.1.2 ∈ (P.base.shrink P.collar).support ∨
        (∃ x, ∃ d : ℤ, (P.succ ^ d) (P.foot (coarse x)) = P.foot (coarse (τ.fineNext S hb x)) ∧
          P.height (τ.fineNext S hb x) + d = P.rise x ∧
          y.1.1.2 ∈ P.chart (P.foot (coarse x)) ''
            quad (P.rungEnds lab (lbl x) x 0) (P.rungEnds lab (lbl x) (τ.fineNext S hb x) d) ∧
          P.drawing.point ((liftedRegion τ S hb).faceBoundary x) ∈ c.C.region hp w₀ v) ∨
        ∃ z u u', lbl z = .inl u ∧ lbl (τ.fineNext S hb z) = .inl u' ∧ u ≠ u' ∧ D.Adj u u' ∧
          y.1.1.2 ∈ P.chart (P.changeFoot z) '' quad
            (P.rungEnds lab (lbl z) (τ.fineNext S hb z) 0)
            (P.rungEnds lab (lbl (τ.fineNext S hb z)) (τ.fineNext S hb z) 0) ∧
          P.drawing.point ((liftedRegion τ S hb).faceBoundary (τ.fineNext S hb z)) ∈
            c.C.region hp w₀ v := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R place link A lab lbl y hy hS
  have hweb' := P.child_web_off hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    (v := v)
  have hyS : p y.1.1.2 ∈ c.C.surface := hS y (mem_connectedComponentIn hy)
  have hyv : y.1.1.2 ∈ c.C.region hp w₀ v := c.mem_region hp w₀ hX y
  by_cases hshrink : y.1.1.2 ∈ (P.base.shrink P.collar).support
  · exact .inl hshrink
  right
  obtain ⟨C, ⟨r, s⟩, hrs, hyz⟩ := mem_iUnion.1
    ((P.base.support_subset_shrink_union_band P.collar (P.support_base.symm.subset hyS)).resolve_left
      hshrink) |>.imp fun _ h => h
  have hs1 : s ≠ 1 := by
    rintro rfl
    obtain ⟨x, hx⟩ := mem_iUnion.1 ((P.rim_drawing hrim hrv hbd).symm.subset
      (mem_iUnion.2 ⟨C, mem_image_of_mem _ (show (r, (1 : ℝ)) ∈ _ from ⟨hrs.1, rfl⟩)⟩))
    refine hshrink (hyz ▸ P.cell_subset_shrink (.inl (pair_mem_cliques ?_)) hx)
    exact (R.isConvexBoundary_faceGraph.adj_iff x _).2 (.inl rfl) |> SimpleGraph.deleteEdges_le _
  rcases hrs.2.1.eq_or_lt with hs0 | hs0
  · -- on the rim the region leaves the surface
    exfalso
    have hyb : p y.1.1.2 ∈ boundary 3 X := by
      rw [← hyz, show (r, s) = (r, (0 : ℝ)) from Prod.ext rfl hs0.symm]
      exact (P.bottom_mem_rim hrim hrv hbd C r).2
    have hweb := c.preimage_web_univ_subset st hp w₀ hX
      (c.keptAt st hp w₀ R (fun _ _ => Iff.rfl) v) (D' := R.graphAt v)
      (place := fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (link := fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1})
      (fun _ => rfl) (fun _ _ _ => rfl)
    obtain ⟨u, hu, huS⟩ := c.exists_off_surface st hp w₀ hX hweb' hy hyb
      (c.notMem_patterned_of_rim st ⟨hyS, hyb⟩ fun h => hy.2 (hweb h)).1
    exact huS (hS u hu)
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, lt_of_le_of_ne hrs.2.2 hs1⟩
  have hyb : p y.1.1.2 ∉ boundary 3 X := fun h =>
    hs.1.ne' (P.level_eq_zero (z := (r, s)) hrim hrv hbd (Ioo_subset_Icc_self hs)
      (hyz.symm ▸ h))
  rcases P.exists_rung_or_zone hrim hrv hbd hX C (q := (r, s)) hs with
    ⟨t, x, ht, hrung⟩ | ⟨x, d, hd, he, hU⟩ | ⟨z, hne, hU⟩
  · exact absurd ((P.mem_web_child_iff hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse
      hideal y hyS hyb).2 (.inr (.inr ⟨t, x, ht, hyz ▸ hrung⟩))) hy.2
  · rw [show P.chart C (r, s) = y.1.1.2 from hyz] at hU
    obtain ⟨d', hd', he', -, hlo, hhi⟩ := P.exists_joinZone hrim hrv hbd hX x
    have hdd : P.height (τ.fineNext S hb x) + d = P.height (τ.fineNext S hb x) + d' :=
      he.trans he'.symm
    obtain rfl : d' = d := by exact_mod_cast (add_left_cancel hdd).symm
    obtain ⟨hUp, -, -, -, hUS, -, -⟩ := P.zone_spec hrim hrv hbd (C := P.foot (coarse x))
      ⟨hlo, hhi.le⟩ (add_lt_add_of_le_of_lt hlo hhi)
    exact .inl ⟨x, d', hd, he, hU, c.subset_region_of_surface hp w₀ hUp.closure hUS
      (subset_closure hU) hyv ((P.joinZone_spec hrim hrv hbd hX hd he).2.1
        (.inr (P.point_mem_cell _ (Finset.mem_insert_self _ _))))⟩
  rw [show P.chart C (r, s) = y.1.1.2 from hyz] at hU
  obtain ⟨u, u', hu, hu', huu, -, -, -, hcase⟩ := P.change_bottom hrim hrv hbd hX hne
  have hlt := P.changeZone hrim hrv hbd hX hne
  obtain ⟨hUp, -, -, -, hUS, hUb, -⟩ := P.zone_spec hrim hrv hbd (C := P.changeFoot z)
    (a := P.rungEnds lab (lbl z) (τ.fineNext S hb z) 0)
    (d := P.rungEnds lab (lbl (τ.fineNext S hb z)) (τ.fineNext S hb z) 0)
    ⟨hlt.le, le_rfl⟩ (add_lt_add_of_lt_of_le hlt le_rfl)
  obtain ⟨-, hL, hq, -⟩ := P.changeZone_spec hrim hrv hbd hX hne
  set U := P.chart (P.changeFoot z) '' quad
    (P.rungEnds lab (lbl z) (τ.fineNext S hb z) 0)
    (P.rungEnds lab (lbl (τ.fineNext S hb z)) (τ.fineNext S hb z) 0)
  have hUv : closure U ⊆ c.C.region hp w₀ v :=
    c.subset_region_of_surface hp w₀ hUp.closure hUS (subset_closure hU) hyv
  rcases hcase with ⟨hadj, -⟩ | ⟨hnadj, hbot⟩
  · exact .inr ⟨z, u, u', hu, hu', huu, hadj, hU, hUv hq⟩
  -- over a crossing arc the region leaves the surface
  exfalso
  set C' := P.changeFoot z
  have hlo : -(P.back C' : ℝ) < 1 := by linarith [(Nat.cast_nonneg (P.back C') : (0 : ℝ) ≤ _)]
  obtain ⟨r', hr'⟩ := nonempty_Ioo.2 hlo
  obtain ⟨hpat, hcusp, hJ, hside, -⟩ := hbot r' hr'
  set t := P.bottom C' r'
  have htU : t ∈ closure U := hL (.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hr')))
  have htS : p t ∈ c.C.surface := hUS htU
  have hgate : ∀ {d}, d = u ∨ d = u' →
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) t ∩ st.place d).Nonempty := by
    obtain ⟨_, _, h₁, h₂, -, hlo', hhi', -⟩ := P.change_bottom hrim hrv hbd hX hne
    obtain rfl := Sum.inl_injective (h₁.symm.trans hu)
    obtain rfl := Sum.inl_injective (h₂.symm.trans hu')
    rintro d (rfl | rfl) <;> rw [hJ]
    exacts [⟨_, mem_image_of_mem _ (left_mem_Icc.2 hlo.le), hlo'⟩,
      ⟨_, mem_image_of_mem _ (right_mem_Icc.2 hlo.le), hhi'⟩]
  have hvs : ∀ {d}, d = u ∨ d = u' → v ∈ c.C.vertexSet hp w₀ (st.place d) := fun hd =>
    c.mem_vertexSet_of_arc st hp w₀ htS (hUv htU) (hgate hd)
  obtain ⟨B, -⟩ := P.exists_crossingBand hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse
    hideal v t (hUv htU) ⟨htS, hpat, c.not_disjoint_of_place st (hgate (.inl rfl))⟩
    ⟨u, hvs (.inl rfl)⟩ ⟨u', hvs (.inr rfl)⟩ (fun e => huu (congrArg Subtype.val e))
    (hgate (.inl rfl)) (hgate (.inr rfl))
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  set x := e.symm ⟨t, hUv htU⟩
  have hxt : x.1.1.2 = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, hUv htU⟩)
  have hxB : x ∈ B.set := B.arc_subset <| by
    rw [mem_ofPred_eq, hxt]
    refine ⟨mem_connectedComponentIn (F := p ⁻¹' (c.C.surface ∩ m.cusp)) ⟨htS, hcusp⟩,
      fun h => hpat ?_⟩
    obtain ⟨d, hd⟩ := st.exists_side t h
    exact st.place_subset d (hd ▸ mem_connectedComponentIn h)
  have hxA : x ∈ A := ⟨(c.preimage_boundary hp w₀).symm ▸ .inr (B.set_subset hxB).1,
    (B.set_subset hxB).2⟩
  have hUA : {w : c.LiftedPiece hp w₀ v | w.1.1.2 ∈ U} ⊆ A := fun w hw => by
    refine ⟨(c.preimage_boundary hp w₀).symm ▸ .inr (hUS (subset_closure hw)), fun hW => ?_⟩
    obtain ⟨h₁, -, h₂⟩ := P.zone_notMem hrim hrv hbd hX
      (fun t' x' n h' hn => P.changeZone_side hrim hrv hbd hX h' hn) hw
    rcases (P.mem_web_child_iff hrim hrv hbd w₀ hX positive hpos hpos_act ideal hsparse hideal w
      (hUS (subset_closure hw)) (hUb _ hw)).1 hW with ⟨q, hq⟩ | ⟨q, q', hqq, hq⟩ |
      ⟨t', x', h', hq⟩
    · exact h₁ (hq ▸ P.cell_subset_shrink (.inr (Finset.card_singleton q))
        (P.point_mem_cell q (Finset.mem_singleton_self q)))
    · exact h₂ (.inr q) (.inr q') (SimpleGraph.deleteEdges_le _ hqq)
        (mem_iUnion.2 ⟨SimpleGraph.deleteEdges_le _ hqq, hq⟩)
    · exact h₂ (.inl t') (.inr _) h' (P.linkAt_rim lab t' x' ▸ hq)
  have hpre := c.isPreconnected_preimage_region hp w₀ hX hUp (subset_closure.trans hUv)
  have hxU : x ∈ closure {w : c.LiftedPiece hp w₀ v | w.1.1.2 ∈ U} := by
    rw [c.closure_preimage_region hp w₀ hX (subset_closure.trans hUv), mem_ofPred_eq, hxt]
    exact htU
  have hxC : x ∈ connectedComponentIn A y :=
    (hpre.subset_closure (subset_insert x _)
      (insert_subset hxU subset_closure)).subset_connectedComponentIn (mem_insert_of_mem x hU)
      (insert_subset hxA hUA) (mem_insert x _)
  obtain ⟨w, hw, hwS⟩ := c.exists_off_surface st hp w₀ hX hweb' hxA
    (by rw [hxt]; exact c.cusp_subset hcusp) (by rw [hxt]; exact hpat)
  exact hwS (hS w (connectedComponentIn_eq hxC ▸ hw))

end Cut.Triangulation.Pushed

end Manifold3.Pattern

end
