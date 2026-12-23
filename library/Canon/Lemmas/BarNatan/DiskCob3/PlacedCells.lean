/-
The components of embedded cobordisms placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.DiskCob3.PlacedPieces
import Canon.Lemmas.BarNatan.DiskCob3.PlacedReading
import Canon.Lemmas.BarNatan.PlanarMapLabel

/-!
# The components of placed cobordisms

Cobordisms are placed into the cylinders over the holes of a picture.  The result is made of the
curtains over the arcs of the picture and of the components of the cobordisms.

Abstractly they are the classes of an equivalence relation on the places of a glued surface.

## Main result

* `BarNatan.ArcPicture.mapGlue_iff`: the classes of this relation are the components.
-/

open Set Metric Topology FurtherNotions Jordan

noncomputable section

namespace BarNatan.ArcPicture

open DiskCob3 (IsCobordism edge)
open Underlying (component closedPieces IsCellUnion)

variable {ι : Type} {ks : ι → ℕ} {k : ℕ}

/-- The pieces from which the surface is made: the curtains over the arcs at marked points and over
the closed arcs, and the components of the cobordisms at their ports. -/
abbrev Cell (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) : Type :=
  ArcEnd ι ks k ⊕ Fin D.loops ⊕ Σ i, Port (O i) (O' i)

variable {P : ArcPicture ι ks k} {D : ArcDiagram ι ks k} {L : Fin D.loops → Set ℂ}
  {O O' : ∀ i, Smoothing (ks i)} {c : ∀ i, (O i).Loop → Set ℂ} {c' : ∀ i, (O' i).Loop → Set ℂ}
  {C : ι → Set (ℂ × ℝ)}

variable (P L c c' C) in
/-- The surfaces that the pieces are. -/
def cell : Cell D O O' → Set (ℂ × ℝ) :=
  Sum.elim (fun x => P.arcAt x ×ˢ Icc 0 1) (Sum.elim (fun l => L l ×ˢ Icc 0 1)
    fun y => Prod.map (P.coord y.1) id '' component (C y.1) (edge (c y.1) (c' y.1) y.2))

variable (P C) in
/-- The components of the cobordisms in the insides of the cylinders. -/
def closedRest : Set (ℂ × ℝ) :=
  ⋃ i, Prod.map (P.coord i) id '' ⋃₀ closedPieces (C i)

variable (P) in
theorem isClosedEmbedding_place (i : ι) : IsClosedEmbedding (Prod.map (P.coord i) (id : ℝ → ℝ)) :=
  ((P.coordHomeomorph i).prodCongr (Homeomorph.refl ℝ)).isClosedEmbedding

variable (hP : P.IsCollared) (hL : BijOn L univ {A ∈ P.arcs | IsJordanCurve A})
  {S S' : ∀ i, DiskCob3.Smoothing (circlePoints (ks i))} (hS : ∀ i, (S i).IsReading (O i) (c i))
  (hS' : ∀ i, (S' i).IsReading (O' i) (c' i)) (hC : ∀ i, IsCobordism (S i) (S' i) (C i))

omit hL in
include hS hS' hC in
/-- A closed component of a cobordism is disjoint from the other pieces. -/
theorem disjoint_cell_place (j : Cell D O O') {i : ι} {Q : Set (ℂ × ℝ)} (hQ : Q ∈ pieces (C i))
    (hQi : Q ⊆ ball 0 1 ×ˢ Ioo 0 1) (hL : ∀ l, L l ∈ P.arcs) :
    Disjoint (cell P L c c' C j) (Prod.map (P.coord i) id '' Q) := by
  have h1 : ∀ A ∈ P.arcs, Disjoint (A ×ˢ Icc (0 : ℝ) 1) (Prod.map (P.coord i) id '' Q) := by
    refine fun A hA => disjoint_left.2 ?_
    rintro _ hp ⟨⟨w, t⟩, hw, rfl⟩
    exact (P.sUnion_arcs_subset ⟨A, hA, hp.1⟩).2 (mem_iUnion.2 ⟨i, coord_mem_ball.2
      (mem_ball_zero_iff.1 (hQi hw).1)⟩)
  rcases j with x | l | ⟨i', y⟩
  · exact h1 _ (arcAt_mem x)
  · exact h1 _ (hL l)
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
    have hm := Reading.component_edge_mem_pieces (hS i') (hS' i') (hC i').isSurface y
    by_cases hi : i = i'
    · subst hi
      rw [(P.isClosedEmbedding_place i).injective h] at hq'
      refine Reading.not_component_edge_subset (hS i) (hS' i) (hC i).isSurface y ?_
      rwa [Underlying.eq_of_mem_pieces hm hQ hq hq']
    · refine coord_notMem_closedBall (P := P) hi (mem_ball_zero_iff.1 (hQi hq').1).le ?_
      rw [show P.coord i q'.1 = P.coord i' q.1 from congrArg Prod.fst h, P.coord_mem_closedBall]
      exact mem_closedBall_zero_iff.1 ((hC i').subset_solidCylinder (subset_of_mem_pieces hm hq)).1

include hL hS hS' hC

/-- **The surface is made of the pieces** and of closed components. -/
theorem isCellUnion_actSurface [Finite ι] : IsCellUnion
    (fun j j' => (cell P L c c' C j ∩ cell P L c c' C j').Nonempty) (cell P L c c' C)
    (P.actSurface C) (P.closedRest C) where
  isConnected := by
    rintro (x | l | ⟨i, y⟩)
    · exact (isConnected_of_mem_arcs (arcAt_mem x)).prod (isConnected_Icc zero_le_one)
    · exact (isConnected_of_mem_arcs (hL.mapsTo (mem_univ l)).1).prod (isConnected_Icc zero_le_one)
    · obtain ⟨p, hp, h⟩ := Reading.component_edge_mem_pieces (hS i) (hS' i) (hC i).isSurface y
      change IsConnected (_ '' component (C i) (edge (c i) (c' i) y))
      rw [← h]
      exact (isConnected_connectedComponentIn_iff.2 hp).image _
        (P.isClosedEmbedding_place i).continuous.continuousOn
  isClosed := by
    rintro (x | l | ⟨i, y⟩)
    · exact (isCompact_of_mem_arcs (arcAt_mem x)).isClosed.prod isClosed_Icc
    · exact (isCompact_of_mem_arcs (hL.mapsTo (mem_univ l)).1).isClosed.prod isClosed_Icc
    · exact (P.isClosedEmbedding_place i).isClosedMap _ (isClosed_of_mem_pieces
        (hC i).isCompact.isClosed
        (Reading.component_edge_mem_pieces (hS i) (hS' i) (hC i).isSurface y))
  nonempty_inter _ _ h := h
  eqvGen _ _ h := .rel _ _ h
  isClosed_rest := by
    refine isClosed_iUnion_of_finite fun i => (P.isClosedEmbedding_place i).isClosedMap _ ?_
    have := DiscSystem.locallyConnectedSpace_of_isCobordism (finite_range _) (hC i)
    exact (Underlying.isClosed_sUnion_of_subset_pieces (hC i).isCompact fun _ h => h.1).1
  disjoint_rest j := by
    refine disjoint_iUnion_right.2 fun i => ?_
    rw [image_sUnion, disjoint_sUnion_right]
    rintro _ ⟨Q, hQ, rfl⟩
    exact disjoint_cell_place hS hS' hC j hQ.1 hQ.2 fun l => (hL.mapsTo (mem_univ l)).1
  eq_union := by
    refine Subset.antisymm ?_ (union_subset (iUnion_subset ?_) (iUnion_subset fun i => ?_))
    · rintro p (⟨⟨A, hA, hp⟩, ht⟩ | hp)
      · rcases isJordanCurve_or_exists_arcAt_eq hA with hJ | ⟨x, rfl⟩
        · obtain ⟨l, -, rfl⟩ := hL.surjOn ⟨hA, hJ⟩
          exact Or.inl (mem_iUnion.2 ⟨Sum.inr (Sum.inl l), hp, ht⟩)
        · exact Or.inl (mem_iUnion.2 ⟨Sum.inl x, hp, ht⟩)
      · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
        have hq' := mem_connectedComponentIn hq
        have hQ : connectedComponentIn (C i) q ∈ pieces (C i) := ⟨q, hq, rfl⟩
        rcases Reading.exists_eq_component_edge_or (hS i) (hS' i) (hC i).isSurface hQ
          with ⟨y, h⟩ | h
        · exact Or.inl (mem_iUnion.2 ⟨Sum.inr (Sum.inr ⟨i, y⟩), q, h.subset hq', rfl⟩)
        · exact Or.inr (mem_iUnion.2 ⟨i, q, ⟨_, ⟨hQ, h⟩, hq'⟩, rfl⟩)
    · rintro (x | l | ⟨i, y⟩)
      · exact fun p hp => Or.inl ⟨⟨_, arcAt_mem x, hp.1⟩, hp.2⟩
      · exact fun p hp => Or.inl ⟨⟨_, (hL.mapsTo (mem_univ l)).1, hp.1⟩, hp.2⟩
      · exact fun p hp => Or.inr (mem_iUnion.2 ⟨i, image_mono (subset_of_mem_pieces
          (Reading.component_edge_mem_pieces (hS i) (hS' i) (hC i).isSurface y)) hp⟩)
    · exact fun p hp => Or.inr (mem_iUnion.2 ⟨i, image_mono
        (sUnion_subset fun Q hQ => subset_of_mem_pieces hQ.1) hp⟩)

/-! ### The pieces and the places of the glued surface -/

variable [Fintype ι] [DecidableEq ι]

variable (D O O') in
/-- A place of the glued surface on a piece. -/
def cellVertex : Cell D O O' → D.MapVertex O O' :=
  Sum.elim (D.endVertex O O') (Sum.elim (fun l => D.botLoop O O' (Sum.inl l))
    fun y => D.holePort O O' y.1 y.2)

variable {X : ∀ i, Cobordism (O i) (O' i)}
  (hX : ∀ i, DiskCob3.IsUnderlying (c i) (c' i) (C i) (X i))
  (hG : ∀ x, ∃ A ∈ P.arcs, IsArc A (P.mark x) (P.mark (D.pair x)))

include hP hX hG

/-- **Pieces that meet** lie on one component of the glued surface. -/
theorem mapGlue_of_cell_inter {j j' : Cell D O O'}
    (h : (cell P L c c' C j ∩ cell P L c c' C j').Nonempty) :
    (D.mapGlue X).r (cellVertex D O O' j) (cellVertex D O O' j') := by
  have h11 : ∀ x x', (P.arcAt x ∩ P.arcAt x').Nonempty →
      (D.mapGlue X).r (D.endVertex O O' x) (D.endVertex O O' x') := fun x x' ⟨z, hz, hz'⟩ => by
    have h1 := P.disjoint_arcs.elim_set (arcAt_mem x) (arcAt_mem x') z hz hz'
    rcases eq_or_of_mark_mem_arcAt hG (h1 ▸ mark_mem_arcAt x) with rfl | rfl
    · exact .refl _
    · exact .rel _ _ (Or.inr (Or.inl ⟨x, rfl, rfl⟩))
  have hm := fun i y => Reading.component_edge_mem_pieces (hS i) (hS' i) (hC i).isSurface y
  have h33 : ∀ i y y', (component (C i) (edge (c i) (c' i) y) ∩
      component (C i) (edge (c i) (c' i) y')).Nonempty →
        (D.mapGlue X).r (D.holePort O O' i y) (D.holePort O O' i y') := fun i y y' ⟨q, hq, hq'⟩ =>
    .rel _ _ (Or.inl ⟨i, y, y', rfl, rfl, ((hX i).rel_iff y y').2
      (Underlying.eq_of_mem_pieces (hm i y) (hm i y') hq hq')⟩)
  have hn : ∀ i y {q : ℂ × ℝ}, q ∈ component (C i) (edge (c i) (c' i) y) →
      ‖q.1‖ ≤ 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 := fun i y q hq =>
    have h1 := (hC i).subset_solidCylinder (subset_of_mem_pieces (hm i y) hq)
    ⟨mem_closedBall_zero_iff.1 h1.1, h1.2⟩
  have hLm := fun l => hL.mapsTo (mem_univ l)
  have h13 : ∀ x i y, (cell P L c c' C (Sum.inl x) ∩
      cell P L c c' C (Sum.inr (Sum.inr ⟨i, y⟩))).Nonempty →
        (D.mapGlue X).r (D.endVertex O O' x) (D.holePort O O' i y) := by
    rintro x i y ⟨_, hp, ⟨w, t⟩, hw, rfl⟩
    obtain ⟨hw1, ht⟩ := hn i y hw
    have h1 : ‖w‖ = 1 := hw1.antisymm (not_lt.1 fun hlt => (P.sUnion_arcs_subset
      ⟨_, arcAt_mem x, hp.1⟩).2 (mem_iUnion.2 ⟨i, coord_mem_ball.2 hlt⟩))
    obtain ⟨a, rfl⟩ := ((fits_level hC ht).sphere i w h1).1 (subset_of_mem_pieces (hm i y) hw)
    refine (D.mapGlue X).trans (h11 x (Sum.inr ⟨i, a⟩) ⟨_, hp.1, ?_⟩) (h33 i (Sum.inl a) y ⟨_,
      Underlying.subset_component (Reading.edge_subset (hS i) (hS' i) (hC i).isSurface _)
        (mk_mem_prod rfl ht), hw⟩)
    change P.coord i _ ∈ _
    rw [← mark_hole hP]
    exact mark_mem_arcAt _
  have h12 : ∀ x l, ¬(cell P L c c' C (Sum.inl x) ∩
      cell P L c c' C (Sum.inr (Sum.inl l))).Nonempty := fun x l ⟨p, hp, hp'⟩ =>
    disjoint_left.1 (P.disjoint_arcs (hLm l).1 (arcAt_mem x)
      (ne_arcAt_of_isJordanCurve (hLm l).1 (hLm l).2 x)) hp'.1 hp.1
  have h23 : ∀ l y, ¬(cell P L c c' C (Sum.inr (Sum.inl l)) ∩
      cell P L c c' C (Sum.inr (Sum.inr y))).Nonempty := by
    rintro l ⟨i, y⟩ ⟨_, hp, q, hq, rfl⟩
    exact (subset_inner_of_isJordanCurve (hLm l).1 (hLm l).2 hp.1).2
      (mem_iUnion.2 ⟨i, (P.coord_mem_closedBall i).2 (hn i y hq).1⟩)
  rcases j with x | l | ⟨i, y⟩ <;> rcases j' with x' | l' | ⟨i', y'⟩
  · obtain ⟨p, hp, hp'⟩ := h
    exact h11 x x' ⟨p.1, hp.1, hp'.1⟩
  · exact absurd h (h12 x l')
  · exact h13 x i' y' h
  · exact absurd (inter_comm _ _ ▸ h) (h12 x' l)
  · obtain ⟨p, hp, hp'⟩ := h
    rw [hL.injOn (mem_univ l) (mem_univ l')
      (P.disjoint_arcs.elim_set (hLm l).1 (hLm l').1 p.1 hp.1 hp'.1)]
  · exact absurd h (h23 l _)
  · exact (D.mapGlue X).symm (h13 x' i y (inter_comm _ _ ▸ h))
  · exact absurd (inter_comm _ _ ▸ h) (h23 l' _)
  · obtain ⟨_, ⟨q, hq, rfl⟩, q', hq', h⟩ := h
    by_cases hi : i = i'
    · subst hi
      rw [(P.isClosedEmbedding_place i).injective h] at hq'
      exact h33 i y y' ⟨q, hq, hq'⟩
    · refine absurd ?_ (coord_notMem_closedBall (P := P) hi (hn i y hq).1)
      rw [show P.coord i q.1 = P.coord i' q'.1 from (congrArg Prod.fst h).symm,
        P.coord_mem_closedBall]
      exact (hn i' y' hq').1

omit hP hX hG hL hS hS' hC [DecidableEq ι] [Fintype ι] in
/-- The seam marks are the marked points. -/
theorem seamMark_eq_mark (hP : P.IsCollared)
    (z : ArcDiagram.SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    seamMark P (fun i => (S i).picture) z = P.mark (ArcDiagram.seamEnd z) := by
  rcases z with x | ⟨i, p | y⟩
  · rfl
  · exact inHole_mark (angle_picture hP (S := S)) i p
  · exact y.1.elim0

omit hX hL hS' hC [DecidableEq ι] [Fintype ι] in
/-- The marked points on a closed curve of the result. -/
theorem mark_seamEnd_mem (γ : D.SubstLoop fun i => (O i).toArcDiagram)
    {z : ArcDiagram.SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (hz : Quotient.mk _ z = γ.1) : P.mark (ArcDiagram.seamEnd z) ∈
      seamCurve D (fun i => (O i).toArcDiagram) P (fun i => (S i).picture) γ.1.out := by
  rw [← seamMark_eq_mark (S := S) hP z,
    ← seamCurve_eq (Quotient.exact (hz.trans γ.1.out_eq.symm))]
  exact seamArc_subset_seamCurve z (isArc_seamArc hG (exists_isArc_picture hS) z).left_mem

variable (P D L c c' S S') in
/-- The part of the surface at a place: the edge at a port of the result, or the edge at a port of
one of the cobordisms in the holes. -/
def spot : D.MapVertex O O' → Set (ℂ × ℝ) :=
  Sum.elim (edge (placedLoop D (fun i => (O i).toArcDiagram) P (fun i => (S i).picture) L c)
      (placedLoop D (fun i => (O' i).toArcDiagram) P (fun i => (S' i).picture) L c'))
    fun y => Prod.map (P.coord y.1) id '' edge (c y.1) (c' y.1) y.2

variable (hD : D.IsDrawable)
include hD

omit hX in
theorem isConnected_spot (u : D.MapVertex O O') :
    IsConnected (spot P D L c c' S S' u) ∧ spot P D L c c' S S' u ⊆ P.actSurface C := by
  rcases u with x | ⟨i, y⟩
  · have h := isReading_place hP hG hS hL hD
    have h' := isReading_place hP hG hS' hL hD
    exact ⟨Reading.isConnected_edge h h' x,
      Reading.edge_subset h h' (isCobordism_actSurface hP hC).isSurface x⟩
  · exact ⟨(Reading.isConnected_edge (hS i) (hS' i) y).image _
      (P.isClosedEmbedding_place i).continuous.continuousOn, fun p hp => Or.inr (mem_iUnion.2
        ⟨i, image_mono (Reading.edge_subset (hS i) (hS' i) (hC i).isSurface y) hp⟩)⟩

omit hX in
/-- Places on one connected part of the surface lie on one component. -/
theorem component_spot_eq {u v : D.MapVertex O O'} {A : Set (ℂ × ℝ)} (hA : IsPreconnected A)
    (hAC : A ⊆ P.actSurface C) (hu : (spot P D L c c' S S' u ∩ A).Nonempty)
    (hv : (spot P D L c c' S S' v ∩ A).Nonempty) :
    component (P.actSurface C) (spot P D L c c' S S' u) =
      component (P.actSurface C) (spot P D L c c' S S' v) := by
  obtain ⟨p, hp, hpA⟩ := hu
  obtain ⟨q, hq, hqA⟩ := hv
  have h := isConnected_spot hP hL hS hS' hC hG hD
  rw [Underlying.component_eq (h u).1.isPreconnected (h u).2 hp,
    Underlying.component_eq (h v).1.isPreconnected (h v).2 hq]
  exact connectedComponentIn_eq (hA.subset_connectedComponentIn hpA hAC hqA)

omit hX hG hL hS hS' hC hD in
/-- The vertical line over a marked point. -/
theorem mark_mem_spot (x : ArcEnd ι ks k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.mark x, t) ∈ spot P D L c c' S S' (D.endVertex O O' x) := by
  rcases x with q | ⟨i, p⟩
  · exact ⟨mark_outer hP q, ht⟩
  · exact ⟨(_, t), mk_mem_prod rfl ht, Prod.ext (mark_hole hP i p).symm rfl⟩

/-- Places that are joined in the glued surface lie on one component. -/
theorem component_spot_eq_of_mapAdj {u v : D.MapVertex O O'} (h : D.mapAdj X u v) :
    component (P.actSurface C) (spot P D L c c' S S' u) =
      component (P.actSurface C) (spot P D L c c' S S' v) := by
  have hcell := isCellUnion_actSurface hL hS hS' hC
  have hspot := isConnected_spot hP hL hS hS' hC hG hD
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have key : ∀ j {u v}, (spot P D L c c' S S' u ∩ cell P L c c' C j).Nonempty →
      (spot P D L c c' S S' v ∩ cell P L c c' C j).Nonempty →
        component (P.actSurface C) (spot P D L c c' S S' u) =
          component (P.actSurface C) (spot P D L c c' S S' v) := fun j u v =>
    component_spot_eq hP hL hS hS' hC hG hD (hcell.isConnected j).isPreconnected
      (hcell.cell_subset j)
  have key' : ∀ {u v}, (spot P D L c c' S S' u ∩ spot P D L c c' S S' v).Nonempty →
        component (P.actSurface C) (spot P D L c c' S S' u) =
          component (P.actSurface C) (spot P D L c c' S S' v) := fun {u v} h =>
    component_spot_eq hP hL hS hS' hC hG hD (hspot v).1.isPreconnected (hspot v).2 h
      (by rw [inter_self]; exact (hspot v).1.nonempty)
  rcases h with ⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
      ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
      ⟨q, rfl, rfl⟩
  · have h2 : ∀ y, edge (c i) (c' i) y ⊆ component (C i) (edge (c i) (c' i) y) := fun y =>
      Underlying.subset_component (Reading.edge_subset (hS i) (hS' i) (hC i).isSurface y)
    refine key (Sum.inr (Sum.inr ⟨i, p⟩)) ?_ ?_
    · exact ((hspot (D.holePort O O' i p)).1.nonempty).mono fun _ h => ⟨h, image_mono (h2 p) h⟩
    · refine ((hspot (D.holePort O O' i p')).1.nonempty).mono fun _ h' => ⟨h', image_mono ?_ h'⟩
      exact (h2 p').trans (((hX i).rel_iff p p').1 h).superset
  · exact key (Sum.inl x) ⟨(P.mark x, 0), mark_mem_spot hP x h0, mark_mem_arcAt x, h0⟩
      ⟨(P.mark (D.pair x), 0), mark_mem_spot hP _ h0, arcAt_pair hG x ▸ mark_mem_arcAt _, h0⟩
  · obtain ⟨z, hz⟩ := (hL.mapsTo (mem_univ l)).2.nonempty
    exact key (Sum.inr (Sum.inl l)) ⟨(z, 1), ⟨hz, rfl⟩, hz, h1⟩ ⟨(z, 0), ⟨hz, rfl⟩, hz, h0⟩
  · obtain ⟨z, hz⟩ := ((DiskCob3.isReading_iff.1 (hS i)).2.mapsTo (mem_univ l)).2.nonempty
    exact key' ⟨(P.coord i z, 1), ⟨⟨z, hz, inHole_eq_coord (E := fun i => (S i).picture) rfl z⟩,
      rfl⟩, (z, 1), ⟨hz, rfl⟩, rfl⟩
  · obtain ⟨z, hz⟩ := ((DiskCob3.isReading_iff.1 (hS' i)).2.mapsTo (mem_univ l)).2.nonempty
    exact key' ⟨(P.coord i z, 0), ⟨⟨z, hz, inHole_eq_coord (E := fun i => (S' i).picture) rfl z⟩,
      rfl⟩, (z, 0), ⟨hz, rfl⟩, rfl⟩
  · refine key' ⟨(P.mark (ArcDiagram.seamEnd z), 1), ⟨?_, rfl⟩, ?_⟩
    · exact mark_seamEnd_mem hP hS hG γ hz
    · rw [ArcDiagram.seamVertex_eq_endVertex]
      exact mark_mem_spot hP _ h1
  · refine key' ⟨(P.mark (ArcDiagram.seamEnd z), 0), ⟨?_, rfl⟩, ?_⟩
    · exact mark_seamEnd_mem hP hS' hG γ hz
    · rw [ArcDiagram.seamVertex_eq_endVertex]
      exact mark_mem_spot hP _ h0
  · obtain ⟨A, hA, h⟩ := (DiskCob3.isReading_iff.1 (isReading_place hP hG hS hL hD)).1 q
    obtain ⟨ε, hε, htop⟩ := (isCobordism_actSurface hP hC).exists_top
    refine component_spot_eq hP hL hS hS' hC hG hD (A := A ×ˢ {1})
      (h.isPreconnected.prod isPreconnected_singleton) ?_
      ⟨(_, 1), mk_mem_prod rfl h1, mk_mem_prod h.left_mem rfl⟩
      ⟨(_, 1), mk_mem_prod rfl h1, mk_mem_prod h.right_mem rfl⟩
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact (htop z 1 (by linarith) le_rfl).2 (subset_of_mem_pieces hA hz)
  · obtain ⟨A, hA, h⟩ := (DiskCob3.isReading_iff.1 (isReading_place hP hG hS' hL hD)).1 q
    obtain ⟨ε, hε, hbot⟩ := (isCobordism_actSurface hP hC).exists_bottom
    refine component_spot_eq hP hL hS hS' hC hG hD (A := A ×ˢ {0})
      (h.isPreconnected.prod isPreconnected_singleton) ?_
      ⟨(_, 0), mk_mem_prod rfl h0, mk_mem_prod h.left_mem rfl⟩
      ⟨(_, 0), mk_mem_prod rfl h0, mk_mem_prod h.right_mem rfl⟩
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact (hbot z 0 le_rfl hε).2 (subset_of_mem_pieces hA hz)

omit hP hL hS hS' hC hX hG hD in
variable (X) in
/-- Every place lies on one component with a piece. -/
theorem exists_mapGlue_cellVertex (u : D.MapVertex O O') :
    ∃ j, (D.mapGlue X).r u (cellVertex D O O' j) := by
  rcases u with (q | (l | ⟨i, l⟩ | γ) | (l | ⟨i, l⟩ | γ)) | ⟨i, y⟩
  · exact ⟨Sum.inl (Sum.inl q), .refl _⟩
  · exact ⟨Sum.inr (Sum.inl l), .refl _⟩
  · exact ⟨Sum.inr (Sum.inr ⟨i, Sum.inr (Sum.inl l)⟩),
      .rel _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩))))⟩
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    refine ⟨Sum.inl (ArcDiagram.seamEnd z), .rel _ _ ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl,
      (D.seamVertex_eq_endVertex O O' z).symm⟩)))))
  · exact ⟨Sum.inr (Sum.inl l), .symm _ _ (.rel _ _ (Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩))))⟩
  · exact ⟨Sum.inr (Sum.inr ⟨i, Sum.inr (Sum.inr l)⟩),
      .rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))))⟩
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    refine ⟨Sum.inl (ArcDiagram.seamEnd z), .rel _ _ ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl,
      (D.seamVertex_eq_endVertex O O' z).symm⟩))))))
  · exact ⟨Sum.inr (Sum.inr ⟨i, y⟩), .refl _⟩

omit hX in
/-- The component through a piece. -/
theorem component_cell_eq (j : Cell D O O') :
    component (P.actSurface C) (cell P L c c' C j) =
      component (P.actSurface C) (spot P D L c c' S S' (cellVertex D O O' j)) := by
  have hcell := isCellUnion_actSurface hL hS hS' hC
  have hspot := isConnected_spot hP hL hS hS' hC hG hD (cellVertex D O O' j)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨p, hp, hp'⟩ : (spot P D L c c' S S' (cellVertex D O O' j) ∩
      cell P L c c' C j).Nonempty := by
    rcases j with x | l | ⟨i, y⟩
    · exact ⟨(P.mark x, 0), mark_mem_spot hP x h0, mark_mem_arcAt x, h0⟩
    · obtain ⟨z, hz⟩ := (hL.mapsTo (mem_univ l)).2.nonempty
      exact ⟨(z, 1), ⟨hz, rfl⟩, hz, h1⟩
    · exact hspot.1.nonempty.mono fun _ h => ⟨h, image_mono (Underlying.subset_component
        (Reading.edge_subset (hS i) (hS' i) (hC i).isSurface y)) h⟩
  rw [Underlying.component_eq (hcell.isConnected j).isPreconnected (hcell.cell_subset j) hp',
    Underlying.component_eq hspot.1.isPreconnected hspot.2 hp]

/-- **The components of the glued surface** are those of the surface in the cylinder. -/
theorem mapGlue_iff {u v : D.MapVertex O O'} : (D.mapGlue X).r u v ↔
    component (P.actSurface C) (spot P D L c c' S S' u) =
      component (P.actSurface C) (spot P D L c c' S S' v) := by
  have h1 : ∀ {u v : D.MapVertex O O'}, (D.mapGlue X).r u v →
      component (P.actSurface C) (spot P D L c c' S S' u) =
        component (P.actSurface C) (spot P D L c c' S S' v) := fun h =>
    Setoid.eqvGen_le (s := Setoid.ker fun u => component (P.actSurface C) (spot P D L c c' S S' u))
      (fun _ _ => component_spot_eq_of_mapAdj hP hL hS hS' hC hX hG hD) h
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨j, hj⟩ := exists_mapGlue_cellVertex X u
  obtain ⟨j', hj'⟩ := exists_mapGlue_cellVertex X v
  have h2 := component_cell_eq hP hL hS hS' hC hG hD
  refine (D.mapGlue X).trans hj ((D.mapGlue X).trans ?_ ((D.mapGlue X).symm hj'))
  have h3 := (isCellUnion_actSurface hL hS hS' hC).component_eq_iff.1
    ((h2 j).trans ((h1 hj).symm.trans (h.trans ((h1 hj').trans (h2 j').symm))))
  exact Setoid.eqvGen_le (s := Setoid.comap (cellVertex D O O') (D.mapGlue X))
    (fun _ _ => mapGlue_of_cell_inter hP hL hS hS' hC hX hG) h3

end BarNatan.ArcPicture

end
