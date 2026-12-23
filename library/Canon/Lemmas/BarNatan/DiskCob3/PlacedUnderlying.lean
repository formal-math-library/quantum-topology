/-
The abstract cobordisms that underlie embedded cobordisms placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.DegreeEuler
import Canon.Lemmas.BarNatan.DiskCob3.PlacedCells

/-!
# The abstract cobordisms that underlie placed cobordisms

Embedded cobordisms are placed into the cylinders over the holes of a picture.  The abstract
cobordism that underlies the result is glued from those that underlie the parts, as the wiring
diagram of the picture prescribes.

## Main result

* `BarNatan.ArcPicture.isUnderlying_actSurface`
-/

open Set Metric Topology FurtherNotions AlgebraicTopology Jordan

noncomputable section

namespace BarNatan

open Underlying (component closedPieces)

/-- A surface has finitely many components. -/
theorem DiskCob3.IsCobordism.finite_pieces {k : ℕ} {S S' : DiskCob3 (circlePoints k)}
    {C : Set (ℂ × ℝ)} (hC : IsCobordism S S' C) : (pieces C).Finite :=
  have := DiscSystem.locallyConnectedSpace_of_isCobordism (finite_range _) hC
  FurtherNotions.finite_pieces hC.isCompact

section Sum

open scoped Classical

variable {k : ℕ} {O O' : BarNatan.Smoothing k} {c : O.Loop → Set ℂ} {c' : O'.Loop → Set ℂ}
  {C : Set (ℂ × ℝ)} {X : Cobordism O O'} (h : DiskCob3.IsUnderlying c c' C X)

include h

/-- A sum over components of a surface, as a sum over components of the abstract cobordism. -/
theorem DiskCob3.IsUnderlying.sum_image {M : Type*} [AddCommMonoid M] {f : Set (ℂ × ℝ) → M}
    {g : Finset (Port O O') → M} (hfg : ∀ x, f (component C (edge c c' x)) = g (X.cls x))
    (T : Finset (Port O O')) :
    ∑ Q ∈ T.image (fun x => component C (edge c c' x)), f Q = ∑ r ∈ T.image X.cls, g r := by
  have hcls : ∀ x, ⋃ y ∈ X.cls x, component C (edge c c' y) = component C (edge c c' x) := fun x =>
    Subset.antisymm (iUnion₂_subset fun y hy => ((h.rel_iff x y).1 (X.mem_cls.1 hy)).ge)
      (subset_iUnion₂_of_subset x (X.mem_cls.2 (X.rel.refl x)) subset_rfl)
  have h1 : T.image (fun x => component C (edge c c' x)) =
      (T.image X.cls).image fun r => ⋃ y ∈ r, component C (edge c c' y) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => (hcls x).symm
  rw [h1, Finset.sum_image]
  · refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hr
    rw [hcls, hfg]
  · intro r hr r' hr' hrr
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hr'
    simp only [hcls] at hrr
    exact X.cls_eq_of_rel ((h.rel_iff x x').2 hrr)

/-- The Euler characteristics of some components of a surface. -/
theorem DiskCob3.IsUnderlying.two_mul_sum {T : Finset (Port O O')}
    (hT : ∀ x ∈ T, ∀ y, X.rel.r x y → y ∈ T) :
    2 * ∑ Q ∈ T.image (fun x => component C (edge c c' x)), eulerCharacteristic Q =
      2 * ∑ r ∈ T.image X.cls, partWeight O O' (r.sup X.genus) r + pointCount T := by
  have h2 := sum_card_image_filter_cls X.rel T hT (Finset.univ : Finset (Fin k))
    (Sum.inl : Fin k → Port O O') id (fun b b' (h : b = b') => h ▸ X.rel.refl _)
  simp only [Finset.image_id] at h2
  have h3 : ∑ r ∈ T.image X.cls, pointCount r = pointCount T := h2
  rw [Finset.mul_sum, Finset.mul_sum, ← h3, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine h.sum_image (f := fun Q => 2 * eulerCharacteristic Q) (fun x => ?_) T
  obtain ⟨m, hm⟩ := X.even_pointCount_cls x
  rw [h.euler_eq, X.sup_genus_cls, partWeight, hm, ← two_mul, Nat.mul_div_cancel_left _ two_pos]
  push_cast
  ring

end Sum

namespace ArcPicture

open DiskCob3 (IsCobordism edge)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k}
  {D : ArcDiagram ι ks k} {L : Fin D.loops → Set ℂ} {O O' : ∀ i, Smoothing (ks i)}
  {c : ∀ i, (O i).Loop → Set ℂ} {c' : ∀ i, (O' i).Loop → Set ℂ} {C : ι → Set (ℂ × ℝ)}
  (hP : P.IsCollared) (hL : BijOn L univ {A ∈ P.arcs | IsJordanCurve A})
  {S S' : ∀ i, DiskCob3.Smoothing (circlePoints (ks i))} (hS : ∀ i, (S i).IsReading (O i) (c i))
  (hS' : ∀ i, (S' i).IsReading (O' i) (c' i)) (hC : ∀ i, IsCobordism (S i) (S' i) (C i))
  {X : ∀ i, Cobordism (O i) (O' i)} (hX : ∀ i, DiskCob3.IsUnderlying (c i) (c' i) (C i) (X i))
  (hG : ∀ x, ∃ A ∈ P.arcs, IsArc A (P.mark x) (P.mark (D.pair x))) (hD : D.IsDrawable)

include hP hL hS hS' hC hX hG hD

/-- The places on a component. -/
theorem subset_component_spot_iff {u v : D.MapVertex O O'} {A : Set (ℂ × ℝ)} (hA : IsPreconnected A)
    (hAC : A ⊆ P.actSurface C) (hv : (spot P D L c c' S S' v ∩ A).Nonempty) :
    A ⊆ component (P.actSurface C) (spot P D L c c' S S' u) ↔ v ∈ D.mapCls X u := by
  have hspot := isConnected_spot hP hL hS hS' hC hG hD
  obtain ⟨p, hp, hpA⟩ := hv
  have h1 : component (P.actSurface C) (spot P D L c c' S S' v) = connectedComponentIn _ p :=
    Underlying.component_eq (hspot v).1.isPreconnected (hspot v).2 hp
  rw [D.mem_mapCls, mapGlue_iff hP hL hS hS' hC hX hG hD]
  constructor
  · intro h
    exact Underlying.eq_component (hspot v).1 (hspot v).2
      (Underlying.component_mem_pieces (hspot u).1 (hspot u).2) hp (h hpA)
  · intro h
    rw [h, h1]
    exact hA.subset_connectedComponentIn hpA hAC

/-- The components of the cobordisms on a component of the surface. -/
theorem mem_pieces_and_subset_iff {u : D.MapVertex O O'} {i : ι} {Q : Set (ℂ × ℝ)} :
    (Q ∈ pieces (C i) ∧ Prod.map (P.coord i) id '' Q ⊆
        component (P.actSurface C) (spot P D L c c' S S' u)) ↔
      ∃ y, D.holePort O O' i y ∈ D.mapCls X u ∧ component (C i) (edge (c i) (c' i) y) = Q := by
  have hcell := isCellUnion_actSurface hL hS hS' hC
  have hm := fun y => Reading.component_edge_mem_pieces (hS i) (hS' i) (hC i).isSurface y
  have hy : ∀ y, Prod.map (P.coord i) id '' component (C i) (edge (c i) (c' i) y) ⊆
      component (P.actSurface C) (spot P D L c c' S S' u) ↔ D.holePort O O' i y ∈ D.mapCls X u :=
    fun y => subset_component_spot_iff hP hL hS hS' hC hX hG hD
      (hcell.isConnected (Sum.inr (Sum.inr ⟨i, y⟩))).isPreconnected
      (hcell.cell_subset (Sum.inr (Sum.inr ⟨i, y⟩)))
      ((isConnected_spot hP hL hS hS' hC hG hD (D.holePort O O' i y)).1.nonempty.mono fun _ h =>
        ⟨h, image_mono (Underlying.subset_component
          (Reading.edge_subset (hS i) (hS' i) (hC i).isSurface y)) h⟩)
  constructor
  · rintro ⟨hQ, h⟩
    rcases Reading.exists_eq_component_edge_or (hS i) (hS' i) (hC i).isSurface hQ
      with ⟨y, rfl⟩ | hQi
    · exact ⟨y, (hy y).1 h, rfl⟩
    · obtain ⟨q, hq⟩ := nonempty_of_mem_pieces hQ
      have hq' := h (mem_image_of_mem _ hq)
      obtain ⟨j, hj⟩ := exists_mapGlue_cellVertex X u
      rw [(mapGlue_iff hP hL hS hS' hC hX hG hD).1 hj,
        ← component_cell_eq hP hL hS hS' hC hG hD, hcell.component_cell] at hq'
      obtain ⟨j', -, hq'⟩ := mem_iUnion₂.1 hq'
      exact absurd (mem_image_of_mem _ hq) (disjoint_left.1 (disjoint_cell_place hS hS' hC j' hQ hQi
        fun l => (hL.mapsTo (mem_univ l)).1) hq')
  · rintro ⟨y, h, rfl⟩
    exact ⟨hm y, (hy y).2 h⟩

/-- **The Euler characteristic of a component** is the sum of the weights of its parts in the holes,
plus half the number of its ends on the outer circle. -/
theorem two_mul_eulerCharacteristic_spot (u : D.MapVertex O O') :
    2 * eulerCharacteristic ↥(component (P.actSurface C) (spot P D L c c' S S' u)) =
      pointCount (Finset.univ.filter fun x => D.outPort O O' x ∈ D.mapCls X u) +
        2 * D.mapWeight X (D.mapCls X u) := by
  classical
  have hspot := isConnected_spot hP hL hS hS' hC hG hD
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hmark : ∀ y, (P.mark y, (0 : ℝ)) ∈ component (P.actSurface C) (spot P D L c c' S S' u) ↔
      D.endVertex O O' y ∈ D.mapCls X u := fun y => by
    have h1 := mark_mem_spot (D := D) (L := L) (c := c) (c' := c') (S := S) (S' := S') hP y h0
    rw [← subset_component_spot_iff hP hL hS hS' hC hX hG hD (A := {(P.mark y, 0)})
      isPreconnected_singleton (singleton_subset_iff.2 ((hspot _).2 h1)) ⟨_, h1, rfl⟩,
      singleton_subset_iff]
  have h := (two_mul_eulerCharacteristic_of_mem_pieces hP hC
    (Underlying.component_mem_pieces (hspot u).1 (hspot u).2)).2
  have hi : ∀ i, (2 * (∑ᶠ Q ∈ {Q ∈ pieces (C i) | Prod.map (P.coord i) id '' Q ⊆
        component (P.actSurface C) (spot P D L c c' S S' u)}, eulerCharacteristic Q) : ℤ) -
      {p | (P.mark (Sum.inr ⟨i, p⟩), (0 : ℝ)) ∈
        component (P.actSurface C) (spot P D L c c' S S' u)}.ncard =
      2 * ((Finset.univ.filter fun p => D.holePort O O' i p ∈ D.mapCls X u).image (X i).cls).sum
        fun r => partWeight (O i) (O' i) (r.sup (X i).genus) r := fun i => by
    have h1 : {Q ∈ pieces (C i) | Prod.map (P.coord i) id '' Q ⊆
        component (P.actSurface C) (spot P D L c c' S S' u)} =
          ↑((Finset.univ.filter fun p => D.holePort O O' i p ∈ D.mapCls X u).image
            fun y => component (C i) (edge (c i) (c' i) y)) := by
      ext Q
      rw [Finset.coe_image, Finset.coe_filter_univ]
      exact mem_pieces_and_subset_iff hP hL hS hS' hC hX hG hD
    have h2 : {p | (P.mark (Sum.inr ⟨i, p⟩), (0 : ℝ)) ∈
        component (P.actSurface C) (spot P D L c c' S S' u)}.ncard =
          pointCount (Finset.univ.filter fun p => D.holePort O O' i p ∈ D.mapCls X u) := by
      simp only [hmark, pointCount, Finset.mem_filter_univ]
      rw [← ncard_coe_finset, Finset.coe_filter_univ]
      rfl
    rw [h1, finsum_mem_coe_finset, (hX i).two_mul_sum, h2, add_sub_cancel_right]
    intro x hx y hxy
    rw [Finset.mem_filter_univ, D.mem_mapCls] at hx ⊢
    exact (D.mapGlue X).trans hx (.rel _ _ (Or.inl ⟨i, x, y, rfl, rfl, hxy⟩))
  rw [h, Finset.sum_congr rfl fun i _ => hi i, ← Finset.mul_sum]
  simp only [hmark, pointCount, Finset.mem_filter_univ]
  rw [← ncard_coe_finset, Finset.coe_filter_univ]
  rfl

omit hP hL hS hS' hC hX hG hD [Fintype ι] [DecidableEq ι] in
/-- Sets placed into different holes are disjoint. -/
theorem disjoint_place {i i' : ι} (h : i ≠ i') {Q Q' : Set (ℂ × ℝ)}
    (hQ : Q ⊆ CylinderCobordism.solidCylinder) (hQ' : Q' ⊆ CylinderCobordism.solidCylinder) :
    Disjoint (Prod.map (P.coord i) id '' Q) (Prod.map (P.coord i') id '' Q') := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq⟩
  refine coord_notMem_closedBall (P := P) h (mem_closedBall_zero_iff.1 (hQ hq).1) ?_
  rw [show P.coord i q.1 = P.coord i' q'.1 from (congrArg Prod.fst hqq).symm,
    P.coord_mem_closedBall]
  exact mem_closedBall_zero_iff.1 (hQ' hq').1

/-- **The closed components** of the surface are those of the cobordisms in the holes. -/
theorem closedPieces_actSurface : closedPieces (P.actSurface C) =
    ⋃ i, image (Prod.map (P.coord i) id) '' closedPieces (C i) := by
  have hcell := isCellUnion_actSurface hL hS hS' hC
  have hF := isCobordism_actSurface hP hC
  have h1 : pieces (P.closedRest C) =
      ⋃ i, image (Prod.map (P.coord i) id) '' closedPieces (C i) := by
    have h2 : P.closedRest C = ⋃₀ ⋃ i, image (Prod.map (P.coord i) id) '' closedPieces (C i) := by
      rw [sUnion_iUnion]
      exact iUnion_congr fun i => image_sUnion
    rw [h2]
    refine image_connectedComponentIn_sUnion
      (finite_iUnion fun i => ((hC i).finite_pieces.subset (sep_subset _ _)).image _) ?_ ?_
    · intro B hB
      obtain ⟨i, Q, hQ, rfl⟩ := mem_iUnion.1 hB
      have hc := P.isClosedEmbedding_place i
      refine ⟨hc.isClosedMap _ (isClosed_of_mem_pieces (hC i).isCompact.isClosed hQ.1), ?_⟩
      obtain ⟨⟨x, hx, rfl⟩, -⟩ := hQ
      exact (isConnected_connectedComponentIn_iff.2 hx).image _ hc.continuous.continuousOn
    · intro A hA B hB hne
      obtain ⟨i, Q, hQ, rfl⟩ := mem_iUnion.1 hA
      obtain ⟨i', Q', hQ', rfl⟩ := mem_iUnion.1 hB
      rcases eq_or_ne i i' with rfl | hi
      · refine (disjoint_image_iff (P.isClosedEmbedding_place i).injective).2 ?_
        exact disjoint_left.2 fun _ hx hx' => hne
          (congrArg _ (Underlying.eq_of_mem_pieces hQ.1 hQ'.1 hx hx'))
      · exact disjoint_place hi ((subset_of_mem_pieces hQ.1).trans (hC i).subset_solidCylinder)
          ((subset_of_mem_pieces hQ'.1).trans (hC i').subset_solidCylinder)
  rw [← h1, closedPieces, hcell.pieces_eq]
  ext Q
  constructor
  · rintro ⟨⟨j, rfl⟩ | h, hQ⟩
    · obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort X (cellVertex D O O' j)
      refine absurd hQ ?_
      change ¬component (P.actSurface C) (cell P L c c' C j) ⊆ _
      rw [component_cell_eq hP hL hS hS' hC hG hD,
        (mapGlue_iff hP hL hS hS' hC hX hG hD).1 hx]
      exact Reading.not_component_edge_subset (isReading_place hP hG hS hL hD)
        (isReading_place hP hG hS' hL hD) hF.isSurface x
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    obtain ⟨i, Q, hQ, rfl⟩ := mem_iUnion.1 (h1.subset h)
    rintro _ ⟨p, hp, rfl⟩
    have h2 := hQ.2 hp
    exact ⟨P.closedBall_subset i ((P.coord_mem_closedBall i).2 (mem_ball_zero_iff.1 h2.1).le),
      h2.2⟩

/-- Counting the closed components of the surface by counting those of the cobordisms in the
holes. -/
theorem ncard_closedPieces_actSurface {p : Set (ℂ × ℝ) → Prop} {q : ι → Set (ℂ × ℝ) → Prop}
    (hpq : ∀ i, ∀ Q ∈ closedPieces (C i), p (Prod.map (P.coord i) id '' Q) ↔ q i Q) :
    {Q ∈ closedPieces (P.actSurface C) | p Q}.ncard =
      ∑ i, {Q ∈ closedPieces (C i) | q i Q}.ncard := by
  have h1 : {Q ∈ closedPieces (P.actSurface C) | p Q} =
      ⋃ i, image (Prod.map (P.coord i) id) '' {Q ∈ closedPieces (C i) | q i Q} := by
    have h2 := closedPieces_actSurface hP hL hS hS' hC hX hG hD
    refine Subset.antisymm (fun Q hQ => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨i, Q, h, rfl⟩ := mem_iUnion.1 (h2.subset hQ.1)
      exact mem_iUnion.2 ⟨i, Q, ⟨h, (hpq i Q h).1 hQ.2⟩, rfl⟩
    · rintro _ ⟨Q, hQ, rfl⟩
      exact ⟨h2.superset (mem_iUnion.2 ⟨i, Q, hQ.1, rfl⟩), (hpq i Q hQ.1).2 hQ.2⟩
  rw [h1, ncard_iUnion_of_finite, finsum_eq_sum_of_fintype]
  · exact Finset.sum_congr rfl fun i _ => ncard_image_of_injective _
      (image_injective.2 (P.isClosedEmbedding_place i).injective)
  · exact fun i => ((hC i).finite_pieces.subset fun _ h => h.1.1).image _
  · refine fun i i' hi => disjoint_left.2 ?_
    rintro _ ⟨Q, hQ, rfl⟩ ⟨Q', hQ', h⟩
    have h2 := disjoint_place (P := P) hi
      ((subset_of_mem_pieces hQ.1.1).trans (hC i).subset_solidCylinder)
      ((subset_of_mem_pieces hQ'.1.1).trans (hC i').subset_solidCylinder)
    rw [show _ '' Q' = _ '' Q from h, disjoint_self, bot_eq_empty, image_eq_empty] at h2
    exact (nonempty_of_mem_pieces hQ.1.1).ne_empty h2

/-- **The abstract cobordism that underlies placed surfaces** is glued from those that underlie the
parts. -/
theorem isUnderlying_actSurface : DiskCob3.IsUnderlying
    (placedLoop D (fun i => (O i).toArcDiagram) P (fun i => (S i).picture) L c)
    (placedLoop D (fun i => (O' i).toArcDiagram) P (fun i => (S' i).picture) L c')
    (P.actSurface C) (D.map X) where
  rel_iff x y := mapGlue_iff hP hL hS hS' hC hX hG hD
  euler_eq x := by
    obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (O i).even
    have h := two_mul_eulerCharacteristic_spot hP hL hS hS' hC hX hG hD (D.outPort O O' x)
    rw [← D.weight_map t ht (hD.smoothing_pair O) (hD.smoothing_pair O') X x, ← D.cls_map] at h
    obtain ⟨m, hm⟩ := (D.map X).even_pointCount_cls x
    rw [Cobordism.weight, partWeight, hm, ← two_mul, Nat.mul_div_cancel_left _ two_pos] at h
    change eulerCharacteristic ↥(component (P.actSurface C)
      (spot P D L c c' S S' (D.outPort O O' x))) = _
    push_cast at h
    linarith
  count_closed g := by
    rw [ncard_closedPieces_actSurface hP hL hS hS' hC hX hG hD
      (q := fun _ Q => eulerCharacteristic Q = 2 - 2 * (g : ℤ)) fun i Q _ => by
        rw [← eulerCharacteristic_eq_of_homeomorph
          ((P.isClosedEmbedding_place i).isEmbedding.homeomorphImage Q)]]
    change (∑ i, (X i).closed).count g = _
    rw [Multiset.count_sum']
    exact Finset.sum_congr rfl fun i _ => (hX i).count_closed g

end ArcPicture

end BarNatan

end
