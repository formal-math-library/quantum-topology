/-
The abstract cobordism that underlies a placed surface.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Euler
import Canon.Lemmas.BarNatan.PlanarDegree
import Canon.Lemmas.BarNatan.Underlying.Functor

/-!
# The cobordism underlying a placed surface

If surfaces are placed into the cylinders over the holes of a picture, the abstract cobordism that
underlies the resulting surface is the one that the wiring diagram makes of the cobordisms that
underlie the surfaces in the holes.

## Main definitions and results

* `RefinedNotions.ArcPicture.placeIso`: the smoothing of a placed curve.
* `RefinedNotions.ArcPicture.closedPieces_surface`: the closed components of a placed surface.
* `RefinedNotions.ArcPicture.ofIso_placeIso_comp_map`: the cobordism underlying a placed surface.
-/

open Set Metric Function FurtherNotions BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying
  AlgebraicTopology

noncomputable section

namespace RefinedNotions.ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} {P : ArcPicture ks p}
  {D : ArcDiagram (Fin d) ks k} {S S' : Fin d → Set ℂ} {C : Fin d → Set (ℂ × ℝ)}
  (hP : P.IsPictureOf D) (hS : ∀ i, IsSmoothing (range (markedPoint (ks i))) (S i))
  (hS' : ∀ i, IsSmoothing (range (markedPoint (ks i))) (S' i))
  (hD : D.IsDrawable)

/-- **The smoothing of a placed curve** is the one that the wiring diagram makes of the smoothings
in the holes, with other names for the loops. -/
def placeIso : (P.curveSmoothing hS).Iso (D.smoothing (holeSmoothing hS)) :=
  (exists_iso_smoothing hP hS hD).choose

/-- The points chosen on the loops lie on them. -/
theorem loopPoint_mem (l : D.SmoothingLoop (holeSmoothing hS)) :
    loopPoint hP hS l ∈ ((placeIso hP hS hD).loop.symm l).1 :=
  (exists_iso_smoothing hP hS hD).choose_spec l

variable {hS hS'} (hC : ∀ i, IsCobordism (range (markedPoint (ks i))) (S' i) (S i) (C i))
  {X : ∀ i, Cobordism (holeSmoothing hS i) (holeSmoothing hS' i)}
  (hX : ∀ i, IsUnderlying _ (hS i) (hS' i) (C i) (X i))
include hC

/-- **The components through the ports** of a placed surface are the components through cells. -/
theorem exists_component_edge_eq (X : ∀ i, Cobordism (holeSmoothing hS i) (holeSmoothing hS' i))
    (x : Port (D.smoothing (holeSmoothing hS)) (D.smoothing (holeSmoothing hS'))) :
    ∃ a, component (P.surface C) (edge _ (P.isSmoothing_curve hS) (P.isSmoothing_curve hS')
        ((portEquiv (placeIso hP hS hD) (placeIso hP hS' hD)).symm x)) =
          component (P.surface C) (cell hP hS hS' C a) ∧
      (D.mapGlue X).r (D.outPort _ _ x) (cellVertex D _ _ a) := by
  have hcells := isCellUnion_surface hP hC (hS := hS) (hS' := hS')
  have hU := P.isCobordism_surface hC
  have key : ∀ {a y q}, q ∈ edge _ (P.isSmoothing_curve hS) (P.isSmoothing_curve hS') y →
      q ∈ cell hP hS hS' C a →
      component (P.surface C) (edge _ (P.isSmoothing_curve hS) (P.isSmoothing_curve hS') y) =
        component (P.surface C) (cell hP hS hS' C a) := fun {a y q} h h' =>
    eq_component (hcells.isConnected a) (hcells.cell_subset a)
      (component_edge_mem_pieces P.strictMono_arg (P.isSmoothing_curve hS) hU y) h'
      (subset_component (edge_subset P.strictMono_arg (P.isSmoothing_curve hS) hU y) h)
  rcases x with q | l | l
  · exact ⟨Sum.inl (Sum.inl (Sum.inl q)), key (q := (p q, 0)) ⟨rfl, by simp⟩
      ⟨hP.point_mem_strand (Sum.inl q), by simp⟩, (D.mapGlue X).refl _⟩
  · obtain ⟨a, ha, h⟩ := exists_upper_mem_cell hP hC X l
    exact ⟨a, key (q := (loopPoint hP hS l, 1)) ⟨loopPoint_mem hP hS hD l, rfl⟩ ha, h⟩
  · obtain ⟨a, ha, h⟩ := exists_lower_mem_cell hP hC X l
    exact ⟨a, key (q := (loopPoint hP hS' l, 0)) ⟨loopPoint_mem hP hS' hD l, rfl⟩ ha, h⟩

include hP hX hD in
/-- **The closed components of a placed surface** are those of the surfaces in the holes. -/
theorem closedPieces_surface :
    closedPieces (P.surface C) = ⋃ i, image (P.place i) '' closedPieces (C i) := by
  have hcells := isCellUnion_surface hP hC (hS := hS) (hS' := hS')
  have hCs := fun i => (hC i).2.2.2.1
  have := fun i => locallyConnectedSpace_of_isCobordism (hC i)
  have hsub : ∀ i, ⋃₀ closedPieces (C i) ⊆ C i := fun i =>
    sUnion_subset fun Q hQ => subset_of_mem_pieces hQ.1
  have hcl : ∀ i, IsClosed (P.place i '' ⋃₀ closedPieces (C i)) := fun i =>
    (((hC i).2.2.1.of_isClosed_subset (isClosed_sUnion_of_subset_pieces (hC i).2.2.1
      fun _ h => h.1).1 (hsub i)).image_of_continuousOn
        ((P.continuousOn_place i).mono ((hsub i).trans (hCs i)))).isClosed
  have hrest : pieces (⋃ i, P.place i '' ⋃₀ closedPieces (C i)) =
      ⋃ i, image (P.place i) '' closedPieces (C i) := by
    rw [pieces_iUnion hcl fun i j hij => disjoint_left.2 ?_]
    · refine iUnion_congr fun i => Eq.trans ?_
        (congrArg _ (pieces_sUnion fun Q (h : Q ∈ closedPieces (C i)) => h.1))
      unfold pieces
      rw [image_image, image_image]
      refine image_congr fun x hx => (image_connectedComponentIn_of_invOn
        ((P.continuousOn_place i).mono ((hsub i).trans (hCs i)))
        (P.continuous_unplace i).continuousOn (mapsTo_image _ _)
        (P.invOn_unplace i ((hsub i).trans (hCs i))) ?_ hx).symm
      rintro _ ⟨q, hq, rfl⟩
      rwa [P.unplace_place i (hCs i (hsub i hq))]
    · rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
      exact hij (P.eq_of_place_eq (hCs j (hsub j hq')) (hCs i (hsub i hq)) h).1.symm
  have hU := P.isCobordism_surface hC
  ext V
  constructor
  · intro hV
    rcases hcells.pieces_eq.subset hV.1 with ⟨a, rfl⟩ | h
    · obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort X (cellVertex D _ _ a)
      obtain ⟨b, hb, hbx⟩ := exists_component_edge_eq hP hD hC X x
      refine absurd hV ?_
      have h1 := (component_cell_eq_iff hP hC hX hD).2 ((D.mapGlue X).trans hx hbx)
      show component (P.surface C) (cell hP hS hS' C a) ∉ _
      rw [h1, ← hb]
      exact component_edge_notMem_closedPieces P.strictMono_arg (P.isSmoothing_curve hS) hU _
    · exact hrest.subset h
  · intro h
    refine ⟨hcells.pieces_eq.symm.subset (Or.inr (hrest.symm.subset h)), ?_⟩
    obtain ⟨i, Q, hQ, rfl⟩ := mem_iUnion.1 h
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨mem_ball_zero_iff.2 (P.norm_hole_lt_one i ?_), (hQ.2 hq).2⟩
    exact (expand_spec (mem_closedBall_zero_iff.1 (hCs i (subset_of_mem_pieces hQ.1 hq)).1)).1.trans
      (by norm_num)

include hX in
/-- **The cobordism underlying a placed surface** is the one that the wiring diagram makes of the
cobordisms in the holes. -/
theorem ofIso_placeIso_comp_map {M : Cobordism (P.curveSmoothing hS) (P.curveSmoothing hS')}
    (hM : IsUnderlying _ (P.isSmoothing_curve hS) (P.isSmoothing_curve hS') (P.surface C) M) :
    (Cobordism.ofIso (placeIso hP hS hD)).comp (D.map X) =
      M.comp (Cobordism.ofIso (placeIso hP hS' hD)) := by
  have hrel : ∀ x y, (D.map X).rel.r x y ↔
      M.rel.r ((portEquiv (placeIso hP hS hD) (placeIso hP hS' hD)).symm x)
        ((portEquiv (placeIso hP hS hD) (placeIso hP hS' hD)).symm y) := fun x y => by
    obtain ⟨a, ha, hxa⟩ := exists_component_edge_eq hP hD hC X x
    obtain ⟨b, hb, hyb⟩ := exists_component_edge_eq hP hD hC X y
    rw [hM.rel_iff, ha, hb, component_cell_eq_iff hP hC hX hD]
    exact ⟨fun h => (D.mapGlue X).trans ((D.mapGlue X).symm hxa) ((D.mapGlue X).trans h hyb),
      fun h => (D.mapGlue X).trans hxa ((D.mapGlue X).trans h ((D.mapGlue X).symm hyb))⟩
  refine Cobordism.ofIso_comp_eq_comp_ofIso_of_weight _ _ _ _ hrel (fun x => ?_) ?_
  · obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (holeSmoothing hS i).even
    obtain ⟨a, ha, hxa⟩ := exists_component_edge_eq hP hD hC X x
    have hcls : D.mapCls X (D.outPort _ _ x) = D.mapCls X (cellVertex D _ _ a) :=
      (D.mapCls_eq_iff X _ _).2 ((D.mapGlue X).symm hxa)
    have hcount : pointCount (Finset.univ.filter fun y => D.outPort _ _ y ∈
        D.mapCls X (D.outPort _ _ x)) = pointCount (M.cls ((portEquiv (placeIso hP hS hD)
          (placeIso hP hS' hD)).symm x)) :=
      congrArg Finset.card (Finset.filter_congr fun q _ => by
        rw [Finset.mem_filter_univ, D.mem_mapCls, M.mem_cls]
        exact hrel x (Sum.inl q))
    rw [ArcDiagram.weight_map D t ht (hD.smoothing_pair _) (hD.smoothing_pair _), Cobordism.weight,
      partWeight, ← hM.euler_eq, ha, eulerCharacteristic_component_surface hP hC hX hD, ← hcls,
      hcount, add_sub_cancel_right]
  · refine Multiset.ext.2 fun g => ?_
    have := fun i => locallyConnectedSpace_of_isCobordism (hC i)
    set Q := fun i => {V ∈ closedPieces (C i) | eulerCharacteristic V = 2 - 2 * (g : ℤ)}
    have hsub : ∀ i, ∀ V ∈ Q i, V ⊆ solidCylinder := fun i V hV =>
      (subset_of_mem_pieces hV.1.1).trans (hC i).2.2.2.1
    have hset : {V ∈ closedPieces (P.surface C) | eulerCharacteristic V = 2 - 2 * (g : ℤ)} =
        ⋃ i, image (P.place i) '' Q i := by
      have hχ : ∀ i, ∀ V ∈ closedPieces (C i), eulerCharacteristic ↥(P.place i '' V) =
          eulerCharacteristic V := fun i V hV => by
        obtain ⟨e⟩ := P.nonempty_homeomorph_place i
          ((subset_of_mem_pieces hV.1).trans (hC i).2.2.2.1)
        exact (eulerCharacteristic_eq_of_homeomorph e).symm
      rw [closedPieces_surface hP hD hC hX]
      ext V
      constructor
      · rintro ⟨hV, h⟩
        obtain ⟨i, W, hW, rfl⟩ := mem_iUnion.1 hV
        exact mem_iUnion.2 ⟨i, W, ⟨hW, (hχ i W hW).symm.trans h⟩, rfl⟩
      · intro hV
        obtain ⟨i, W, ⟨hW, h⟩, rfl⟩ := mem_iUnion.1 hV
        exact ⟨mem_iUnion.2 ⟨i, W, hW, rfl⟩, (hχ i W hW).trans h⟩
    rw [hM.count_closed, hset, ncard_iUnion_of_finite (fun i => ((finite_pieces (hC i).2.2.1).subset
      fun V (h : V ∈ Q i) => h.1.1).image _) fun i j hij => disjoint_left.2 ?_,
      finsum_eq_sum_of_fintype]
    · show Multiset.count g (∑ i, (X i).closed) = _
      rw [Multiset.count_sum']
      refine Finset.sum_congr rfl fun i _ =>
        ((hX i).count_closed g).trans (InjOn.ncard_image ?_).symm
      exact fun V hV W hW => ((P.injOn_place i).image_eq_image_iff (hsub i V hV) (hsub i W hW)).1
    · rintro _ ⟨V, hV, rfl⟩ ⟨W, hW, h⟩
      obtain ⟨q, hq⟩ := nonempty_of_mem_pieces hV.1.1
      obtain ⟨q', hq', h⟩ := h.symm.subset (mem_image_of_mem _ hq)
      exact hij (P.eq_of_place_eq (hsub j W hW hq') (hsub i V hV hq) h).1.symm

end RefinedNotions.ArcPicture

end
