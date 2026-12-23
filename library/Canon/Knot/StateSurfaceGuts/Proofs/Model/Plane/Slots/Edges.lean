/-
The edges of the faces at the slots of a code.
-/
import Canon.Knot.StateSurface.Proofs.Injective.DiscCircles
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Slots.Faces

/-!
# The edges between the slots

From the end of the strip at a slot that faces its band the frontier of the face follows the state
circle: over the boxes of the slots in between along their corner segments, between the boxes along
the curves of the diagram, up to the near end of the strip at the slot before it in the walk round
the face.  So the circle of a slot is that through the far end of its strip.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.SlotFrame.exists_edge`
* `SkeinStructure.StateSurface.BoxSystem.SlotFrame.circle_iff`
-/

open Set Filter Topology Metric
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf
  SkeinStructure.Guts.StripFigure

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {K : Set (EuclideanSpace ℝ (Fin 2))}

/-- A preconnected set in finitely many disjoint closed sets lies in each of them that it meets. -/
theorem subset_of_meets_member {α ι : Type*} [TopologicalSpace α] [Finite ι] {C : ι → Set α}
    (hC : ∀ i, IsClosed (C i)) (hd : Pairwise fun i j => Disjoint (C i) (C j)) {T : Set α}
    (hT : IsPreconnected T) (hsub : T ⊆ ⋃ i, C i) {i : ι} (h : (T ∩ C i).Nonempty) : T ⊆ C i := by
  intro a ha
  by_contra hai
  obtain ⟨b, -, hb, hb'⟩ := isPreconnected_closed_iff.1 hT (C i) (⋃ j ∈ {j | j ≠ i}, C j) (hC i)
    ((toFinite _).isClosed_biUnion fun j _ => hC j)
    (fun c hc => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hc)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_biUnion hji hj))
    h (by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub ha)
      exact ⟨a, ha, mem_biUnion (show j ≠ i from fun e => hai (e ▸ hj)) hj⟩)
  obtain ⟨j, hj, hbj⟩ := mem_iUnion₂.1 hb'
  exact disjoint_left.1 (hd hj) hbj hb

/-- A point of the state curves in the closure of a face is on its frontier. -/
theorem IsFace.mem_frontier_of_mem_closure (hK : X.IsFace K) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ X.stateCurves) (h : q ∈ closure K) : q ∈ frontier K :=
  hK.isOpen.frontier_eq ▸ ⟨h, fun hm => hK.subset_compl hm (Or.inl hq)⟩

/-- A connected part of the state curves outside the open diamonds is on the frontier of a face
when it meets it. -/
theorem IsFace.subset_frontier (hK : X.IsFace K) (S : X.StateDiscs)
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hT : IsPreconnected T) (hTs : T ⊆ X.stateCurves)
    (hTw : ∀ q ∈ T, ∀ x, q ∉ X.stripPlane x '' StripFigure.window) (h : (T ∩ frontier K).Nonempty) :
    T ⊆ frontier K := by
  intro a ha
  by_contra haK
  obtain ⟨q, hq, hqK, hq'⟩ := isPreconnected_closed_iff.1 hT (frontier K) (closure (T \ frontier K))
    isClosed_frontier isClosed_closure
    (fun c hc => (em (c ∈ frontier K)).imp id fun hn => subset_closure ⟨hc, hn⟩) h
    ⟨a, ha, subset_closure ⟨ha, haK⟩⟩
  obtain ⟨j, w, N, -, hwy, hNo, hwN, hNF, hside⟩ :=
    X.exists_sides S (Or.inl (hTs hq)) (hTw q hq)
  set g := S.param j
  obtain ⟨b, hb⟩ : ∃ b, (g '' (N ∩ circleSide b) ∩ K).Nonempty := by
    obtain ⟨k, hkN, hkK⟩ := mem_closure_iff.1 (frontier_subset_closure hqK) (g '' N)
      (g.isOpenMap _ hNo) ⟨w, hwN, hwy⟩
    obtain ⟨v, hv, rfl⟩ := hkN
    rcases (circleSide_union true).ge (mem_univ v) with hv' | hv' | hv'
    · exact ⟨true, _, mem_image_of_mem _ ⟨hv, hv'⟩, hkK⟩
    · exact ⟨false, _, mem_image_of_mem _ ⟨hv, hv'⟩, hkK⟩
    · exact absurd ((hNF v hv).2 (mem_sphere_zero_iff_norm.1 hv')) (hK.subset_compl hkK)
  obtain ⟨R, hRc, -, hRG, hNR⟩ := hside b
  have hRK : g '' R ⊆ K :=
    hK.subset_of_meets (hRc.image _ g.continuous.continuousOn) hRG
      (hb.mono (inter_subset_inter_left _ (image_mono hNR)))
  obtain ⟨c, hcN, hcT, hcK⟩ := mem_closure_iff.1 hq' (g '' N) (g.isOpenMap _ hNo) ⟨w, hwN, hwy⟩
  obtain ⟨v, hv, rfl⟩ := hcN
  have hv1 := (hNF v hv).1 (Or.inl (hTs hcT))
  refine hcK (hK.mem_frontier_of_mem_closure (hTs hcT) (closure_mono hRK
    (image_closure_subset_closure_image g.continuous (mem_image_of_mem _
      (closure_mono hNR (hNo.inter_closure ⟨hv, ?_⟩))))))
  cases b
  · simp only [circleSide, Bool.false_eq_true, if_false, closure_compl,
      interior_closedBall _ one_ne_zero, mem_compl_iff, mem_ball_zero_iff, hv1, lt_irrefl,
      not_false_eq_true]
  · simp only [circleSide, if_true, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hv1,
      le_refl]

variable {P : Diagram.PD} {o : P.Orientation} {S : X.StateDiscs}

namespace SlotFrame

variable (F : SlotFrame S o) (z : Fin (P.toLinkDiagram o).numCrossings × Fin 4)

/-- A rim of the drawing, in the plane. -/
def rim (j : Fin F.drawing.numDiscs) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | planeHeightHomeomorph (coordPairL q, (0 : ℝ)) ∈ range (F.drawing.disc j)}

/-- A point on a rim of the drawing lies over a state curve. -/
theorem exists_stateCurves_of_mem_rims {p : EuclideanSpace ℝ (Fin 3)}
    (h : p ∈ ⋃ j, F.drawing.disc j '' {w | ‖(w : ℂ)‖ = 1}) :
    ∃ q ∈ X.stateCurves, PlaneDiagram.lift q 0 = p := by
  obtain ⟨_, hq, rfl⟩ := F.drawing.rims.subset h
  rw [F.rims_eq] at hq
  obtain ⟨q, hq, rfl⟩ := hq
  exact ⟨q, hq, (planeHeightHomeomorph_coordPairL q 0).symm⟩

/-- The rims are the state curves. -/
theorem iUnion_rim : ⋃ j, F.rim j = X.stateCurves := by
  refine subset_antisymm (iUnion_subset fun j q hq => ?_) fun q hq => ?_
  · obtain ⟨w, hw⟩ := hq
    have h0 : F.drawing.disc j w 2 = 0 := by
      rw [hw]; exact (groundPoint_planeHeightHomeomorph _).2
    obtain ⟨q', hq', e⟩ := F.exists_stateCurves_of_mem_rims
      (mem_iUnion.2 ⟨j, w, (F.drawing.disc_height j w).2.1 h0, hw⟩)
    rw [planeHeightHomeomorph_coordPairL] at e
    exact (lift_inj.1 e).1 ▸ hq'
  · have : planeHeightHomeomorph (coordPairL q, (0 : ℝ)) ∈
        ⋃ j, F.drawing.disc j '' {w | ‖(w : ℂ)‖ = 1} :=
      F.drawing.rims.symm.subset ⟨coordPairL q, F.rims_eq.ge (mem_image_of_mem _ hq), rfl⟩
    obtain ⟨j, w, -, hw⟩ := mem_iUnion.1 this
    exact mem_iUnion.2 ⟨j, w, hw⟩

/-- A rim is a closed connected set. -/
theorem isClosed_rim_and_isPreconnected (j : Fin F.drawing.numDiscs) :
    IsClosed (F.rim j) ∧ IsPreconnected (F.rim j) := by
  have hd := (F.drawing.isEmbedding_disc j).continuous
  have hcz : Continuous (fun q : EuclideanSpace ℝ (Fin 2) =>
      planeHeightHomeomorph (coordPairL q, (0 : ℝ))) := by fun_prop
  refine ⟨(isCompact_range hd).isClosed.preimage hcz, ?_⟩
  have hv : Continuous vertProj := continuous_fst.comp liftHomeo.symm.continuous
  have hsph : IsPreconnected {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1} := by
    rw [← IsInducing.subtypeVal.isPreconnected_image,
      show Subtype.val '' {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1} = sphere (0 : ℂ) 1 from ?_]
    · exact isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1
    ext v
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw,
      fun hv => ⟨⟨v, sphere_subset_closedBall hv⟩, by simpa using hv, rfl⟩⟩
  convert hsph.image (fun w => vertProj (F.drawing.disc j w)) (hv.comp hd).continuousOn using 1
  ext q
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, (F.drawing.disc_height j w).2.1 ?_, ?_⟩
    · rw [hw]; exact (groundPoint_planeHeightHomeomorph _).2
    · simp only [hw, planeHeightHomeomorph_coordPairL, vertProj_lift]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w, ?_⟩
    rw [planeHeightHomeomorph_coordPairL, ← (F.drawing.disc_height j w).2.2 hw]
    exact (liftHomeo.right_inv _).symm

/-- Two rims are apart. -/
theorem disjoint_rim : Pairwise fun i j => Disjoint (F.rim i) (F.rim j) :=
  fun _ _ hij => disjoint_left.2 fun _ hq hq' =>
    disjoint_left.1 (F.drawing.disjoint_disc hij) hq hq'

/-- Two points on one rim are on one state circle, and conversely. -/
theorem exists_rim_iff_exists_circle {a b : EuclideanSpace ℝ (Fin 2)} :
    (∃ j, a ∈ F.rim j ∧ b ∈ F.rim j) ↔ ∃ k, a ∈ S.circle k ∧ b ∈ S.circle k := by
  constructor
  · rintro ⟨j, ha, hb⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (S.iUnion_eq.ge (F.iUnion_rim.le (mem_iUnion.2 ⟨j, ha⟩)))
    refine ⟨k, hk, subset_of_meets_member (C := fun i => S.circle i)
      (fun i => ((isCompact_sphere 0 1).image (S.param i).continuous).isClosed) S.disjoint
      (F.isClosed_rim_and_isPreconnected j).2 (fun q hq => S.iUnion_eq.ge
        (F.iUnion_rim.le (mem_iUnion.2 ⟨j, hq⟩))) ⟨a, ha, hk⟩ hb⟩
  · rintro ⟨k, ha, hb⟩
    have hsub : S.circle k ⊆ ⋃ j, F.rim j := fun q hq => by
      rw [F.iUnion_rim]; exact S.circle_subset k hq
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub ha)
    exact ⟨j, hj, subset_of_meets_member (fun i => (F.isClosed_rim_and_isPreconnected i).1)
      F.disjoint_rim ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).image _
        (S.param k).continuous.continuousOn) hsub ⟨a, ha, hj⟩ hb⟩

/-- The corner segment at a slot is on the rim at that end of its band. -/
theorem point_mem_rim {e : Fin (P.toLinkDiagram o).numCrossings → Bool → Fin F.drawing.numDiscs}
    (he : F.drawing.IsEndDisc e) {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) :
    F.point z (1, q) ∈ F.rim (e z.1 (Drawing.slotEndSide z.2)) := by
  set σ := Drawing.slotEndSide z.2 with hσ
  set u : ℝ := (1 - q) / 2 with hu
  have hmem := he z.1 σ u ⟨by linarith [hq.2], by linarith [hq.1]⟩
  rw [Drawing.bandPoint_end, F.box_eq_point, ← hσ] at hmem
  show planeHeightHomeomorph (coordPairL (F.point z (1, q)), (0 : ℝ)) ∈ range (F.drawing.disc _)
  convert hmem using 6 <;> cases σ <;>
    simp [sign, Drawing.endCoord, bandBase, hu] <;> ring

/-- **The circle of a slot** is that through the corner segment at the slot. -/
theorem circle_iff (hc : P.IsConnected) (y : Fin (P.toLinkDiagram o).numCrossings × Fin 4)
    {q q' : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) (hq' : q' ∈ Icc (-1 : ℝ) 1) :
    (∃ k, F.point z (1, q) ∈ S.circle k ∧ F.point y (1, q') ∈ S.circle k) ↔
      (P.toLinkDiagram o).circleAt z = (P.toLinkDiagram o).circleAt y := by
  have hn : P.numCrossings ≠ 0 := fun h0 => Fin.elim0 (h0 ▸ (show Fin P.numCrossings from z.1))
  obtain ⟨e, he⟩ := F.drawing.exists_isEndDisc
  have hcirc : ∀ w : Fin (P.toLinkDiagram o).numCrossings × Fin 4,
      (P.toLinkDiagram o).circleAt (w.1, if Drawing.slotEndSide w.2 then 1 else 3) =
        (P.toLinkDiagram o).circleAt w := by
    rintro ⟨c, s⟩
    have h1 := Canon.UnorientedDiagram.circleAt_arcPartner
      (D := (P.toLinkDiagram o).toUnorientedDiagram) (c, 0)
    have h3 := Canon.UnorientedDiagram.circleAt_arcPartner
      (D := (P.toLinkDiagram o).toUnorientedDiagram) (c, 2)
    rw [Canon.UnorientedDiagram.arcPartner_false_apply] at h1 h3
    fin_cases s <;> first | rfl | exact h1 | exact h3
  rw [← F.exists_rim_iff_exists_circle, ← hcirc z, ← hcirc y]
  constructor
  · rintro ⟨j, hz, hy⟩
    refine F.drawing.circleAt_eq_of_isEndDisc he
      (fun i => exists_comp_eq_of_isConnected hc hn F.visits i) ?_
    by_contra hne
    have hz' := F.point_mem_rim z he hq
    have hy' := F.point_mem_rim y he hq'
    refine hne ?_
    have h1 : j = e z.1 (Drawing.slotEndSide z.2) := by
      by_contra h; exact disjoint_left.1 (F.disjoint_rim h) hz hz'
    have h2 : j = e y.1 (Drawing.slotEndSide y.2) := by
      by_contra h; exact disjoint_left.1 (F.disjoint_rim h) hy hy'
    exact h1.symm.trans h2
  · intro h
    refine ⟨_, F.point_mem_rim z he hq, ?_⟩
    rw [F.drawing.endDisc_eq_of_circleAt_eq he h]
    exact F.point_mem_rim y he hq'

/-- Between the boxes the curve from a slot leads to the other end of its edge. -/
theorem exists_run : ∃ T, IsPreconnected T ∧ T ⊆ X.stateCurves ∧
    (∀ q ∈ T, ∀ x, q ∉ X.stripPlane x '' StripFigure.window) ∧
    F.axisEnd z ∈ T ∧ F.axisEnd ((P.toLinkDiagram o).edge z) ∈ T := by
  let C := P.toLinkDiagram o
  have haxis : ∀ c b, F.drawing.box c (Drawing.axisBase b (Drawing.forward C c b)) =
      coordPairL (F.axisEnd (c, C.outSlot c b)) ∧
      F.drawing.box c (Drawing.axisBase b (-Drawing.forward C c b)) =
        coordPairL (F.axisEnd (c, C.inSlot c b)) := fun c b => by
    constructor <;> refine Eq.trans (congrArg _ ?_) (F.box_axisEnd (c, _)) <;>
      cases b <;> cases hp : C.isPositive c <;>
      simp [Drawing.axisBase, Drawing.forward, Canon.LinkDiagram.realSign,
        Canon.LinkDiagram.outSlot, Canon.LinkDiagram.inSlot, hp]
  have key : ∀ w : Fin C.numCrossings × Bool, ∃ T, IsPreconnected T ∧ T ⊆ X.stateCurves ∧
      (∀ q ∈ T, ∀ x, q ∉ X.stripPlane x '' StripFigure.window) ∧
      F.axisEnd (w.1, C.outSlot w.1 w.2) ∈ T ∧
      F.axisEnd (C.edge (w.1, C.outSlot w.1 w.2)) ∈ T := by
    intro w
    obtain ⟨R, hR, hRrim, hRbox, h0, h1⟩ := F.drawing.exists_stretch w
    have hv : Continuous vertProj := continuous_fst.comp liftHomeo.symm.continuous
    have hproj : ∀ {q : EuclideanSpace ℝ (Fin 2)},
        vertProj (planeHeightHomeomorph (coordPairL q, (0 : ℝ))) = q := fun {q} => by
      rw [planeHeightHomeomorph_coordPairL, vertProj_lift]
    refine ⟨vertProj '' R, hR.image _ hv.continuousOn, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, hq, rfl⟩ := F.exists_stateCurves_of_mem_rims (hRrim hp)
      rwa [vertProj_lift]
    · rintro _ ⟨p, hp, rfl⟩ x ⟨⟨a, t⟩, ⟨ha, ht⟩, e⟩
      obtain ⟨q, hq, rfl⟩ := F.exists_stateCurves_of_mem_rims (hRrim hp)
      rw [vertProj_lift] at e
      obtain ⟨c, rfl⟩ := F.bijective.2 x
      have ha1 : |a| = 1 := (X.stripPlane_mem_stateCurves_iff_of_mem _ (abs_lt.2 ha).le
        (abs_lt.2 ht).le).1 (e.symm ▸ hq)
      obtain ⟨q1, q2⟩ := abs_lt.1 (abs_stripPos_lt_one isHeight_bandProfile
        (abs_le.1 ha1.le) (abs_lt.2 ht).le)
      obtain ⟨a1, a2⟩ := abs_le.1 ha1.le
      set b := stripPos bandProfile a t
      set s := sign (F.flip c)
      have hs : s = 1 ∨ s = -1 := by cases hfl : F.flip c <;> simp [s, sign, hfl]
      refine hRbox _ hp c ⟨(s * ((a + b) / 2), s * ((b - a) / 2)), ?_, ?_⟩
      · rcases hs with h | h <;> rw [h] <;>
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rw [F.box_eq, ← planeHeightHomeomorph_coordPairL, (groundPoint_planeHeightHomeomorph _).1,
          ← e]
        have hss : s * s = 1 := sign_mul_sign _
        simp only [stripPlane, boxPlane, show sign (F.flip c) = s from rfl, ← mul_assoc, hss,
          one_mul, b]
    · exact ⟨_, h0, by rw [(haxis _ _).1, hproj]⟩
    · refine ⟨_, h1, ?_⟩
      rw [(haxis _ _).2, hproj, F.visits.edge_outSlot]
  rcases Canon.LinkDiagram.exists_slot_eq z with ⟨b, hb⟩ | ⟨b, hb⟩
  · rw [hb]; exact key (z.1, b)
  · obtain ⟨w, hw⟩ :=
      F.visits.nextVisit_injective.surjective_of_finite (Equiv.refl _) (z.1, b)
    have hzw : C.edge (w.1, C.outSlot w.1 w.2) = z := by
      rw [F.visits.edge_outSlot, hw, hb]
    obtain ⟨T, hT, hTs, hTw, h0, h1⟩ := key w
    refine ⟨T, hT, hTs, hTw, hzw ▸ h1, ?_⟩
    rw [← hzw, C.edge_edge]
    exact h0

/-- A piece of the corner segments at a slot joins points of the frontier of its face. -/
theorem exists_segment {p a b : ℝ} (hp : |p| = 1) (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (h : if (P.toLinkDiagram o).FacesBand z then stripTop p ≤ a else p = 1) :
    ∃ T, IsPreconnected T ∧ T ⊆ frontier (F.face z) ∩ X.stateCurves ∧
      F.point z (p, a) ∈ T ∧ F.point z (p, b) ∈ T := by
  refine ⟨(fun q => F.point z (p, q)) '' Icc a b, isPreconnected_Icc.image _ ?_, ?_,
    mem_image_of_mem _ (left_mem_Icc.2 hab), mem_image_of_mem _ (right_mem_Icc.2 hab)⟩
  · unfold point
    exact ((X.continuous_boxPlane _).comp (by fun_prop)).continuousOn
  rintro _ ⟨q, hq, rfl⟩
  have hq1 : q ∈ Icc (-1 : ℝ) 1 := ⟨ha.trans hq.1, hq.2.trans hb⟩
  have hs : F.point z (p, q) ∈ X.stateCurves := X.boxPlane_mem_stateCurves _
    ((abs_sign_mul _ _).trans hp) ((abs_sign_mul _ _).trans_le (abs_le.2 hq1))
  refine ⟨(F.isFace_face z).mem_frontier_of_mem_closure hs (F.point_mem_closure_face z hq1 ?_), hs⟩
  split_ifs at h ⊢
  exacts [⟨hp, h.trans hq.1⟩, h]

/-- **The edge of a face** from the near end of the strip at a slot, backwards along the state
circle, to the far end at the next slot of the walk round the face. -/
theorem exists_edge (hc : P.IsConnected)
    (x : StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram) :
    ∃ T, IsPreconnected T ∧ T ⊆ frontier (F.face x.1) ∩ X.stateCurves ∧
      F.point (StateMap.faceWalk _ x).1 (1, stripTop 1) ∈ T ∧
      F.point x.1 (-1, stripTop (-1)) ∈ T := by
  let U := (P.toLinkDiagram o).toUnorientedDiagram
  obtain ⟨y, rfl⟩ := (StateMap.faceWalk U)⁻¹.surjective x
  rw [show StateMap.faceWalk (P.toLinkDiagram o).toUnorientedDiagram ((StateMap.faceWalk U)⁻¹ y) = y
    from Equiv.apply_symm_apply _ y]
  obtain ⟨k, hk, hk'⟩ := StateMap.faceWalk_inv_spec y
  -- the run from a slot of the face is on its frontier
  have hrun : ∀ z, F.face z = F.face y.1 → ∃ T, IsPreconnected T ∧
      T ⊆ frontier (F.face y.1) ∩ X.stateCurves ∧ F.axisEnd z ∈ T ∧
      F.axisEnd (U.edge z) ∈ T := by
    intro z hz
    obtain ⟨T, hT, hTs, hTw, h0, h1⟩ := F.exists_run z
    refine ⟨T, hT, subset_inter ((F.isFace_face y.1).subset_frontier S hT hTs hTw
      ⟨_, h0, (F.isFace_face y.1).mem_frontier_of_mem_closure (hTs h0) ?_⟩) hTs, h0, h1⟩
    rw [← hz, axisEnd]
    refine F.point_mem_closure_face z (by split_ifs <;> norm_num) ?_
    split_ifs
    exacts [⟨abs_one, (stripTop_mem 1).2.le⟩, rfl]
  have hface : ∀ m, F.face ((⇑(StateMap.facePerm U))^[m] y.1) = F.face y.1 := fun m => by
    refine face_eq_of_sameCycle hc (Equiv.Perm.SameCycle.symm ⟨m, ?_⟩)
    rw [zpow_natCast, Equiv.Perm.coe_pow]
  have hjoin : ∀ m ≤ k, ∃ T, IsPreconnected T ∧ T ⊆ frontier (F.face y.1) ∩ X.stateCurves ∧
      F.point y.1 (1, stripTop 1) ∈ T ∧
      F.axisEnd (U.turn ((⇑(StateMap.facePerm U))^[m + 1] y.1)) ∈ T := by
    intro m hm
    have hturn : ∀ i, U.turn ((⇑(StateMap.facePerm U))^[i + 1] y.1) =
        U.edge ((⇑(StateMap.facePerm U))^[i] y.1) := fun i => by
      rw [Function.iterate_succ_apply']
      exact turn_faceNext (D := U) _
    rw [hturn]
    induction m with
    | zero =>
      obtain ⟨T₁, hT₁, hs₁, ha, hb⟩ := F.exists_segment y.1 (p := 1) (a := stripTop 1) (b := 1)
        abs_one (stripTop_mem 1).1.le le_rfl (stripTop_mem 1).2.le (by rw [if_pos y.2])
      obtain ⟨T₂, hT₂, hs₂, hc', hd⟩ := hrun y.1 rfl
      refine ⟨T₁ ∪ T₂, hT₁.union (F.axisEnd y.1) ?_ hc' hT₂, union_subset hs₁ hs₂, Or.inl ha,
        Or.inr hd⟩
      rw [axisEnd, if_pos (show (P.toLinkDiagram o).FacesBand y.1 from y.2)]
      exact hb
    | succ m ih =>
      obtain ⟨T, hT, hs, ha, hb⟩ := ih (by omega)
      rw [← hturn] at hb
      set z := (⇑(StateMap.facePerm U))^[m + 1] y.1
      have hnb : ¬ (P.toLinkDiagram o).FacesBand z := hk' m (by omega)
      obtain ⟨T₁, hT₁, hs₁, hc', hd⟩ := F.exists_segment z (p := 1) (a := -1) (b := 1)
        abs_one le_rfl le_rfl (by norm_num) (by rw [if_neg hnb])
      rw [hface (m + 1)] at hs₁
      obtain ⟨T₂, hT₂, hs₂, he, hf⟩ := hrun z (hface (m + 1))
      have e1 : F.axisEnd (U.turn z) = F.point z (1, 1) := by
        show F.axisEnd ((P.toLinkDiagram o).turn z) = _
        rw [F.axisEnd_turn, if_neg hnb]
      have e2 : F.axisEnd z = F.point z (1, -1) := by rw [axisEnd, if_neg hnb]
      refine ⟨T ∪ (T₁ ∪ T₂), hT.union (F.point z (1, 1)) (e1 ▸ hb) (Or.inl hd)
        (hT₁.union (F.point z (1, -1)) hc' (e2 ▸ he) hT₂),
        union_subset hs (union_subset hs₁ hs₂), Or.inl ha, Or.inr (Or.inr hf)⟩
  obtain ⟨T, hT, hs, ha, hb⟩ := hjoin k le_rfl
  set z := (StateMap.faceWalk U)⁻¹ y
  rw [← hk, show F.axisEnd (U.turn z.1) = F.point z.1 (-1, 1) by
    show F.axisEnd ((P.toLinkDiagram o).turn z.1) = _
    rw [F.axisEnd_turn, if_pos z.2]] at hb
  obtain ⟨T₁, hT₁, hs₁, hc', hd⟩ := F.exists_segment z.1 (p := -1) (a := stripTop (-1)) (b := 1)
    (by norm_num) (stripTop_mem _).1.le le_rfl (stripTop_mem _).2.le (by rw [if_pos z.2])
  have hzy : F.face z.1 = F.face y.1 := hk ▸ hface (k + 1)
  rw [hzy] at hs₁ ⊢
  exact ⟨T ∪ T₁, hT.union _ hb hd hT₁, union_subset hs hs₁, Or.inl ha, Or.inr hc'⟩

end SlotFrame

end SkeinStructure.StateSurface.BoxSystem

end
