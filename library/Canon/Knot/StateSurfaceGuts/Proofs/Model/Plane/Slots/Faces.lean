/-
The faces of the plane at the slots of a code.
-/
import Canon.Knot.StateSurface.Proofs.FibreUnder
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Faces
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Slots.Frame
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.StateMap

/-!
# The faces at the slots

The face at the mark of a slot contains a piece of the plane that reaches the state curve beside
the slot, and for a slot that faces its band also the collar.  Two marks are in one face exactly
when their slots are in one cycle of the walk round the faces of the code: one direction is the
theorem on the faces off the surface of cans, the other the label of the faces of the shadow, both
carried over by the maps between middle graphs.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.SlotFrame.face_eq_iff`
* `SkeinStructure.StateSurface.BoxSystem.SlotFrame.collar_subset_face`
* `SkeinStructure.StateSurface.BoxSystem.SlotFrame.point_mem_closure_face`
-/

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)
open Canon.LinkDiagram.Visits (quarterSlot)

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf
  SkeinStructure.Guts.StripFigure

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {P : Diagram.PD} {o : P.Orientation}
  {S : X.StateDiscs}

namespace SlotFrame

variable (F : SlotFrame S o) (z : Fin (P.toLinkDiagram o).numCrossings × Fin 4)

/-- The face at the mark of a slot. -/
def face : Set (EuclideanSpace ℝ (Fin 2)) :=
  connectedComponentIn X.faceGraphᶜ (F.mark z)

/-- The mark is off the graph of the faces. -/
theorem mark_notMem_faceGraph : F.mark z ∉ X.faceGraph :=
  X.faceGraph_eq ▸ F.mark_notMem_middleGraph z stripTop

/-- The face of a slot is a face. -/
theorem isFace_face : X.IsFace (F.face z) := ⟨_, F.mark_notMem_faceGraph z, rfl⟩

/-- The coordinates that fill the piece of the plane at a slot. -/
def pieceCoord (R : ℝ × ℝ) : ℝ × ℝ :=
  if (P.toLinkDiagram o).FacesBand z then
    (R.1, stripTop R.1 + R.2 * (7 / 4 - stripTop R.1))
  else ((R.1 + 3) / 2, R.2 * ((1 - R.1) / 2))

/-- The coordinates are continuous. -/
theorem continuous_pieceCoord : Continuous (pieceCoord (o := o) z) := by
  have := isEndHeight_stripTop.continuous
  unfold pieceCoord
  by_cases h : (P.toLinkDiagram o).FacesBand z <;> simp only [h, if_true, if_false] <;> fun_prop

/-- A turned point outside the middle is off the graph of the faces. -/
theorem point_notMem_faceGraph {Q : ℝ × ℝ} (hQ : |Q.1| ≤ 2 ∧ |Q.2| ≤ 2)
    (hu : |Q.1| + |Q.2| < 4) (hp : |Q.1| ≠ 1) (h : |Q.1| ≤ 1 ∨ |Q.1| + |Q.2| ≤ 2)
    (hm : 1 < |Q.1| ∨ stripTop Q.1 < Q.2) : F.point z Q ∉ X.faceGraph := by
  rw [faceGraph_eq]
  refine X.boxPlane_notMem_middleGraph _ (F.abs_turned hQ) (fun hmem => ?_)
    (F.point_notMem_stateCurves hu hp h)
  obtain ⟨⟨h1, -⟩, h2, h3⟩ := hmem
  rcases hm with hm | hm
  · exact hm.not_ge (by simpa only [abs_sign_mul] using abs_le.2 h1)
  · rcases Bool.eq_false_or_eq_true (F.onTop z) with e | e <;>
      simp only [sign, e, if_true, if_false, Bool.false_eq_true, neg_one_mul, one_mul, neg_neg]
        at h2 h3
    · linarith
    · linarith

/-- The piece at a slot lies in its face. -/
theorem piece_subset_face :
    (fun R => F.point z (pieceCoord (o := o) z R)) '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1 ∩
      {R | (P.toLinkDiagram o).FacesBand z → 0 < R.2}) ⊆ F.face z := by
  have hcont : Continuous fun R => F.point z (pieceCoord (o := o) z R) := by
    have := continuous_pieceCoord (o := o) z
    unfold point
    exact (X.continuous_boxPlane _).comp (by fun_prop)
  have hconv : IsPreconnected (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∩
      {R : ℝ × ℝ | (P.toLinkDiagram o).FacesBand z → 0 < R.2}) := by
    refine Convex.isPreconnected (((convex_Ioo _ _).prod (convex_Ioo _ _)).inter ?_)
    by_cases h : (P.toLinkDiagram o).FacesBand z <;>
      simp only [h, false_imp_iff, true_imp_iff, Set.ofPred_true]
    · exact convex_halfSpace_gt (f := fun R : ℝ × ℝ => R.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    · exact convex_univ
  refine (F.isFace_face z).subset_of_meets (hconv.image _ hcont.continuousOn) ?_
    ⟨F.mark z, ?_, mem_connectedComponentIn (F.mark_notMem_faceGraph z)⟩
  · rintro _ ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hpos⟩, rfl⟩
    obtain ⟨ha1, ha2⟩ := id ha
    obtain ⟨hb1, hb2⟩ := id hb
    have hA : |a| < 1 := abs_lt.2 ha
    by_cases h : (P.toLinkDiagram o).FacesBand z
    · obtain ⟨t1, t2⟩ := stripTop_mem a
      have hb0 : 0 < b := hpos h
      have hq : |stripTop a + b * (7 / 4 - stripTop a)| < 7 / 4 := by
        rw [abs_lt]
        constructor <;> nlinarith
      simp only [pieceCoord, h, if_true]
      exact F.point_notMem_faceGraph z ⟨by linarith, by linarith⟩ (by linarith) hA.ne
        (Or.inl hA.le) (Or.inr (lt_add_of_pos_right _ (mul_pos hb0 (by linarith))))
    · have hp : |(a + 3) / 2| = (a + 3) / 2 := abs_of_pos (by linarith)
      have hq : |b * ((1 - a) / 2)| ≤ (1 - a) / 2 := by
        rw [abs_mul, abs_of_pos (show 0 < (1 - a) / 2 by linarith)]
        exact mul_le_of_le_one_left (by linarith) (abs_lt.2 hb).le
      simp only [pieceCoord, h, if_false]
      exact F.point_notMem_faceGraph z (by constructor <;> simp only [hp] <;> linarith)
        (by simp only [hp]; linarith) (by simp only [hp]; linarith)
        (Or.inr (by simp only [hp]; linarith)) (Or.inl (by simp only [hp]; linarith))
  · by_cases h : (P.toLinkDiagram o).FacesBand z
    · obtain ⟨t1, t2⟩ := stripTop_mem 0
      refine ⟨(0, (3 / 2 - stripTop 0) / (7 / 4 - stripTop 0)),
        ⟨⟨by norm_num, ?_, ?_⟩, fun _ => ?_⟩, ?_⟩
      · exact neg_one_lt_zero.trans (div_pos (by linarith) (by linarith))
      · show _ / _ < (1 : ℝ)
        rw [div_lt_one (by linarith)]
        linarith
      · exact div_pos (by linarith) (by linarith)
      · simp only [mark, pieceCoord, h, if_true]
        rw [div_mul_cancel₀ _ (by linarith : (7 / 4 : ℝ) - stripTop 0 ≠ 0), add_sub_cancel]
    · refine ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, fun h' => absurd h' h⟩, ?_⟩
      simp only [mark, pieceCoord, h, if_false]
      norm_num

/-- The rim of the piece at a slot lies in the closure of its face. -/
theorem pieceCoord_mem_closure {R : ℝ × ℝ} (hR : R ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hpos : (P.toLinkDiagram o).FacesBand z → 0 ≤ R.2) :
    F.point z (pieceCoord (o := o) z R) ∈ closure (F.face z) := by
  have hcont : Continuous fun R => F.point z (pieceCoord (o := o) z R) := by
    have := continuous_pieceCoord (o := o) z
    unfold point
    exact (X.continuous_boxPlane _).comp (by fun_prop)
  refine closure_mono (F.piece_subset_face z)
    (image_closure_subset_closure_image hcont ⟨R, ?_, rfl⟩)
  by_cases h : (P.toLinkDiagram o).FacesBand z <;>
    simp only [h, false_imp_iff, true_imp_iff, Set.ofPred_true, inter_univ]
  · rw [show Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∩ {R : ℝ × ℝ | 0 < R.2} = Ioo (-1) 1 ×ˢ Ioo 0 1 by
      ext Q
      simp only [mem_inter_iff, mem_prod, mem_Ioo, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h1, -, h2⟩, h3⟩
        exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, by linarith, h3⟩, h2⟩,
      closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1),
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨hR.1, hpos h, hR.2.2⟩
  · rw [closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact hR

/-- **The state curve beside a slot** on its side is in the closure of the face: beside a band from
the end of the strip to the end of the axis, else the whole corner segment. -/
theorem point_mem_closure_face {Q : ℝ × ℝ} (hq : Q.2 ∈ Icc (-1 : ℝ) 1)
    (h : if (P.toLinkDiagram o).FacesBand z then |Q.1| = 1 ∧ stripTop Q.1 ≤ Q.2 else Q.1 = 1) :
    F.point z Q ∈ closure (F.face z) := by
  obtain ⟨p, q⟩ := Q
  by_cases hz : (P.toLinkDiagram o).FacesBand z <;> simp only [hz, if_true, if_false] at h
  · obtain ⟨t1, t2⟩ := stripTop_mem p
    convert F.pieceCoord_mem_closure z (R := (p, (q - stripTop p) / (7 / 4 - stripTop p)))
      ⟨abs_le.1 h.1.le, ?_, ?_⟩ (fun _ => ?_) using 2
    · simp only [pieceCoord, hz, if_true]
      rw [div_mul_cancel₀ _ (by linarith : (7 / 4 : ℝ) - stripTop p ≠ 0), add_sub_cancel]
    · exact neg_one_lt_zero.le.trans (div_nonneg (by linarith [h.2]) (by linarith))
    · show _ / _ ≤ (1 : ℝ)
      rw [div_le_one (by linarith)]
      linarith [hq.2]
    · exact div_nonneg (by linarith [h.2]) (by linarith)
  · subst h
    convert F.pieceCoord_mem_closure z (R := (-1, q))
      ⟨by norm_num, hq⟩ (fun h' => absurd h' hz) using 2
    simp only [pieceCoord, hz, if_false]
    norm_num

/-- **The collar on the side of a slot that faces its band** lies in the face of the slot. -/
theorem collar_subset_face (hz : (P.toLinkDiagram o).FacesBand z) :
    X.stripPlane (F.crossing z.1) '' StripFigure.region (true, F.onTop z) ⊆ F.face z := by
  rintro _ ⟨⟨p, t⟩, hPt, rfl⟩
  simp only [StripFigure.region, if_true, window, mem_inter_iff, mem_prod, mem_Ioo,
    mem_ofPred_eq] at hPt
  obtain ⟨⟨-, ht⟩, hp, hside⟩ := hPt
  set τ := sign (F.onTop z) with hτ
  have hττ : τ * τ = 1 := sign_mul_sign _
  have hp' : τ * p ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (by rw [hτ, abs_sign_mul]; exact hp)
  have ht' : |t| < 7 / 2 := abs_lt.2 ht
  have hq : τ * stripPos bandProfile p t = stripPos bandProfile (τ * p) (τ * t) := by
    rw [hτ]
    cases F.onTop z <;> simp [sign, stripPos_neg]
  have hlo : stripTop (τ * p) < τ * stripPos bandProfile p t := by
    rw [hq, stripTop_of_mem (Ioo_subset_Icc_self hp')]
    exact stripPos_lt isHeight_bandProfile
      ((abs_le.2 (Ioo_subset_Icc_self hp')).trans (by norm_num))
      (by norm_num) (by rw [hτ, abs_sign_mul]; exact ht'.le) hside
  have hhi : τ * stripPos bandProfile p t < 1 := by
    rw [hq]
    exact (abs_lt.1 (abs_stripPos_lt_one isHeight_bandProfile (Ioo_subset_Icc_self hp')
      (by rw [hτ, abs_sign_mul]; exact ht'.le))).2
  obtain ⟨t1, t2⟩ := stripTop_mem (τ * p)
  refine F.piece_subset_face z ⟨(τ * p, (τ * stripPos bandProfile p t - stripTop (τ * p)) /
    (7 / 4 - stripTop (τ * p))), ⟨⟨hp', ?_, ?_⟩, fun _ => ?_⟩, ?_⟩
  · exact neg_one_lt_zero.trans (div_pos (by linarith) (by linarith))
  · show _ / _ < (1 : ℝ)
    rw [div_lt_one (by linarith)]
    linarith
  · exact div_pos (by linarith) (by linarith)
  · simp only [point, pieceCoord, hz, if_true, stripPlane, ← hτ]
    rw [div_mul_cancel₀ _ (by linarith : (7 / 4 : ℝ) - stripTop (τ * p) ≠ 0), add_sub_cancel,
      ← mul_assoc, ← mul_assoc, hττ, one_mul, one_mul]

variable {F z} {y : Fin (P.toLinkDiagram o).numCrossings × Fin 4}

/-- Slots in one cycle of the code have one face. -/
theorem face_eq_of_sameCycle (hc : P.IsConnected)
    (h : (StateMap.facePerm (P.toLinkDiagram o).toUnorientedDiagram).SameCycle z y) :
    F.face z = F.face y := by
  let U := (P.toLinkDiagram o).toUnorientedDiagram
  have hleft : U.leftFace Finset.univ z = U.leftFace Finset.univ y := by
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (leftFace_faceNext (D := U) Finset.univ _).symm
  have hwhite : F.drawing.whiteFace z = F.drawing.whiteFace y :=
    Drawing.whiteFace_eq_of_leftFace_eq hc F.drawing hleft
  set W : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 2 = 0} \ S.canSurface (1 / 4) one_pos
  have hcorner : ∀ w, F.drawing.cornerPoint w = PlaneDiagram.lift (F.mark w) 0 := fun w => by
    rw [Drawing.cornerPoint, F.box_cornerCoord]
    exact planeHeightHomeomorph_coordPairL _ _
  have hsub : MapsTo vertProj W (X.middleGraph fun _ => (0 : ℝ))ᶜ := by
    rintro p ⟨hp0, hpF⟩ hG
    have hp : p = PlaneDiagram.lift (vertProj p) 0 := by
      rw [← show p 2 = 0 from hp0]
      exact (liftHomeo.right_inv p).symm
    refine hpF (hp ▸ (S.mem_canSurface_iff one_pos).2 ?_)
    rcases hG with hG | hG
    · exact Or.inl ⟨hG, by norm_num⟩
    · obtain ⟨x, ⟨a, b⟩, ⟨⟨ha, -⟩, hb1, hb2⟩, e⟩ := mem_iUnion.1 hG
      simp only at ha hb1 hb2
      obtain rfl : b = 0 := le_antisymm hb1 (by linarith)
      refine Or.inr (Or.inr ⟨x, ?_⟩)
      rw [← e]
      simpa [boxSpace] using
        X.boxSpace_mem_band x ha (u := 0) ⟨by norm_num, by norm_num⟩
  have hmem : ∀ w, F.drawing.cornerPoint w ∈ W := fun w =>
    ⟨(groundPoint_planeHeightHomeomorph _).2, Drawing.cornerPoint_notMem w⟩
  have hy : F.drawing.cornerPoint y ∈ F.drawing.whiteFace z :=
    hwhite ▸ mem_connectedComponentIn (hmem y)
  have hcz : Continuous vertProj := continuous_fst.comp liftHomeo.symm.continuous
  have hjoin : F.mark y ∈ connectedComponentIn (X.middleGraph fun _ => (0 : ℝ))ᶜ (F.mark z) := by
    refine (isPreconnected_connectedComponentIn.image vertProj
      hcz.continuousOn).subset_connectedComponentIn
      ⟨F.drawing.cornerPoint z, mem_connectedComponentIn (hmem z), ?_⟩ ?_
      ⟨F.drawing.cornerPoint y, hy, ?_⟩
    · rw [hcorner, vertProj_lift]
    · exact image_subset_iff.2 fun p hp => hsub (connectedComponentIn_subset _ _ hp)
    · rw [hcorner, vertProj_lift]
  have hstrip := X.mem_connectedComponentIn_middleGraph isEndHeight_zero isEndHeight_stripTop
    (F.mark_notMem_diamond z) (F.mark_notMem_diamond y) hjoin
  rw [← faceGraph_eq] at hstrip
  exact connectedComponentIn_eq hstrip

/-- **Marks in one face have slots in one cycle.** -/
theorem sameCycle_of_face_eq (hc : P.IsConnected) (h : F.face z = F.face y) :
    (StateMap.facePerm (P.toLinkDiagram o).toUnorientedDiagram).SameCycle z y := by
  let U := (P.toLinkDiagram o).toUnorientedDiagram
  set G := Quotient (Equiv.Perm.SameCycle.setoid (StateMap.facePerm U))
  let R : Fin (P.toLinkDiagram o).numCrossings × Fin 4 → G :=
    fun w => Quotient.mk _ (w.1, w.2 - 1)
  have hface : ∀ w, R ((P.toLinkDiagram o).turn ((P.toLinkDiagram o).edge w)) = R w := fun w => by
    refine Quotient.sound ?_
    show (StateMap.facePerm U).SameCycle _ (w.1, w.2 - 1)
    rw [show (((P.toLinkDiagram o).turn ((P.toLinkDiagram o).edge w)).1,
      ((P.toLinkDiagram o).turn ((P.toLinkDiagram o).edge w)).2 - 1) =
      (P.toLinkDiagram o).edge w by simp [Canon.UnorientedDiagram.turn],
      show (w.1, w.2 - 1) = StateMap.facePerm U ((P.toLinkDiagram o).edge w) by
        show _ = ((U.edge (U.edge w)).1, (U.edge (U.edge w)).2 - 1)
        rw [U.edge_edge]]
    exact Equiv.Perm.sameCycle_apply_right.2 Equiv.Perm.SameCycle.rfl
  have : Nonempty G := ⟨R z⟩
  obtain ⟨φ, hφ⟩ := F.visits.exists_isFaceLabel (hc.toLinkDiagram o) R hface
  let ψ : EuclideanSpace ℝ (Fin 2) → G :=
    fun q => φ (coordPairL (X.remap stripTop (fun p => |p|) q))
  have hval : ∀ w, ψ (F.mark w) = Quotient.mk _ w := fun w => by
    simp only [ψ]
    rw [X.remap_of_notMem (F.mark_notMem_diamond w), ← F.box_cornerCoord]
    obtain ⟨c, s⟩ := w
    obtain ⟨hs, hs1, hs2, -⟩ := Drawing.cornerCoord_mem s
    rw [F.drawing.quarter R φ hφ c _ hs hs1 hs2]
    fin_cases s <;> norm_num [R, Drawing.cornerCoord, quarterSlot] <;> rfl
  have hloc : ∀ q ∈ X.faceGraphᶜ, ∀ᶠ q' in 𝓝[X.faceGraphᶜ] q, ψ q' = ψ q := by
    intro q hq
    rw [faceGraph_eq] at hq ⊢
    have hoff := X.mapsTo_remap isEndHeight_stripTop isEndHeight_abs hq
    refine ((coordPairL.continuous.continuousAt.comp_continuousWithinAt
      (X.continuousOn_remap isEndHeight_stripTop isEndHeight_abs q hq)).tendsto).eventually
      (hφ.eventually_eq _ fun i t e => hoff ?_)
    have hmem : coordPairL (X.remap stripTop (fun p => |p|) q) ∈ groundPoint '' F.link.carrier := by
      refine ⟨F.link.toPeriodOne.curve i t, ?_, e⟩
      rw [← Knot.Link.image_toPeriodOne]
      exact mem_iUnion.2 ⟨i, t, rfl⟩
    rw [← image_coordPairL_range F.isProjectionOf] at hmem
    obtain ⟨a, ha, e'⟩ := hmem
    obtain ⟨j, hj⟩ := mem_iUnion.1 ha
    exact coordPairL_injective e' ▸ X.range_subset_middleGraph j hj
  have hconst : ψ (F.mark y) = ψ (F.mark z) := by
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    have hy : F.mark y ∈ F.face z := h ▸ mem_connectedComponentIn (F.mark_notMem_faceGraph y)
    refine isPreconnected_connectedComponentIn.constant (fun q hq => ?_) hy
      (mem_connectedComponentIn (F.mark_notMem_faceGraph z))
    exact (continuousWithinAt_const.congr_of_eventuallyEq
      (hloc q (connectedComponentIn_subset _ _ hq)) rfl).mono (connectedComponentIn_subset _ _)
  rw [hval, hval] at hconst
  exact (Quotient.exact hconst).symm

/-- **The faces at the slots are the faces of the code.** -/
theorem face_eq_iff (hc : P.IsConnected) : F.face z = F.face y ↔
    (StateMap.facePerm (P.toLinkDiagram o).toUnorientedDiagram).SameCycle z y :=
  ⟨sameCycle_of_face_eq hc, face_eq_of_sameCycle hc⟩

end SlotFrame

end SkeinStructure.StateSurface.BoxSystem

end
