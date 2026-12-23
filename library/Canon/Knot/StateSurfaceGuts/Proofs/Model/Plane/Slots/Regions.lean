/-
The regions of the state circles at the slots of a code.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Slots.Faces

/-!
# The regions of the state circles at the slots

Two slots facing bands are in one piece of the face walk with the gaps exactly when their regions
of the all-`A` state agree.  In the plane these are the regions off the state curves: a face lies
in one of them, the diamond of a box joins the two marks over the ends of its strip, and a label
that is constant on each diamond and that of the faces of the shadow elsewhere tells them apart.

## Main results

* `SkeinStructure.Guts.StateMap.leftFace_empty_eq_iff`
* `SkeinStructure.StateSurface.BoxSystem.SlotFrame.region_eq_iff`
-/

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint)
open Canon.LinkDiagram.Visits (quarterSlot)

noncomputable section

namespace SkeinStructure.Guts.StateMap

open Equiv Equiv.Perm Canon Canon.UnorientedDiagram
open SkeinStructure.StateSurface (leftFace_faceNext leftFace_empty_eq_of_side_eq)

variable {D : Canon.UnorientedDiagram}

/-- The step round a face is a turn back after an edge. -/
theorem facePerm_edge (w : Fin D.numCrossings × Fin 4) :
    facePerm D (D.edge w) = (w.1, w.2 - 1) := by
  show ((D.edge (D.edge w)).1, (D.edge (D.edge w)).2 - 1) = _
  rw [D.edge_edge]

/-- **The pieces below the plane are the regions of the state circles.** -/
theorem leftFace_empty_eq_iff (x y : Slot D) :
    D.leftFace ∅ x.1 = D.leftFace ∅ y.1 ↔ pieces (faceWalk D) (across D) x y := by
  classical
  have hwalk : ∀ z : Slot D, D.leftFace ∅ (faceWalk D z).1 = D.leftFace ∅ z.1 := fun z => by
    obtain ⟨k, hk, -⟩ := faceWalk_inv_spec (faceWalk D z)
    rw [show (faceWalk D)⁻¹ (faceWalk D z) = z from Equiv.symm_apply_apply _ _] at hk
    rw [hk]
    induction k + 1 with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (leftFace_faceNext (D := D) ∅ _).symm
  constructor
  · intro h
    let f : Fin D.numCrossings × Fin 4 → Option (Quotient (pieces (faceWalk D) (across D))) :=
      fun w => if h : ∃ s : Slot D, (facePerm D).SameCycle w s.1 then some (Quotient.mk _ h.choose)
        else none
    have hf : ∀ w (s : Slot D), (facePerm D).SameCycle w s.1 → f w = some (Quotient.mk _ s) :=
      fun w s hs => by
        have hex : ∃ s : Slot D, (facePerm D).SameCycle w s.1 := ⟨s, hs⟩
        simp only [f, dif_pos hex]
        exact congrArg some (Quotient.sound ((le_sup_left : _ ≤ pieces _ _)
          ((sameCycle_faceWalk_iff _ _).2 (hex.choose_spec.symm.trans hs))))
    have hcyc : ∀ v w, (facePerm D).SameCycle v w → f v = f w := fun v w hvw => by
      by_cases hex : ∃ s : Slot D, (facePerm D).SameCycle w s.1
      · obtain ⟨s, hs⟩ := hex
        rw [hf v s (hvw.trans hs), hf w s hs]
      · simp only [f]
        rw [dif_neg hex, dif_neg fun ⟨s, hs⟩ => hex ⟨s, hvw.symm.trans hs⟩]
    have key : D.faceGlueSetoid ∅ ≤ Setoid.ker fun w => f (w.1, w.2 - 1) := by
      refine Setoid.eqvGen_le ?_
      rintro u v (rfl | ⟨c, -, rfl, rfl⟩)
      · show f (u.1, u.2 - 1) = f ((D.turn (D.edge u)).1, (D.turn (D.edge u)).2 - 1)
        rw [show ((D.turn (D.edge u)).1, (D.turn (D.edge u)).2 - 1) = D.edge u by
          simp [Canon.UnorientedDiagram.turn], ← facePerm_edge]
        exact hcyc _ _ (sameCycle_apply_left.2 SameCycle.rfl)
      · show f (c, 0 - 1) = f (c, 2 - 1)
        rw [hf (c, 0 - 1) ⟨(c, 3), Or.inr rfl⟩ SameCycle.rfl,
          hf (c, 2 - 1) ⟨(c, 1), Or.inl rfl⟩ SameCycle.rfl]
        refine congrArg some (Quotient.sound ?_)
        have h : pieces (faceWalk D) (across D) ⟨(c, 3), Or.inr rfl⟩
            (overBand D ⟨(c, 3), Or.inr rfl⟩) :=
          (le_sup_right : SameCycle.setoid (across D) ≤ pieces (faceWalk D) (across D))
            (sameCycle_apply_right.2 SameCycle.rfl)
        rwa [show overBand D ⟨(c, 3), Or.inr rfl⟩ = ⟨(c, 1), Or.inl rfl⟩ by
          simp [overBand, StateSurface.acrossBand, arcPartner_false_apply,
            arcPartner_true_apply]] at h
    have h' := key (Quotient.exact h)
    simp only [Setoid.ker_def, Canon.UnorientedDiagram.turn, add_sub_cancel_right,
      Prod.mk.eta] at h'
    rw [hf x.1 x SameCycle.rfl, hf y.1 y SameCycle.rfl] at h'
    exact Quotient.exact (Option.some.inj h')
  · intro h
    refine (sup_le ?_ ?_ : pieces (faceWalk D) (across D) ≤
      Setoid.ker fun z : Slot D => D.leftFace ∅ z.1) h
    · exact sameCycle_setoid_le_of_step _ _ fun z => (hwalk z).symm
    · refine sameCycle_setoid_le_of_step _ _ fun z => ?_
      show D.leftFace ∅ z.1 = D.leftFace ∅ (across D z).1
      rw [← hwalk (across D z), show faceWalk D (across D z) = (nextOnSide D)⁻¹ z by
        rw [← mul_apply, faceWalk_mul_across]]
      refine leftFace_empty_eq_of_side_eq ?_
      have h := side_nextOnSide ((nextOnSide D)⁻¹ z)
      rwa [show nextOnSide D ((nextOnSide D)⁻¹ z) = z from Equiv.apply_symm_apply _ _] at h

end SkeinStructure.Guts.StateMap

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.StripFigure

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {P : Diagram.PD} {o : P.Orientation}
  {S : X.StateDiscs}

namespace SlotFrame

variable (F : SlotFrame S o) (z : Fin (P.toLinkDiagram o).numCrossings × Fin 4)

/-- The region off the state curves at the mark of a slot. -/
def region : Set (EuclideanSpace ℝ (Fin 2)) :=
  connectedComponentIn X.stateCurvesᶜ (F.mark z)

/-- A face lies in the region of its slot. -/
theorem face_subset_region : F.face z ⊆ F.region z :=
  connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_left)

variable {F z} {y : Fin (P.toLinkDiagram o).numCrossings × Fin 4}

/-- Slots of one region of the code have one region of the plane. -/
theorem region_eq_of_leftFace_eq (hc : P.IsConnected)
    (h : (P.toLinkDiagram o).leftFace ∅ z = (P.toLinkDiagram o).leftFace ∅ y) :
    F.region z = F.region y := by
  let U := (P.toLinkDiagram o).toUnorientedDiagram
  have key : U.faceGlueSetoid ∅ ≤ Setoid.ker fun w => F.region (w.1, w.2 - 1) := by
    refine Setoid.eqvGen_le ?_
    rintro u v (rfl | ⟨c, -, rfl, rfl⟩)
    · show F.region (u.1, u.2 - 1) =
        F.region ((U.turn (U.edge u)).1, (U.turn (U.edge u)).2 - 1)
      rw [show ((U.turn (U.edge u)).1, (U.turn (U.edge u)).2 - 1) = U.edge u by
        simp [Canon.UnorientedDiagram.turn]]
      have hf : F.face (U.edge u) = F.face (u.1, u.2 - 1) := by
        refine face_eq_of_sameCycle hc ?_
        rw [← StateMap.facePerm_edge (D := U) u]
        exact Equiv.Perm.sameCycle_apply_right.2 Equiv.Perm.SameCycle.rfl
      exact connectedComponentIn_eq (F.face_subset_region _ (hf ▸
        mem_connectedComponentIn (F.mark_notMem_faceGraph (U.edge u))))
    · show F.region (c, 0 - 1) = F.region (c, 2 - 1)
      -- the diagonal of the box joins the two marks
      have hT : IsPreconnected
          ((fun q => F.point (c, 1) (0, q)) '' Icc (-(3 / 2) : ℝ) (3 / 2)) := by
        unfold point
        exact isPreconnected_Icc.image _ ((X.continuous_boxPlane _).comp (by fun_prop)).continuousOn
      refine connectedComponentIn_eq (hT.subset_connectedComponentIn
        ⟨-(3 / 2), left_mem_Icc.2 (by norm_num), ?_⟩ ?_
        ⟨3 / 2, right_mem_Icc.2 (by norm_num), ?_⟩)
      · show F.point (c, 1) (0, -(3 / 2)) = F.mark (c, 0 - 1)
        rw [show ((0 : Fin 4) - 1) = 3 from rfl, mark,
          if_pos (show (P.toLinkDiagram o).FacesBand (c, 3) from Or.inr rfl)]
        simp only [point, onTop]
        congr 1
        cases F.flip c <;> simp [Drawing.slotEndSide, sign]
      · rintro _ ⟨q, hq, rfl⟩
        exact F.point_notMem_stateCurves (by simp only [abs_zero]; linarith [abs_le.2 hq])
          (by norm_num) (Or.inl (by norm_num))
      · rw [show ((2 : Fin 4) - 1) = 1 from rfl, mark,
          if_pos (show (P.toLinkDiagram o).FacesBand (c, 1) from Or.inl rfl)]
  have h' := key (Quotient.exact h)
  simpa only [Setoid.ker_def, Canon.UnorientedDiagram.turn, add_sub_cancel_right, Prod.mk.eta]
    using h'

/-- Marks in one region have slots of one region of the code. -/
theorem leftFace_eq_of_region_eq (hc : P.IsConnected) (h : F.region z = F.region y) :
    (P.toLinkDiagram o).leftFace ∅ z = (P.toLinkDiagram o).leftFace ∅ y := by
  classical
  let U := (P.toLinkDiagram o).toUnorientedDiagram
  let R : Fin (P.toLinkDiagram o).numCrossings × Fin 4 → U.GluedFace ∅ := fun w => Quotient.mk _ w
  have : Nonempty (U.GluedFace ∅) := ⟨R z⟩
  obtain ⟨φ, hφ⟩ := F.visits.exists_isFaceLabel (hc.toLinkDiagram o) R
    fun w => Canon.UnorientedDiagram.mk_turn_edge (D := U) (S := ∅) w
  have hglue : ∀ c, R (c, 2) = R (c, 0) := fun c =>
    (Quotient.sound (Relation.EqvGen.rel (c, 0) (c, 2)
      (Or.inr ⟨c, Finset.notMem_empty c, rfl, rfl⟩) :
        (U.faceGlueSetoid ∅) (c, 0) (c, 2))).symm
  let M : Fin (P.toLinkDiagram o).numCrossings → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun c => X.boxPlane (F.crossing c) '' (Ioo (-1) 1 ×ˢ Icc (-1) 1)
  let ψ : EuclideanSpace ℝ (Fin 2) → U.GluedFace ∅ := fun q =>
    if h : ∃ c, q ∈ M c then R (h.choose, 0) else φ (coordPairL q)
  have hM : ∀ {c : Fin (P.toLinkDiagram o).numCrossings} {P' : ℝ × ℝ},
      P' ∈ Ioo (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → P' ∈ diamond :=
    fun hP' => ⟨Ioo_subset_Icc_self hP'.1, hP'.2⟩
  have hin : ∀ {c q}, q ∈ M c → ψ q = R (c, 0) := fun {c q} hq => by
    have hex : ∃ c, q ∈ M c := ⟨c, hq⟩
    simp only [ψ, dif_pos hex]
    obtain ⟨P₁, h1, e1⟩ := hq
    obtain ⟨P₂, h2, e2⟩ := hex.choose_spec
    rw [F.bijective.1 (X.eq_of_boxPlane_eq (abs_le_two_of_mem_diamond (hM (c := c) h2))
      (abs_le_two_of_mem_diamond (hM (c := c) h1)) (e2.trans e1.symm)).1]
  have hoff : ∀ q, q ∉ X.stateCurves → (∀ x, q ∉ X.boxPlane x '' middle fun p => |p|) →
      ∀ᶠ q' in 𝓝 q, φ (coordPairL q') = φ (coordPairL q) := by
    intro q hq hq'
    refine coordPairL.continuous.continuousAt.eventually (hφ.eventually_eq _ fun i t e => ?_)
    have hmem : coordPairL q ∈ groundPoint '' F.link.carrier := by
      refine ⟨F.link.toPeriodOne.curve i t, ?_, e⟩
      rw [← Knot.Link.image_toPeriodOne]
      exact mem_iUnion.2 ⟨i, t, rfl⟩
    rw [← image_coordPairL_range F.isProjectionOf] at hmem
    obtain ⟨a, ha, e'⟩ := hmem
    obtain ⟨j, hj⟩ := mem_iUnion.1 ha
    rcases coordPairL_injective e' ▸ X.range_subset_middleGraph j hj with h | h
    · exact hq h
    · obtain ⟨x, hx⟩ := mem_iUnion.1 h
      exact hq' x hx
  have hcl : ∀ c, IsClosed (X.boxPlane (F.crossing c) '' diamond) := fun c =>
    ((isCompact_Icc.prod isCompact_Icc).image (X.continuous_boxPlane _)).isClosed
  have hloc : ∀ q ∉ X.stateCurves, ∀ᶠ q' in 𝓝 q, ψ q' = ψ q := by
    intro q hq
    by_cases hex : ∃ c, q ∈ M c
    · obtain ⟨c, ⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hex
      have hab : |(a, b).1| ≤ 2 ∧ |(a, b).2| ≤ 2 :=
        abs_le_two_of_mem_diamond (hM (c := c) ⟨ha, hb⟩)
      by_cases hb1 : |b| < 1
      · have ho : IsOpen (X.boxPlane (F.crossing c) '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1)) :=
          isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two (by simp) (by simp)
            (isOpen_Ioo.prod isOpen_Ioo) (X.continuous_boxPlane _).continuousOn
            ((X.injOn_boxPlane _).mono fun P' hP' => abs_le_two_of_mem_diamond
              (hM (c := c) ⟨hP'.1, Ioo_subset_Icc_self hP'.2⟩))
        filter_upwards [ho.mem_nhds ⟨(a, b), ⟨ha, abs_lt.1 hb1⟩, rfl⟩] with q' hq'
        rw [hin (c := c) ⟨_, ⟨ha, hb⟩, rfl⟩,
          hin (c := c) (image_mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self) hq')]
      · have hb' : |b| = 1 := le_antisymm (abs_le.2 hb) (not_lt.1 hb1)
        have hφq := hoff _ hq fun x hx => by
          obtain ⟨Q, ⟨hQ, h1, h2⟩, e⟩ := hx
          obtain ⟨-, rfl⟩ := X.eq_of_boxPlane_eq (abs_le_two_of_mem_diamond hQ) hab e
          simp only [abs_neg] at h1 h2
          have := abs_le.2 (show b ∈ Icc (-|a|) |a| from ⟨h2, h1⟩)
          rw [hb'] at this
          exact this.not_gt (abs_lt.2 ha)
        -- the value of the label beside the diamond
        have hval : φ (coordPairL (X.boxPlane (F.crossing c) (a, b))) = R (c, 0) := by
          set s := sign (F.flip c) with hs
          have hss : s * s = 1 := sign_mul_sign _
          have hbox : coordPairL (X.boxPlane (F.crossing c) (a, b)) =
              F.drawing.box c (s * ((a + b) / 2), s * ((b - a) / 2)) := by
            rw [F.box_eq, boxPlane, ← hs]
            simp only [← mul_assoc, hss, one_mul]
          obtain ⟨a1, a2⟩ := id ha
          have hsb : s * b = 1 ∨ s * b = -1 :=
            (abs_eq zero_le_one).1 (by rw [hs, abs_sign_mul]; exact hb')
          have hsign : (0 < s * ((a + b) / 2) ∧ 0 < s * ((b - a) / 2) ∧ s * ((a + b) / 2) < 1 ∧
              s * ((b - a) / 2) < 1) ∨ (s * ((a + b) / 2) < 0 ∧ s * ((b - a) / 2) < 0 ∧
              -1 < s * ((a + b) / 2) ∧ -1 < s * ((b - a) / 2)) := by
            obtain ⟨c1, c2⟩ := abs_lt.1
              (show |s * a| < 1 by rw [hs, abs_sign_mul]; exact abs_lt.2 ha)
            rcases hsb with e | e
            · left
              refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
            · right
              refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
          rw [hbox]
          rcases hsign with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
          · rw [F.drawing.quarter R φ hφ c (s * ((a + b) / 2), s * ((b - a) / 2))
              ⟨⟨by linarith, h3⟩, by linarith, h4⟩ h1.ne' h2.ne']
            simp only [h1, h2, decide_true, quarterSlot, if_true]
            exact hglue c
          · rw [F.drawing.quarter R φ hφ c (s * ((a + b) / 2), s * ((b - a) / 2))
              ⟨⟨h3, by linarith⟩, h4, by linarith⟩ h1.ne h2.ne]
            simp [quarterSlot, h1.not_gt, h2.not_gt]
        have hfar : ∀ᶠ q' in 𝓝 (X.boxPlane (F.crossing c) (a, b)), ∀ c', q' ∈ M c' → c' = c :=
          eventually_all.2 fun c' => by
            by_cases hcc : c' = c
            · exact Eventually.of_forall fun _ _ => hcc
            · filter_upwards [(hcl c').isOpen_compl.mem_nhds fun ⟨Q, hQ, e⟩ => hcc (F.bijective.1
                (X.eq_of_boxPlane_eq (abs_le_two_of_mem_diamond hQ) hab e).1)] with q' hq' hq''
              obtain ⟨Q, hQ, e⟩ := hq''
              exact absurd ⟨Q, hM (c := c) hQ, e⟩ hq'
        filter_upwards [hφq, hfar] with q' h1 h2
        rw [hin (c := c) ⟨_, ⟨ha, hb⟩, rfl⟩]
        by_cases h' : ∃ c', q' ∈ M c'
        · obtain ⟨c', hc'⟩ := h'
          rw [hin hc', h2 c' hc']
        · simp only [ψ, dif_neg h', h1, hval]
    · have hnd : ∀ x, q ∉ X.boxPlane x '' diamond := by
        rintro x ⟨Q, hQ, rfl⟩
        obtain ⟨c, rfl⟩ := F.bijective.2 x
        rcases (abs_le.2 hQ.1).lt_or_eq with h1 | h1
        · exact hex ⟨c, Q, ⟨abs_lt.1 h1, hQ.2⟩, rfl⟩
        · exact hq (X.boxPlane_mem_stateCurves _ h1 (abs_le.2 hQ.2))
      have hfar : ∀ᶠ q' in 𝓝 q, ∀ c, q' ∉ M c := eventually_all.2 fun c => by
        filter_upwards [(hcl c).isOpen_compl.mem_nhds (hnd _)] with q' hq' hq''
        obtain ⟨Q, hQ, e⟩ := hq''
        exact hq' ⟨Q, hM (c := c) hQ, e⟩
      filter_upwards [hoff q hq fun x hx => hnd x (image_mono (fun Q hQ => hQ.1) hx), hfar]
        with q' h1 h2
      simp only [ψ, dif_neg hex, dif_neg (not_exists.2 h2), h1]
  have hval : ∀ w, ψ (F.mark w) = U.leftFace ∅ w := fun w => by
    have hnot : ¬ ∃ c, F.mark w ∈ M c := fun ⟨c, Q, hQ, e⟩ =>
      F.mark_notMem_diamond w _ ⟨Q, hM (c := c) hQ, e⟩
    simp only [ψ, dif_neg hnot]
    rw [← F.box_cornerCoord]
    obtain ⟨c, s⟩ := w
    obtain ⟨hs, hs1, hs2, -⟩ := Drawing.cornerCoord_mem s
    rw [F.drawing.quarter R φ hφ c _ hs hs1 hs2]
    fin_cases s <;> norm_num [R, Drawing.cornerCoord, quarterSlot] <;> rfl
  have hconst : ψ (F.mark y) = ψ (F.mark z) := by
    let : TopologicalSpace (U.GluedFace ∅) := ⊥
    have : DiscreteTopology (U.GluedFace ∅) := ⟨rfl⟩
    have hy : F.mark y ∈ F.region z := h ▸ mem_connectedComponentIn (F.mark_notMem_stateCurves y)
    refine isPreconnected_connectedComponentIn.constant (fun q hq => ?_) hy
      (mem_connectedComponentIn (F.mark_notMem_stateCurves z))
    exact (continuousAt_const.congr (EventuallyEq.symm
      (hloc q (connectedComponentIn_subset _ _ hq)))).continuousWithinAt
  rw [hval, hval] at hconst
  exact hconst.symm

/-- **The regions at the slots are the pieces below the plane.** -/
theorem region_eq_iff (hc : P.IsConnected)
    (a b : StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram) :
    F.region a.1 = F.region b.1 ↔
      pieces (StateMap.faceWalk _) (StateMap.across _) a b :=
  Iff.trans ⟨leftFace_eq_of_region_eq hc, region_eq_of_leftFace_eq hc⟩
    (StateMap.leftFace_empty_eq_iff a b)

end SlotFrame

end SkeinStructure.StateSurface.BoxSystem

end
