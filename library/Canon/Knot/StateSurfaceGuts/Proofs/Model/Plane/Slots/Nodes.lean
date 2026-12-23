/-
The node of a face at a circle.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Slots.Edges

/-!
# The node of a face at a circle

The slots of one face of a planar code on one state circle are on one side of it.  So a face of
the plane has one node at each circle that it meets, and the face beyond the corner segment at an
end of a band has there the parent of the node of the slot facing that band from the other end.

## Main results

* `SkeinStructure.Guts.StateMap.side_eq_of_sameCycle`
* `SkeinStructure.StateSurface.BoxSystem.SlotFrame.exists_node`
-/

open Set Equiv Equiv.Perm

noncomputable section

namespace SkeinStructure.Guts.StateMap

variable {D : Canon.UnorientedDiagram}

/-- A slot has the node of a slot that faces a band, unless no slot of its face does. -/
theorem exists_slot_or_forall_not (z : Fin D.numCrossings × Fin 4) :
    (∀ w, (facePerm D).SameCycle z w → ¬D.FacesBand w) ∨
      ∃ v : Slot D, (facePerm D).SameCycle z v.1 ∧ D.side v.1 = D.side z := by
  by_cases hex : ∃ w, (facePerm D).SameCycle w z ∧ D.FacesBand w
  · obtain ⟨w, hw, hb⟩ := hex
    obtain ⟨k, rfl⟩ := hw.exists_nat_pow_eq
    right
    clear hw
    induction k with
    | zero => exact ⟨⟨w, hb⟩, SameCycle.rfl, rfl⟩
    | succ k ih =>
      rw [pow_succ', mul_apply]
      by_cases hz : D.FacesBand (facePerm D ((facePerm D ^ k) w))
      · exact ⟨⟨_, hz⟩, SameCycle.rfl, rfl⟩
      · obtain ⟨h1, h2, -⟩ := facesBand_facePerm ((facePerm D ^ k) w)
        obtain ⟨v, hv, hs⟩ := ih
        exact ⟨v, sameCycle_apply_left.2 hv, by
          rw [h2 fun h => hz (h1.2 h), Canon.UnorientedDiagram.side_nextSlot, hs]⟩
  · exact Or.inl fun w hw hb => hex ⟨w, hw.symm, hb⟩

/-- **A face of a planar code lies on one side of each circle that it meets.** -/
theorem side_eq_of_sameCycle (hD : D.IsPlanar) {z z' : Fin D.numCrossings × Fin 4}
    (h : (facePerm D).SameCycle z z') (hl : D.circleAt z = D.circleAt z') :
    D.side z = D.side z' := by
  rcases exists_slot_or_forall_not z with hno | ⟨v, hv, hs⟩
  · obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h hl
    induction k with
    | zero => rfl
    | succ k ih =>
      have hb := hno _ (⟨(k + 1 : ℕ), by rw [zpow_natCast]⟩ :
        (facePerm D).SameCycle z ((facePerm D ^ (k + 1)) z))
      rw [pow_succ', mul_apply] at hb ⊢
      obtain ⟨h1, h2, -⟩ := facesBand_facePerm ((facePerm D ^ k) z)
      rw [h2 fun h => hb (h1.2 h), Canon.UnorientedDiagram.side_nextSlot, ih]
  rcases exists_slot_or_forall_not z' with hno | ⟨v', hv', hs'⟩
  · exact absurd v.2 (hno _ (h.symm.trans hv))
  rw [← hs, ← hs', ← sameCycle_nextOnSide_iff, ← sameCycle_inv (f := nextOnSide D),
    ← faceWalk_mul_across]
  refine (Setoid.ext_iff.1 (isPrimed hD).vertices v v').2 ⟨?_,
    (le_sup_left : _ ≤ pieces (faceWalk D) (across D))
      ((sameCycle_faceWalk_iff v v').2 (hv.symm.trans (h.trans hv')))⟩
  exact (Canon.UnorientedDiagram.circleAt_eq_of_side_eq hs).trans
    (hl.trans (Canon.UnorientedDiagram.circleAt_eq_of_side_eq hs').symm)

end SkeinStructure.Guts.StateMap

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.StripFigure

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {P : Diagram.PD} {o : P.Orientation}
  {S : X.StateDiscs}

namespace SlotFrame

/-- **The node of a face at a circle.** -/
theorem exists_node (F : SlotFrame S o) (hc : P.IsConnected)
    (hU : (P.toLinkDiagram o).toUnorientedDiagram.IsPlanar) (hn : P.numCrossings ≠ 0) :
    ∃ ν : Set (EuclideanSpace ℝ (Fin 2)) → Fin S.count →
      Quotient (SameCycle.setoid (StateMap.facePerm (P.toLinkDiagram o).toUnorientedDiagram)) ×
        (P.toLinkDiagram o).toUnorientedDiagram.Side,
      (∀ (y : StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram) j,
        F.point y.1 (1, stripTop 1) ∈ S.circle j → ν (F.face y.1) j = StateMap.node _ y) ∧
      ∀ (y : StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram) b K j, X.IsFace K →
        F.onTop y.1 = !b → X.boxPlane (F.crossing y.1.1) (2 * sign b, 0) ∈ K →
        X.boxPlane (F.crossing y.1.1) (sign b, 0) ∈ S.circle j →
        ν K j = StateMap.parent _ y := by
  classical
  let U := (P.toLinkDiagram o).toUnorientedDiagram
  let meets := fun (K : Set (EuclideanSpace ℝ (Fin 2))) j z =>
    F.face z = K ∧ ∃ q ∈ Icc (-1 : ℝ) 1, F.point z (1, q) ∈ S.circle j
  let nodeOf := fun z : Fin U.numCrossings × Fin 4 =>
    (Quotient.mk (SameCycle.setoid (StateMap.facePerm U)) z, U.side z)
  let z₀ : Fin U.numCrossings × Fin 4 := (⟨0, Nat.pos_of_ne_zero hn⟩, 0)
  let ν := fun K j => if h : ∃ z, meets K j z then nodeOf h.choose else nodeOf z₀
  have hν : ∀ K j z, meets K j z → ν K j = nodeOf z := by
    intro K j z hz
    have hex : ∃ z, meets K j z := ⟨z, hz⟩
    simp only [ν, dif_pos hex]
    obtain ⟨hface, q, hq, hqj⟩ := hex.choose_spec
    obtain ⟨hface', q', hq', hqj'⟩ := hz
    have hcyc := F.sameCycle_of_face_eq hc (hface.trans hface'.symm)
    exact Prod.ext (Quotient.sound hcyc) (StateMap.side_eq_of_sameCycle hU hcyc
      ((F.circle_iff _ hc _ hq hq').1 ⟨j, hqj, hqj'⟩))
  refine ⟨ν, fun y j h => hν _ _ y.1 ⟨rfl, _, Ioo_subset_Icc_self (stripTop_mem 1), h⟩,
    fun y b K j hK hb hKb hj => hν K j (U.arcPartner true y.1) ?_⟩
  obtain ⟨⟨c, s⟩, hs⟩ := y
  obtain ⟨hw, hw', hnb⟩ : (U.arcPartner true (c, s)).1 = c ∧
      F.onTop (U.arcPartner true (c, s)) = b ∧
      ¬(P.toLinkDiagram o).FacesBand (U.arcPartner true (c, s)) := by
    obtain rfl | rfl : s = 1 ∨ s = 3 := hs <;>
      rw [Canon.UnorientedDiagram.arcPartner_true_apply] <;>
      cases hf : F.flip c <;> cases b <;>
      simp [SlotFrame.onTop, Drawing.slotEndSide, hf, Canon.UnorientedDiagram.FacesBand] at hb ⊢
  set w := U.arcPartner true (c, s)
  have hpt : ∀ p, F.point w (p, 0) = X.boxPlane (F.crossing c) (sign b * p, 0) := fun p => by
    rw [point, hw, hw', mul_zero]
  refine ⟨?_, 0, by norm_num, by rw [hpt, mul_one]; exact hj⟩
  have hseg : (fun p => F.point w (p, 0)) '' Icc (3 / 2) 2 ⊆ F.face w := by
    refine (F.isFace_face w).subset_of_meets (isPreconnected_Icc.image _ ?_) ?_ ⟨F.mark w,
      ⟨3 / 2, by norm_num, by rw [mark, if_neg hnb]⟩,
      mem_connectedComponentIn (F.mark_notMem_faceGraph w)⟩
    · simp only [hpt]
      exact ((X.continuous_boxPlane _).comp (by fun_prop)).continuousOn
    · rintro _ ⟨p, hp, rfl⟩
      have hp' : |p| = p := abs_of_pos (by linarith [hp.1])
      exact F.point_notMem_faceGraph w (by simp [hp', hp.2]) (by simp [hp']; linarith [hp.2])
        (by simp [hp']; linarith [hp.1]) (Or.inr (by simp [hp', hp.2]))
        (Or.inl (by simp [hp']; linarith [hp.1]))
  exact (F.isFace_face w).eq_of_mem hK (hseg ⟨2, by norm_num, (hpt 2).trans
    (by rw [mul_comm])⟩) hKb

end SlotFrame

end SkeinStructure.StateSurface.BoxSystem

end
