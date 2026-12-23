/-
The dictionary between the slots of a code and the collars of the strips.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Edges
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Slots.Nodes
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Slots.Regions

/-!
# Slots and collars

The slots facing bands of a connected code of a diagram are the collars at the two ends of the
strips of its boxes, the slot at the other end of a band being the other collar.  In this
dictionary circles are circles, white faces are faces of the plane, the walk round a face follows
the state circle backwards from the far corner of a collar to the near corner of the next, and
pieces below the plane are regions off the state curves.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.SlotCollars`: the dictionary.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.nonempty_slotCollars`
* `SkeinStructure.StateSurface.BoxSystem.SlotCollars.hasNext`: the hypothesis of
  `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.exists_slot`.
* `SkeinStructure.StateSurface.BoxSystem.SlotCollars.lo_eq_iff`
* `SkeinStructure.StateSurface.BoxSystem.SlotCollars.nonempty_crossingEquiv`
-/

open Set Filter Topology Metric

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf
  SkeinStructure.Guts.StripFigure

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- A turned corner of a strip in the coordinates `(p, q)`. -/
theorem stripPlane_corner (x : D.crossings) (e : Bool) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) :
    X.stripPlane x (sign e * p, sign e * (3 / 2)) =
      X.boxPlane x (sign e * p, sign e * stripTop p) := by
  rw [stripPlane, stripTop_of_mem hp]
  cases e <;> simp [sign, stripPos_neg]

variable {X} {P : Diagram.PD}

/-- The slots facing bands as the collars of the strips. -/
structure SlotCollars (S : X.StateDiscs) (o : P.Orientation) where
  /-- The collar of a slot. -/
  toCollar : StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram ≃ D.crossings × Bool
  /-- Over a band is the other collar of its strip. -/
  toCollar_overBand : ∀ y,
    toCollar (StateMap.overBand _ y) = ((toCollar y).1, !(toCollar y).2)
  /-- The circle of a slot is that through the near corner of its collar. -/
  circle_iff : ∀ y z,
    (∃ j, X.nearCorner (toCollar y) ∈ S.circle j ∧ X.nearCorner (toCollar z) ∈ S.circle j) ↔
      StateMap.lo _ y = StateMap.lo _ z
  /-- The collars in one face are a cycle of the walk round the white faces. -/
  face_iff : ∀ {K}, X.IsFace K → ∀ y, toCollar y ∈ X.sideSet K → ∀ z,
    toCollar z ∈ X.sideSet K ↔ (StateMap.faceWalk _).SameCycle y z
  /-- The walk round a face follows the state circle backwards from the far corner of a collar to
  the near corner of the next. -/
  exists_edge : ∀ {K}, X.IsFace K → ∀ y, toCollar y ∈ X.sideSet K →
    ∃ T, IsPreconnected T ∧ T ⊆ frontier K ∩ X.stateCurves ∧
      X.nearCorner (toCollar (StateMap.faceWalk _ y)) ∈ T ∧ X.farCorner (toCollar y) ∈ T
  /-- The faces of two slots are in one region off the state curves just in one piece. -/
  region_iff : ∀ {K K'}, X.IsFace K → X.IsFace K' → ∀ y z,
    toCollar y ∈ X.sideSet K → toCollar z ∈ X.sideSet K' → ∀ a ∈ K, ∀ b ∈ K',
      connectedComponentIn X.stateCurvesᶜ a = connectedComponentIn X.stateCurvesᶜ b ↔
        pieces (StateMap.faceWalk (P.toLinkDiagram o).toUnorientedDiagram) (StateMap.across _) y z
  /-- A face has one node at a circle: that of the slots at whose collars it meets the circle, and
  the parent at a corner segment that it meets from outside. -/
  exists_node : (P.toLinkDiagram o).toUnorientedDiagram.IsPlanar → P.numCrossings ≠ 0 →
    ∃ ν : Set (EuclideanSpace ℝ (Fin 2)) → Fin S.count →
      Quotient (Equiv.Perm.SameCycle.setoid
        (StateMap.facePerm (P.toLinkDiagram o).toUnorientedDiagram)) ×
        (P.toLinkDiagram o).toUnorientedDiagram.Side,
      ∀ K, X.IsFace K → ∀ j,
        (∀ y, toCollar y ∈ X.sideSet K → X.nearCorner (toCollar y) ∈ S.circle j →
          ν K j = StateMap.node _ y) ∧
        (∀ y, toCollar y ∈ X.sideSet K → X.farCorner (toCollar y) ∈ S.circle j →
          ν K j = StateMap.node _ (StateMap.faceWalk _ y)) ∧
        ∀ x b, X.boxPlane x (2 * sign b, 0) ∈ K → X.boxPlane x (sign b, 0) ∈ S.circle j →
          ν K j = StateMap.parent _ (toCollar.symm (x, !b))
  /-- The collars are those of a drawing in the boxes. -/
  exists_frame : ∃ F : SlotFrame S o, ∀ y, toCollar y = (F.crossing y.1.1, F.onTop y.1)

/-- **The slots facing bands of a connected code are the collars of the strips.** -/
theorem nonempty_slotCollars (S : X.StateDiscs) {o : P.Orientation} (hP : P.Presents o D)
    (hc : P.IsConnected) : Nonempty (SlotCollars S o) := by
  obtain ⟨F⟩ := nonempty_slotFrame (o := o) S hP
  set E : StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram → D.crossings × Bool :=
    fun y => (F.crossing y.1.1, F.onTop y.1) with hE
  have hbij : Function.Bijective E := by
    refine ⟨fun y z h => ?_, fun x => ?_⟩
    · obtain ⟨⟨c, s⟩, hs⟩ := y
      obtain ⟨⟨c', t⟩, ht⟩ := z
      simp only [hE, Prod.mk.injEq] at h
      obtain rfl := F.bijective.1 h.1
      obtain rfl | rfl : s = 1 ∨ s = 3 := hs <;> obtain rfl | rfl : t = 1 ∨ t = 3 := ht <;>
        first
          | rfl
          | (have h2 := h.2
             cases hf : F.flip c <;> simp [SlotFrame.onTop, Drawing.slotEndSide, hf] at h2)
    · obtain ⟨c, hc⟩ := F.bijective.2 x.1
      refine ⟨⟨(c, if x.2 = F.flip c then 1 else 3), ?_⟩, Prod.ext hc ?_⟩
      · split_ifs
        exacts [Or.inl rfl, Or.inr rfl]
      cases hb : x.2 <;> cases hf : F.flip c <;>
        simp [hE, SlotFrame.onTop, Drawing.slotEndSide, hf]
  have hcollar : ∀ y, E y ∈ X.sideSet (F.face y.1) := fun y => F.collar_subset_face y.1 y.2
  have hin : ∀ {K}, X.IsFace K → ∀ y, E y ∈ X.sideSet K → K = F.face y.1 := fun hK y h => by
    obtain ⟨q, hq⟩ := (region_nonempty (true, (E y).2)).image (X.stripPlane (E y).1)
    exact hK.eq_of_mem (F.isFace_face _) (h hq) (hcollar y hq)
  have hnear : ∀ y, X.nearCorner (E y) = F.point y.1 (1, stripTop 1) := fun y => by
    have := X.stripPlane_corner (E y).1 (E y).2 (p := 1) ⟨by norm_num, le_rfl⟩
    simpa [nearCorner, endPoint, SlotFrame.point, hE] using this
  have hfar : ∀ y, X.farCorner (E y) = F.point y.1 (-1, stripTop (-1)) := fun y => by
    have := X.stripPlane_corner (E y).1 (E y).2 (p := -1) ⟨le_rfl, by norm_num⟩
    simpa [farCorner, endPoint, SlotFrame.point, hE] using this
  refine ⟨Equiv.ofBijective E hbij, fun y => ?_, fun y z => ?_, fun hK y h z => ?_,
    fun hK y h => ?_, fun hK hK' y z hy hz a ha b hb => ?_, fun hU hn => ?_,
    F, fun y => rfl⟩
  · obtain ⟨⟨c, s⟩, hs⟩ := y
    simp only [Equiv.ofBijective_apply, hE, show ∀ z, (StateMap.overBand _ z).1 = acrossBand z.1
      from fun _ => rfl]
    obtain rfl | rfl : s = 1 ∨ s = 3 := hs <;> cases hf : F.flip c <;>
      rw [acrossBand, Canon.UnorientedDiagram.arcPartner_true_apply,
        Canon.UnorientedDiagram.arcPartner_false_apply] <;>
      simp [SlotFrame.onTop, Drawing.slotEndSide, hf]
  · simp only [Equiv.ofBijective_apply, hnear]
    exact F.circle_iff y.1 hc z.1 (Ioo_subset_Icc_self (stripTop_mem 1))
      (Ioo_subset_Icc_self (stripTop_mem 1))
  · simp only [Equiv.ofBijective_apply] at h ⊢
    obtain rfl := hin hK y h
    rw [StateMap.sameCycle_faceWalk_iff, ← SlotFrame.face_eq_iff (F := F) hc]
    exact ⟨fun hz => (hin (F.isFace_face _) z hz), fun e => e ▸ hcollar z⟩
  · simp only [Equiv.ofBijective_apply] at h ⊢
    obtain rfl := hin hK y h
    rw [hnear, hfar]
    exact F.exists_edge hc y
  · simp only [Equiv.ofBijective_apply] at hy hz
    rw [← F.region_eq_iff hc]
    obtain rfl := hin hK y hy
    obtain rfl := hin hK' z hz
    exact iff_of_eq (congrArg₂ (· = ·)
      (connectedComponentIn_eq (F.face_subset_region y.1 ha)).symm
      (connectedComponentIn_eq (F.face_subset_region z.1 hb)).symm)
  · obtain ⟨ν, hν, hν'⟩ := F.exists_node hc hU hn
    refine ⟨ν, fun K hK j => ⟨fun y hy h => ?_, fun y hy h => ?_, fun x b hx hj => ?_⟩⟩
    · rw [hin hK y (by simpa using hy)]
      exact hν y j (by simpa [hnear] using h)
    · obtain rfl := hin hK y (by simpa using hy)
      simp only [Equiv.ofBijective_apply, hfar] at h
      obtain ⟨T, hT, hs, ha, hb⟩ := F.exists_edge hc y
      rw [show F.face y.1 = F.face (StateMap.faceWalk _ y).1 from (F.face_eq_iff hc).2
        ((StateMap.sameCycle_faceWalk_iff _ _).1
          (Equiv.Perm.sameCycle_apply_right.2 Equiv.Perm.SameCycle.rfl))]
      exact hν _ j (subset_of_meets_member (C := fun i => S.circle i)
        (fun i => ((isCompact_sphere 0 1).image (S.param i).continuous).isClosed) S.disjoint hT
        (fun q hq => S.iUnion_eq.ge (hs hq).2) ⟨_, hb, h⟩ ha)
    · obtain ⟨y, hy⟩ := hbij.2 (x, !b)
      rw [show (Equiv.ofBijective E hbij).symm (x, !b) = y from
        (Equiv.symm_apply_eq _).2 hy.symm]
      obtain ⟨rfl, hb⟩ := Prod.ext_iff.1 hy
      exact hν' y b K j hK hb hx hj

namespace SlotCollars

variable {S : X.StateDiscs} {o : P.Orientation} (C : SlotCollars S o)

/-- **The next slot of a face**: its near corner is joined off the windows to the far corner of
the slot before it. -/
theorem hasNext : ∀ K, X.IsFace K → ∀ y, C.toCollar y ∈ X.sideSet K →
    C.toCollar (StateMap.faceWalk _ y) ∈ X.sideSet K ∧
      X.nearCorner (C.toCollar (StateMap.faceWalk _ y)) ∈
        connectedComponentIn (frontier K \ X.window K) (X.farCorner (C.toCollar y)) := by
  intro K hK y hy
  obtain ⟨T, hT, hs, ha, hb⟩ := C.exists_edge hK y hy
  have hoff : T ⊆ frontier K \ X.window K := by
    intro q hq
    refine ⟨(hs hq).1, fun hw => ?_⟩
    obtain ⟨k, -, p, hp, rfl⟩ := mem_iUnion₂.1 hw
    have hc := crossingWidth_mem
    have hk : |sign k.2 * (3 / 2 : ℝ)| ≤ 3 / 2 := by cases k.2 <;> norm_num [sign]
    have h1 := (X.stripPlane_mem_stateCurves_iff k.1 ⟨by linarith [hp.1, hc.2],
      by linarith [hp.2, hc.2]⟩ (hk.trans (by norm_num))).1 (hs hq).2
    exact absurd h1 (ne_of_lt (abs_lt.2 ⟨by linarith [hp.1, hc.2], by linarith [hp.2, hc.2]⟩))
  exact ⟨(C.face_iff hK y hy _).2 (Equiv.Perm.sameCycle_apply_right.2 Equiv.Perm.SameCycle.rfl),
    hT.subset_connectedComponentIn hb hoff ha⟩

/-- The circles of slots are those through their near corners. -/
theorem lo_eq_iff {y z} {i j : Fin S.count} (hy : X.nearCorner (C.toCollar y) ∈ S.circle i)
    (hz : X.nearCorner (C.toCollar z) ∈ S.circle j) :
    StateMap.lo _ y = StateMap.lo _ z ↔ i = j := by
  rw [← C.circle_iff y z]
  refine ⟨fun ⟨k, hk, hk'⟩ => ?_, fun e => ⟨i, hy, e ▸ hz⟩⟩
  have huniq : ∀ {q : EuclideanSpace ℝ (Fin 2)} {a b}, q ∈ S.circle a → q ∈ S.circle b → a = b :=
    fun ha hb => not_not.1 fun hne => disjoint_left.1 (S.disjoint hne) ha hb
  exact (huniq hy hk).trans (huniq hk' hz)

/-- The slots of one crossing are collars of one strip. -/
theorem fst_toCollar_eq {y z : StateMap.Slot (P.toLinkDiagram o).toUnorientedDiagram}
    (h : y.1.1 = z.1.1) : (C.toCollar y).1 = (C.toCollar z).1 := by
  obtain rfl | rfl : z = y ∨ z = StateMap.overBand _ y := by
    obtain ⟨⟨a, s⟩, hs⟩ := y
    obtain ⟨⟨b, t⟩, ht⟩ := z
    obtain rfl : a = b := h
    obtain rfl | rfl : s = 1 ∨ s = 3 := hs <;> obtain rfl | rfl : t = 1 ∨ t = 3 := ht <;>
      first
        | exact Or.inl rfl
        | (refine Or.inr (Subtype.ext ?_)
           simp only [show ∀ w, (StateMap.overBand _ w).1 = acrossBand w.1 from fun _ => rfl,
             acrossBand, Canon.UnorientedDiagram.arcPartner_true_apply,
             Canon.UnorientedDiagram.arcPartner_false_apply]
           simp)
  · rfl
  · rw [C.toCollar_overBand]

include C in
/-- The crossings of the code are those of the diagram. -/
theorem nonempty_crossingEquiv : Nonempty (Fin P.numCrossings ≃ D.crossings) := by
  set U := (P.toLinkDiagram o).toUnorientedDiagram
  let cr : Fin P.numCrossings → D.crossings := fun i => (C.toCollar ⟨(i, 1), Or.inl rfl⟩).1
  refine ⟨Equiv.ofBijective cr ⟨fun a b h => ?_, fun x => ?_⟩⟩
  · by_contra hab
    have h' : (C.toCollar ⟨(a, 1), Or.inl rfl⟩).1 = (C.toCollar ⟨(b, 1), Or.inl rfl⟩).1 := h
    by_cases hb : (C.toCollar ⟨(a, 1), Or.inl rfl⟩).2 = (C.toCollar ⟨(b, 1), Or.inl rfl⟩).2
    · exact hab (congrArg (fun y => y.1.1) (C.toCollar.injective (Prod.ext h' hb)))
    · have e : (⟨(a, 1), Or.inl rfl⟩ : StateMap.Slot U) =
          StateMap.overBand U ⟨(b, 1), Or.inl rfl⟩ := C.toCollar.injective (by
        rw [C.toCollar_overBand]
        exact Prod.ext h' (Bool.eq_not.2 hb))
      refine hab ((congrArg (fun y : StateMap.Slot U => y.1.1) e).trans ?_)
      simp [StateMap.overBand, acrossBand, Canon.UnorientedDiagram.arcPartner_fst]
      rfl
  · obtain ⟨y, hy⟩ := C.toCollar.surjective (x, true)
    exact ⟨y.1.1, (C.fst_toCollar_eq (y := ⟨(y.1.1, 1), Or.inl rfl⟩) (z := y) rfl).trans
      (congrArg Prod.fst hy)⟩

end SlotCollars

end SkeinStructure.StateSurface.BoxSystem

end
