/-
Third moves in standard position from the slide of a triangle.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleFootprint
import Canon.Bridge.Proofs.BarNatan.Reading
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.RenumberedDrawing
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleNormalise

/-!
# Third moves from slid triangles

A triangle of a code whose slide gives a second code is, once the crossings are renumbered so that
its corners come last, a third move in standard position, in the configuration that the heights at
the corners prescribe; the step between the codes so obtained matches crossings and free circles as
given.

## Main definitions

* `Canon.LinkDiagram.SlidTriangle.StartsStandard`: the first side is over at both ends and the
  corners follow anticlockwise, or it is under at both and they follow clockwise; the second
  side has the other height at its end.
* `Canon.LinkDiagram.SlidTriangle.reframe`, `backward`: the same triangle named in other ways.
* `Canon.LinkDiagram.SlidTriangle.standardData`: the third move in standard position.
* `Canon.LinkDiagram.SlidTriangle.dressedThree`, `dressedMirrorThree`: the dressed steps.
-/

noncomputable section

namespace Canon.LinkHomology

/-- The slide in standard position with the sliding strand under, read through a renumbering. -/
theorem slidSlot_map_of_even {D D₁ D₂ : UnorientedDiagram}
    (h : D₁.numCrossings = D₂.numCrossings) (h3 : 3 ≤ D₁.numCrossings)
    {f : Fin D.numCrossings → Fin D₁.numCrossings} (hf : Function.Injective f)
    {a b c : Fin D.numCrossings} (ha : f a = lastThreeCrossing h3 0)
    (hb : f b = lastThreeCrossing h3 1) (hc : f c = lastThreeCrossing h3 2) {s : Fin 4}
    (hs : ¬(s : ℕ) % 2 = 1) (t u : Fin 4) (z : Fin D.numCrossings × Fin 4) :
    slidSlot h h3 s t u (Prod.map f id z) =
      (Fin.cast h (Equiv.swap (f a) (f b) (f (D.triangleSlide c b a u (t + 3) s z).1)),
        (D.triangleSlide c b a u (t + 3) s z).2) := by
  simp only [slidSlot, if_neg hs]
  show (Fin.cast h (Equiv.swap (lastThreeCrossing h3 0) (lastThreeCrossing h3 1)
      (D₁.triangleSlide (lastThreeCrossing h3 2) (lastThreeCrossing h3 1) (lastThreeCrossing h3 0)
        u (t + 3) s (Prod.map f id z)).1),
    (D₁.triangleSlide (lastThreeCrossing h3 2) (lastThreeCrossing h3 1) (lastThreeCrossing h3 0)
      u (t + 3) s (Prod.map f id z)).2) = _
  rw [← ha, ← hb, ← hc, UnorientedDiagram.triangleSlide_map hf]
  generalize D.triangleSlide _ _ _ _ _ _ z = w
  rfl

end Canon.LinkHomology

namespace Canon.LinkDiagram

open LinkHomology

/-- A relabelling relabels the mirror images. -/
def Relabelling.mirror {D X : LinkDiagram} (R : D.Relabelling X) :
    D.mirror.Relabelling X.mirror where
  crossing := R.crossing
  circle := R.circle
  isPositive_eq c := congrArg (! ·) (R.isPositive_eq c)
  edge_eq x := by
    obtain ⟨y, rfl⟩ : ∃ y : Fin D.numCrossings × Fin 4, (y.1, y.2 - D.mirrorShift y.1) = x :=
      ⟨(x.1, x.2 + D.mirrorShift x.1), Prod.ext rfl (add_sub_cancel_right _ _)⟩
    have hk : ∀ c, X.mirrorShift (R.crossing c) = D.mirrorShift c := fun c => by
      simp [mirrorShift, R.isPositive_eq]
    have hR : ∀ z : Fin D.numCrossings × Fin 4,
        Prod.map R.crossing id (z.1, z.2 - D.mirrorShift z.1) =
          ((Prod.map R.crossing id z).1,
            (Prod.map R.crossing id z).2 - X.mirrorShift (Prod.map R.crossing id z).1) :=
      fun z => Prod.ext rfl (congrArg (z.2 - ·) (hk z.1).symm)
    refine (congrArg (Prod.map R.crossing id) (D.mirror_edge_sub y)).trans ((hR _).trans ?_)
    rw [R.edge_eq]
    exact (X.mirror_edge_sub _).symm.trans (congrArg X.mirror.edge (hR y).symm)

/-- The move of the slots depends on the set of the sides only. -/
theorem slideMove_congr {D : LinkDiagram} {z z' : Fin 3 → Fin D.numCrossings × Fin 4}
    (h : ∀ x, D.IsSideOf z' x ↔ D.IsSideOf z x) (x : Fin D.numCrossings × Fin 4) :
    D.slideMove z' x = D.slideMove z x := by
  unfold slideMove
  congr 1
  · exact propext (h x)
  · congr 1
    exact propext (h _)

namespace SlidTriangle

variable {D D' : LinkDiagram} {F : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
  (T : D.SlidTriangle F)

/-- The triangle with the same sides, named from other slots at its corners. -/
def reframe (leave : Fin 3 → Fin D.numCrossings × Fin 4) (step : Fin 4)
    (hstep : step = 1 ∨ step = 3) (hcorner : Function.Injective fun i => (leave i).1)
    (hedge : ∀ i, D.edge (leave i) = ((leave (i + 1)).1, (leave (i + 1)).2 - step))
    (hside : ∀ x, D.IsSideOf leave x ↔ T.IsSide x) : D.SlidTriangle F where
  leave := leave
  step := step
  step_odd := hstep
  corner_injective := hcorner
  edge_leave := hedge
  slide x := by rw [slideMove_congr hside, slideMove_congr hside]; exact T.slide x

theorem edge_leave_fst (i : Fin 3) : (D.edge (T.leave i)).1 = (T.leave (i + 1)).1 :=
  by rw [T.edge_leave]

theorem edge_leave_snd (i : Fin 3) :
    (D.edge (T.leave i)).2 + T.step = (T.leave (i + 1)).2 := by
  rw [T.edge_leave]
  exact sub_add_cancel _ _

/-- The triangle traversed the other way, from the end of the second side. -/
def backward : D.SlidTriangle F :=
  T.reframe (fun i => D.edge (T.leave (1 - i))) (-T.step)
    (by rcases T.step_odd with h | h <;> rw [h] <;> decide)
    (fun i k e => by
      simp only [edge_leave_fst] at e
      exact sub_right_injective (add_right_cancel (T.corner_injective e)))
    (fun i => by
      rw [D.edge_edge, T.edge_leave]
      refine Prod.ext ?_ ?_
      · exact congrArg (fun k => (T.leave k).1) (by abel)
      · show _ = (T.leave (1 - (i + 1) + 1)).2 - T.step - -T.step
        rw [sub_neg_eq_add, sub_add_cancel]
        exact congrArg (fun k => (T.leave k).2) (by abel))
    fun x => ⟨fun ⟨i, hi⟩ => ⟨1 - i, hi.symm.imp (fun h => h.trans (D.edge_edge _)) id⟩,
      fun ⟨i, hi⟩ => ⟨1 - i, by
        simp only [sub_sub_cancel, D.edge_edge]
        exact hi.symm⟩⟩

/-- The first side is over at both ends and the corners follow anticlockwise, or it is under at
both and they follow clockwise; the second side has the other height at its end. -/
structure StartsStandard : Prop where
  step : T.step = cornerTurn (T.leave 0).2
  finish : ((D.edge (T.leave 0)).2 : ℕ) % 2 = ((T.leave 0).2 : ℕ) % 2
  next : ((D.edge (T.leave 1)).2 : ℕ) % 2 ≠ ((T.leave 0).2 : ℕ) % 2

/-- The corners. -/
abbrev corner (i : Fin 3) : Fin D.numCrossings := (T.leave i).1

/-- The slide of a triangle traversed anticlockwise, in the form of the two parts of the library. -/
theorem triangleSlide_eq_slideMove (hstep : T.step = 1) (x : Fin D.numCrossings × Fin 4) :
    D.triangleSlide (T.corner 0) (T.corner 1) (T.corner 2) (T.leave 0).2 (D.edge (T.leave 0)).2
      (D.edge (T.leave 1)).2 x = D.slideMove T.leave x := by
  have hne : ∀ i j : Fin 3, i ≠ j → T.corner i ≠ T.corner j := fun i j => T.corner_injective.ne
  have hab : T.corner 0 ≠ T.corner 1 := hne 0 1 (by decide)
  have hbc : T.corner 1 ≠ T.corner 2 := hne 1 2 (by decide)
  have hca : T.corner 2 ≠ T.corner 0 := hne 2 0 (by decide)
  have h₁ : (D.edge (T.leave 0)).2 + 1 = (T.leave 1).2 := hstep ▸ T.edge_leave_snd 0
  have h₂ : (D.edge (T.leave 1)).2 + 1 = (T.leave 2).2 := hstep ▸ T.edge_leave_snd 1
  set a := T.corner 0
  set b := T.corner 1
  set c := T.corner 2
  set s := (T.leave 0).2 with hs
  set t := (D.edge (T.leave 0)).2 with ht
  set u := (D.edge (T.leave 1)).2 with hu
  have l₀ : T.leave 0 = (a, s) := rfl
  have l₁ : T.leave 1 = (b, t + 1) := Prod.ext rfl h₁.symm
  have l₂ : T.leave 2 = (c, u + 1) := Prod.ext rfl h₂.symm
  have e₀ : D.edge (a, s) = (b, t) := Prod.ext (T.edge_leave_fst 0) rfl
  have e₁ : D.edge (b, t + 1) = (c, u) := by
    rw [← l₁]
    exact Prod.ext (T.edge_leave_fst 1) rfl
  have e₂ : D.edge (c, u + 1) = (a, s + 3) := by
    rw [← l₂, T.edge_leave, hstep]
    exact congrArg (Prod.mk a) ((by decide : ∀ v : Fin 4, v - 1 = v + 3) _)
  have side : ∀ y, T.IsSide y ↔ y = (a, s) ∨ y = (b, t) ∨ y = (b, t + 1) ∨ y = (c, u) ∨
      y = (c, u + 1) ∨ y = (a, s + 3) := fun y => by
    simp only [SlidTriangle.IsSide, IsSideOf, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, l₀, l₁, l₂, e₀, e₁, e₂, or_assoc]
  obtain ⟨A₀, A₂, B₀, B₂, B₁, B₃, C₀, C₂, C₁, C₃, A₃, A₁⟩ :=
    D.toUnorientedDiagram.triangleSlide_apply s t u hab hbc hca
  have move : ∀ y z, T.IsSide y → D.opposite (D.edge y) = z → D.slideMove T.leave y = z :=
    fun y z hy e => (T.move_side hy).trans e
  have move' : ∀ y z, T.IsSide (D.opposite y) → D.edge (D.opposite y) = z →
      D.slideMove T.leave y = z := fun y z hy e => by
    rw [LinkDiagram.slideMove, if_neg fun h' => T.not_isSide_opposite h' hy, if_pos hy, e]
  have back : ∀ {p q}, D.edge p = q → D.edge q = p := fun h => by rw [← h, D.edge_edge]
  have four : ∀ v : Fin 4, v + 2 + 2 = v ∧ v + 1 + 2 = v + 3 ∧ v + 3 + 2 = v + 1 := by decide
  have hv : ∀ w v : Fin 4, v = w ∨ v = w + 1 ∨ v = w + 2 ∨ v = w + 3 := by decide
  have opp : ∀ (p : Fin D.numCrossings) (v : Fin 4), D.opposite (p, v) = (p, v + 2) :=
    fun _ _ => rfl
  obtain ⟨p, v⟩ := x
  by_cases ha : p = a
  · subst ha
    rcases hv s v with rfl | rfl | rfl | rfl
    · rw [A₀]; exact (move _ _ ((side _).2 (.inl rfl)) (by rw [e₀, opp])).symm
    · rw [A₁]; exact (move' _ _ ((side _).2 (by simp [opp, four])) (by
        rw [opp, (four s).2.1, back e₂])).symm
    · rw [A₂]; exact (move' _ _ ((side _).2 (by simp [opp, four])) (by
        rw [opp, (four s).1, e₀])).symm
    · rw [A₃]; exact (move _ _ ((side _).2 (by simp)) (by
        rw [back e₂, opp, (four u).2.1])).symm
  by_cases hb : p = b
  · subst hb
    rcases hv t v with rfl | rfl | rfl | rfl
    · rw [B₀]; exact (move _ _ ((side _).2 (by simp)) (by rw [back e₀, opp])).symm
    · rw [B₁]; exact (move _ _ ((side _).2 (by simp)) (by rw [e₁, opp])).symm
    · rw [B₂]; exact (move' _ _ ((side _).2 (by simp [opp, four])) (by
        rw [opp, (four t).1, back e₀])).symm
    · rw [B₃]; exact (move' _ _ ((side _).2 (by simp [opp, four])) (by
        rw [opp, (four t).2.2, e₁])).symm
  by_cases hc : p = c
  · subst hc
    rcases hv u v with rfl | rfl | rfl | rfl
    · rw [C₀]; exact (move _ _ ((side _).2 (by simp)) (by
        rw [back e₁, opp, (four t).2.1])).symm
    · rw [C₁]; exact (move _ _ ((side _).2 (by simp)) (by
        rw [e₂, opp, (four s).2.2])).symm
    · rw [C₂]; exact (move' _ _ ((side _).2 (by simp [opp, four])) (by
        rw [opp, (four u).1, back e₁])).symm
    · rw [C₃]; exact (move' _ _ ((side _).2 (by simp [opp, four])) (by
        rw [opp, (four u).2.2, e₂])).symm
  rw [UnorientedDiagram.triangleSlide_apply_of_ne (x := (p, v)) _ _ _ ha hb hc]
  have hn : ∀ w, ¬T.IsSide (p, w) := fun w => by simp [side, ha, hb, hc]
  rw [LinkDiagram.slideMove, if_neg (hn v), if_neg (by rw [opp]; exact hn _)]

section Standard

variable {e : Fin D.numCrossings ≃ Fin D'.numCrossings} (T : D.SlidTriangle (D.edgeAlong e))
  (hover : T.StartsStandard) {X X' : LinkDiagram} (R : D.Relabelling X) (R' : D'.Relabelling X')
  (hn : X.numCrossings = X'.numCrossings) (h3 : 3 ≤ X.numCrossings)
  (hR : ∀ i, R.crossing (T.corner i) = lastThreeCrossing h3 i)
  (hR' : ∀ c, R'.crossing (e c) = Fin.cast hn
    (Equiv.swap (lastThreeCrossing h3 0) (lastThreeCrossing h3 1) (R.crossing c)))

include hover hR hR' in
/-- The slide in the renumbered codes is the move of the slots. -/
theorem slidSlot_relabelled (z : Fin D.numCrossings × Fin 4) :
    slidSlot (D := X.toUnorientedDiagram) (D' := X'.toUnorientedDiagram) hn h3 (T.leave 0).2
        (D.edge (T.leave 0)).2 (D.edge (T.leave 1)).2 (Prod.map R.crossing id z) =
      Prod.map R'.crossing id (Prod.map e id (D.slideMove T.leave z)) := by
  have tail : ∀ w : Fin D.numCrossings × Fin 4,
      ((Fin.cast hn (Equiv.swap (R.crossing (T.corner 0)) (R.crossing (T.corner 1))
        (R.crossing w.1))), w.2) = Prod.map R'.crossing id (Prod.map e id w) := fun w => by
    refine Prod.ext ?_ rfl
    simp only [Prod.map, hR', hR]
  by_cases hs : ((T.leave 0).2 : ℕ) % 2 = 1
  · have hstep : T.step = 1 := hover.step.trans (if_pos hs)
    rw [← T.triangleSlide_eq_slideMove hstep]
    exact (slidSlot_map (D := D.toUnorientedDiagram) (D₁ := X.toUnorientedDiagram)
      (D₂ := X'.toUnorientedDiagram) (f := fun x => R.crossing x) hn h3 R.crossing.injective
      (hR 0) (hR 1) (hR 2) hs _ _ z).trans (tail _)
  · have hstep : T.backward.step = 1 := by
      show -T.step = 1
      rw [hover.step, cornerTurn, if_neg hs]
      decide
    have hl : ∀ i, T.backward.leave i = D.edge (T.leave (1 - i)) := fun i => rfl
    have hc : ∀ i, T.backward.corner i = T.corner (1 - i + 1) := fun i => T.edge_leave_fst _
    have hslot : (D.edge (T.backward.leave 0)).2 = (D.edge (T.leave 0)).2 + 3 := by
      rw [hl, D.edge_edge, sub_zero]
      exact (T.edge_leave_snd 0).symm.trans (by rw [hover.step, cornerTurn, if_neg hs])
    have hlast : (D.edge (T.backward.leave 1)).2 = (T.leave 0).2 := by
      rw [hl, D.edge_edge, sub_self]
    rw [← slideMove_congr (z' := T.backward.leave) (fun y => ⟨fun ⟨i, hi⟩ => ⟨1 - i,
      hi.symm.imp (fun h => h.trans (D.edge_edge _)) id⟩, fun ⟨i, hi⟩ => ⟨1 - i, by
        simp only [hl, sub_sub_cancel, D.edge_edge]
        exact hi.symm⟩⟩),
      ← T.backward.triangleSlide_eq_slideMove hstep, hslot, hlast, hc, hc, hc,
      hl 0, sub_zero]
    exact (slidSlot_map_of_even (D := D.toUnorientedDiagram) (D₁ := X.toUnorientedDiagram)
      (D₂ := X'.toUnorientedDiagram) (f := fun x => R.crossing x) hn h3 R.crossing.injective
      (hR 0) (hR 1) (hR 2) hs _ _ z).trans (tail _)

/-- The third move in standard position. -/
def standardData (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
    (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c) : ReidemeisterThreeData X X' where
  numCrossings_eq := hn
  three_le := h3
  numFreeCircles_eq := by
    simpa using Fintype.card_congr ((R.circle.symm.trans π).trans R'.circle)
  s := (T.leave 0).2
  t := (D.edge (T.leave 0)).2
  u := (D.edge (T.leave 1)).2
  t_parity := hover.finish
  u_parity := hover.next
  edge_ab := by
    rw [← hR 0, ← hR 1]
    exact (R.edge_eq (T.leave 0)).symm.trans
      (Prod.ext (congrArg R.crossing (T.edge_leave_fst 0)) rfl)
  edge_bc := by
    rw [← hR 1, ← hR 2, ← hover.step, T.edge_leave_snd]
    exact (R.edge_eq (T.leave 1)).symm.trans
      (Prod.ext (congrArg R.crossing (T.edge_leave_fst 1)) rfl)
  edge_ca := by
    rw [← hR 0, ← hR 2, ← hover.step, T.edge_leave_snd]
    exact (R.edge_eq (T.leave 2)).symm.trans
      (congrArg (Prod.map R.crossing id) (T.edge_leave 2))
  edge_eq x := by
    obtain ⟨y, rfl⟩ : ∃ y, Prod.map R.crossing id y = x :=
      ⟨(R.crossing.symm x.1, x.2), Prod.ext (R.crossing.apply_symm_apply _) rfl⟩
    rw [← R.edge_eq, T.slidSlot_relabelled hover R R' hn h3 hR hR',
      T.slidSlot_relabelled hover R R' hn h3 hR hR', ← R'.edge_eq, ← LinkDiagram.map_edgeAlong,
      T.slide, T.move_move]
  isPositive_eq x := by
    obtain ⟨c, rfl⟩ := R.crossing.surjective x
    rw [← hR', R'.isPositive_eq, hsign, R.isPositive_eq]

variable (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c)

/-- The slots at which the sides of the third move in standard position begin. -/
theorem sideStart_standardData (i : Fin 3) :
    (T.standardData hover R R' hn h3 hR hR' π hsign).sideStart i =
      Prod.map R.crossing id (T.leave i) := by
  fin_cases i
  · exact Prod.ext (hR 0).symm rfl
  · refine Prod.ext (hR 1).symm ?_
    show (D.edge (T.leave 0)).2 + cornerTurn (T.leave 0).2 = (T.leave 1).2
    rw [← hover.step]
    exact T.edge_leave_snd 0
  · refine Prod.ext (hR 2).symm ?_
    show (D.edge (T.leave 1)).2 + cornerTurn (T.leave 0).2 = (T.leave 2).2
    rw [← hover.step]
    exact T.edge_leave_snd 1

/-- The sides of the third move in standard position. -/
theorem isSideOf_standardData (y : Fin D.numCrossings × Fin 4) :
    X.IsSideOf (T.standardData hover R R' hn h3 hR hR' π hsign).sideStart
        (Prod.map R.crossing id y) ↔ T.IsSide y := by
  refine exists_congr fun i => ?_
  simp only [T.sideStart_standardData, ← R.edge_eq,
    (R.crossing.injective.prodMap Function.injective_id).eq_iff]

/-- Colourings that agree off the triangle are compatible with the move in standard position. -/
theorem compatThree_standardData {c : MarkedPoint D.toUnorientedDiagram → Bool}
    {c' : MarkedPoint D'.toUnorientedDiagram → Bool}
    {c₁ : MarkedPoint X.toUnorientedDiagram → Bool}
    {c₂ : MarkedPoint X'.toUnorientedDiagram → Bool}
    (h₁ : ∀ p, c₁ (R.point p) = c p) (h₂ : ∀ p, c₂ (R'.point p) = c' p)
    (hc : ∀ x, ¬T.IsSide x → c' (.inl (Prod.map e id (D.slideMove T.leave x))) = c (.inl x))
    (hk : ∀ k, c' (.inr (π k)) = c (.inr k))
    (hπ : ∀ k, (Fin.cast (T.standardData hover R R' hn h3 hR hR' π hsign).numFreeCircles_eq
      (R.circle k)) = R'.circle (π k)) :
    ReidemeisterMove.CompatThree (T.standardData hover R R' hn h3 hR hR' π hsign) c₁ c₂ := by
  refine ⟨fun x hx hx' => ?_, fun j => ?_⟩
  · obtain ⟨y, rfl⟩ : ∃ y, Prod.map R.crossing id y = x :=
      ⟨(R.crossing.symm x.1, x.2), Prod.ext (R.crossing.apply_symm_apply _) rfl⟩
    have hy : ¬T.IsSide y := fun h => by
      have h' := ((ReidemeisterMove.slideThree (T.standardData hover R R' hn h3 hR hR' π hsign))
        |>.isOldSide_iff _).2 ((T.isSideOf_standardData hover R R' hn h3 hR hR' π hsign y).2 h)
      exact h'.elim hx hx'
    rw [ReidemeisterThreeData.slidPoint_inl, ← ReidemeisterThreeData.slidSlot_eq]
    show c₂ (.inl (slidSlot hn h3 (T.leave 0).2 (D.edge (T.leave 0)).2 (D.edge (T.leave 1)).2
      (Prod.map R.crossing id y))) = _
    rw [T.slidSlot_relabelled hover R R' hn h3 hR hR']
    exact (h₂ (.inl _)).trans ((hc y hy).trans (h₁ (.inl y)).symm)
  · obtain ⟨k, rfl⟩ := R.circle.surjective j
    show c₂ (.inr (Fin.cast _ (R.circle k))) = _
    rw [hπ]
    exact (h₂ (.inr _)).trans ((hk k).trans (h₁ (.inr k)).symm)

end Standard

section Dressed

variable {e : Fin D.numCrossings ≃ Fin D'.numCrossings} (T : D.SlidTriangle (D.edgeAlong e))
  (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c)
  (σ : Equiv.Perm (Fin D.numCrossings)) (h3 : 3 ≤ D.numCrossings)

/-- The numbering of the second code in which the two crossings of the sliding strand exchange
their places. -/
def slidNumbering : Fin D'.numCrossings ≃ Fin D.numCrossings :=
  e.symm.trans (σ.trans (Equiv.swap (lastThreeCrossing h3 0) (lastThreeCrossing h3 1)))

theorem slidNumbering_apply (c : Fin D.numCrossings) :
    slidNumbering σ h3 (e := e) (e c) =
      Equiv.swap (lastThreeCrossing h3 0) (lastThreeCrossing h3 1) (σ c) := by
  simp [slidNumbering]

theorem numFreeCircles_eq_of_equiv (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) :
    D.numFreeCircles = D'.numFreeCircles := by
  simpa using Fintype.card_congr π

/-- The renumbering of the second code, back, with the free circles as given. -/
def slidPost : (D'.renumber (slidNumbering σ h3 (e := e))).Relabelling D' where
  crossing := (slidNumbering σ h3 (e := e)).symm
  circle := (finCongr (numFreeCircles_eq_of_equiv π).symm).trans π
  isPositive_eq := (D'.renumberRelabellingBack _).isPositive_eq
  edge_eq := (D'.renumberRelabellingBack _).edge_eq

/-- The renumbering of the second code with the free circles as given. -/
def slidRenumber : D'.Relabelling (D'.renumber (slidNumbering σ h3 (e := e))) where
  crossing := slidNumbering σ h3 (e := e)
  circle := π.symm.trans (finCongr (numFreeCircles_eq_of_equiv π))
  isPositive_eq := (D'.renumberRelabelling _).isPositive_eq
  edge_eq := (D'.renumberRelabelling _).edge_eq

/-- The triangle between mirror images. -/
def mirrorTriangle : D.mirror.SlidTriangle
    (D.mirror.edgeAlong (show Fin D.mirror.numCrossings ≃ Fin D'.mirror.numCrossings from e)) :=
  T.map (X := D.mirror) (Equiv.refl _) (fun c => -D.mirrorShift c)
    (fun x => by
      simp only [turnSlot, ← sub_eq_add_neg]
      exact D.mirror_edge_sub x)
    (fun x => by
      have hk : ∀ c, D'.mirrorShift (e c) = D.mirrorShift c := fun c => by
        simp [mirrorShift, hsign]
      refine (e.injective.prodMap Function.injective_id) ?_
      simp only [turnSlot, ← sub_eq_add_neg]
      refine (LinkDiagram.map_edgeAlong (D := D.mirror) (X := D'.mirror) e _).trans ?_
      have h : ∀ z : Fin D.numCrossings × Fin 4, Prod.map e id (z.1, z.2 - D.mirrorShift z.1) =
          ((Prod.map e id z).1, (Prod.map e id z).2 - D'.mirrorShift (Prod.map e id z).1) :=
        fun z => Prod.ext rfl (congrArg (z.2 - ·) (hk z.1).symm)
      refine (congrArg D'.mirror.edge (h x)).trans ((D'.mirror_edge_sub _).trans ?_)
      rw [← LinkDiagram.map_edgeAlong]
      exact (h _).symm)

/-- The mirror triangle starts in standard form if the triangle does with the other sense. -/
theorem startsStandard_mirrorTriangle
    (hstep : T.step = if ((T.leave 0).2 : ℕ) % 2 = 1 then 3 else 1)
    (hfinish : ((D.edge (T.leave 0)).2 : ℕ) % 2 = ((T.leave 0).2 : ℕ) % 2)
    (hnext : ((D.edge (T.leave 1)).2 : ℕ) % 2 ≠ ((T.leave 0).2 : ℕ) % 2) :
    (T.mirrorTriangle hsign).StartsStandard := by
  have e : ∀ i, (T.mirrorTriangle hsign).leave i =
      ((T.leave i).1, (T.leave i).2 - D.mirrorShift (T.leave i).1) :=
    fun i => Prod.ext rfl (sub_eq_add_neg _ _).symm
  have he : ∀ i, (D.mirror.edge ((T.mirrorTriangle hsign).leave i)).2 =
      (D.edge (T.leave i)).2 - D.mirrorShift (D.edge (T.leave i)).1 := fun i => by
    rw [e]
    exact congrArg Prod.snd (D.mirror_edge_sub _)
  have key : ∀ v w : Fin 4, (w : ℕ) % 2 = 1 → ((v - w : Fin 4) : ℕ) % 2 = 1 - (v : ℕ) % 2 := by
    decide
  have flip : ∀ (v : Fin 4) k, ((v - D.mirrorShift k : Fin 4) : ℕ) % 2 = 1 - (v : ℕ) % 2 :=
    fun v k => key v _ (D.mirrorShift_mod k)
  refine ⟨?_, ?_, ?_⟩
  · show T.step = cornerTurn ((T.mirrorTriangle hsign).leave 0).2
    rw [e, cornerTurn, hstep, flip]
    rcases Nat.mod_two_eq_zero_or_one ((T.leave 0).2 : ℕ) with h | h <;> simp [h]
  · rw [he, e, flip, flip, hfinish]
  · rw [he, e, flip, flip]
    omega

/-- Mirror points follow relabellings. -/
theorem mirrorPoint_point {A B : LinkDiagram} (R : A.Relabelling B)
    (p : MarkedPoint A.mirror.toUnorientedDiagram) :
    mirrorPoint B (R.mirror.point p) = R.point (mirrorPoint A p) := by
  rcases p with x | k
  · refine congrArg Sum.inl (Prod.ext rfl ?_)
    show x.2 + B.mirrorShift (R.crossing x.1) = x.2 + A.mirrorShift x.1
    rw [show B.mirrorShift (R.crossing x.1) = A.mirrorShift x.1 from
      congrArg (fun b : Bool => if b = true then (3 : Fin 4) else 1) (R.isPositive_eq x.1)]
  · rfl

theorem point_back (c : MarkedPoint D.toUnorientedDiagram → Bool)
    (p : MarkedPoint D.toUnorientedDiagram) :
    c ((D.renumberRelabellingBack σ).point ((D.renumberRelabelling σ).point p)) = c p := by
  rcases p with ⟨a, b⟩ | k
  · exact congrArg (fun z => c (.inl (z, b))) (σ.symm_apply_apply a)
  · rfl

theorem point_slidPost (c : MarkedPoint D'.toUnorientedDiagram → Bool)
    (p : MarkedPoint D'.toUnorientedDiagram) :
    c ((slidPost π σ h3 (e := e)).point ((slidRenumber π σ h3).point p)) = c p := by
  rcases p with ⟨a, b⟩ | k
  · exact congrArg (fun z => c (.inl (z, b)))
      ((slidNumbering σ h3 (e := e)).symm_apply_apply a)
  · exact congrArg (fun z => c (.inr z)) (π.apply_symm_apply k)

variable (hσ : ∀ i, σ (T.corner i) = lastThreeCrossing h3 i) (hover : T.StartsStandard)

/-- The third move between the codes. -/
def dressedThree : DressedStep D D' where
  source := D.renumber σ
  target := D'.renumber (slidNumbering σ h3 (e := e))
  pre := D.renumberRelabelling σ
  step := .move (.three (T.standardData hover (D.renumberRelabelling σ) (slidRenumber π σ h3)
    rfl h3 hσ (slidNumbering_apply σ h3) π hsign))
  post := slidPost π σ h3

variable (hmirror : (T.mirrorTriangle hsign).StartsStandard)

/-- The third move in the second configuration between the codes. -/
def dressedMirrorThree : DressedStep D D' where
  source := D.renumber σ
  target := D'.renumber (slidNumbering σ h3 (e := e))
  pre := D.renumberRelabelling σ
  step := .move (.mirrorThree ((T.mirrorTriangle hsign).standardData
    hmirror (D.renumberRelabelling σ).mirror
    (slidRenumber π σ h3).mirror rfl h3 hσ (slidNumbering_apply σ h3) π
    (fun c => congrArg (! ·) (hsign c))))
  post := slidPost π σ h3

theorem dressedThree_crossing (c : Fin D.numCrossings) (d : Fin D'.numCrossings) :
    (T.dressedThree π hsign σ h3 hσ hover).stepRel.crossing c d ↔ d = e c := by
  have key : (slidNumbering σ h3 (e := e)).symm
      (Equiv.swap (lastThreeCrossing h3 0) (lastThreeCrossing h3 1) (σ c)) = e c :=
    (Equiv.symm_apply_eq _).2 (slidNumbering_apply σ h3 c).symm
  rw [DressedStep.stepRel_crossing_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain rfl := ((ReidemeisterMove.slideThree _).stepRel_crossing _ _).1 hx
    exact key
  · rintro rfl
    exact ⟨_, ((ReidemeisterMove.slideThree _).stepRel_crossing _ _).2 rfl, key⟩

theorem dressedMirrorThree_crossing (c : Fin D.numCrossings) (d : Fin D'.numCrossings) :
    (T.dressedMirrorThree π hsign σ h3 hσ hmirror).stepRel.crossing c d ↔ d = e c := by
  have key : (slidNumbering σ h3 (e := e)).symm
      (Equiv.swap (lastThreeCrossing h3 0) (lastThreeCrossing h3 1) (σ c)) = e c :=
    (Equiv.symm_apply_eq _).2 (slidNumbering_apply σ h3 c).symm
  rw [DressedStep.stepRel_crossing_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain rfl := ((ReidemeisterMove.slideMirrorThree _).stepRel_crossing _ _).1 hx
    exact key
  · rintro rfl
    exact ⟨_, ((ReidemeisterMove.slideMirrorThree _).stepRel_crossing _ _).2 rfl, key⟩

theorem dressedThree_circle (k : Fin D.numFreeCircles) (l : Fin D'.numFreeCircles) :
    (T.dressedThree π hsign σ h3 hσ hover).stepRel.circle k l ↔ l = π k := by
  rw [DressedStep.stepRel_circle_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain rfl := ((ReidemeisterMove.slideThree _).stepRel_circle _ _).1 hx
    rfl
  · rintro rfl
    exact ⟨_, ((ReidemeisterMove.slideThree _).stepRel_circle _ _).2 rfl, rfl⟩

theorem dressedMirrorThree_circle (k : Fin D.numFreeCircles) (l : Fin D'.numFreeCircles) :
    (T.dressedMirrorThree π hsign σ h3 hσ hmirror).stepRel.circle k l ↔ l = π k := by
  rw [DressedStep.stepRel_circle_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain rfl := ((ReidemeisterMove.slideMirrorThree _).stepRel_circle _ _).1 hx
    rfl
  · rintro rfl
    exact ⟨_, ((ReidemeisterMove.slideMirrorThree _).stepRel_circle _ _).2 rfl, rfl⟩

/-- Colourings that agree off the triangle are compatible with the step. -/
theorem dressedThree_compat {c : MarkedPoint D.toUnorientedDiagram → Bool}
    {c' : MarkedPoint D'.toUnorientedDiagram → Bool}
    (hc : ∀ x, ¬T.IsSide x → c' (.inl (Prod.map e id (D.slideMove T.leave x))) = c (.inl x))
    (hk : ∀ k, c' (.inr (π k)) = c (.inr k)) :
    (T.dressedThree π hsign σ h3 hσ hover).Compat c c' := by
  refine ⟨fun p => c ((D.renumberRelabellingBack σ).point p),
    fun q => c' ((slidPost π σ h3).point q), fun p => ?_, ?_, fun _ => rfl⟩
  · rcases p with ⟨a, b⟩ | k
    · exact congrArg (fun z => c (.inl (z, b))) (σ.symm_apply_apply a)
    · rfl
  · exact T.compatThree_standardData hover (D.renumberRelabelling σ) (slidRenumber π σ h3) rfl h3
      hσ (slidNumbering_apply σ h3) π hsign
      (c₁ := fun p => c ((D.renumberRelabellingBack σ).point p))
      (c₂ := fun q => c' ((slidPost π σ h3).point q)) (point_back σ c) (point_slidPost π σ h3 c')
      hc hk
      fun k => congrArg _ (π.symm_apply_apply k).symm

/-- Colourings that agree off the triangle are compatible with the step of the second
configuration. -/
theorem dressedMirrorThree_compat {c : MarkedPoint D.toUnorientedDiagram → Bool}
    {c' : MarkedPoint D'.toUnorientedDiagram → Bool}
    (hc : ∀ x, ¬T.IsSide x → c' (.inl (Prod.map e id (D.slideMove T.leave x))) = c (.inl x))
    (hk : ∀ k, c' (.inr (π k)) = c (.inr k)) :
    (T.dressedMirrorThree π hsign σ h3 hσ hmirror).Compat c c' := by
  refine ⟨fun p => c ((D.renumberRelabellingBack σ).point p),
    fun q => c' ((slidPost π σ h3).point q), point_back σ c, ?_, fun _ => rfl⟩
  refine (T.mirrorTriangle hsign).compatThree_standardData
    (c := fun p => c (mirrorPoint D p)) (c' := fun p => c' (mirrorPoint D' p))
    hmirror (D.renumberRelabelling σ).mirror
    (slidRenumber π σ h3).mirror rfl h3 hσ (slidNumbering_apply σ h3) π
    (fun d => congrArg (! ·) (hsign d)) (fun p => ?_) (fun p => ?_) (fun x hx => ?_) hk
    fun k => congrArg _ (π.symm_apply_apply k).symm
  · show c ((D.renumberRelabellingBack σ).point
      (mirrorPoint (D.renumber σ) ((D.renumberRelabelling σ).mirror.point p))) = c (mirrorPoint D p)
    rw [mirrorPoint_point, point_back σ c]
  · show c' ((slidPost π σ h3).point (mirrorPoint (D'.renumber (slidNumbering σ h3 (e := e)))
      ((slidRenumber π σ h3).mirror.point p))) = c' (mirrorPoint D' p)
    rw [mirrorPoint_point, point_slidPost π σ h3 c']
  · obtain ⟨y, rfl⟩ : ∃ y : Fin D.numCrossings × Fin 4, (y.1, y.2 + -D.mirrorShift y.1) = x :=
      ⟨(x.1, x.2 + D.mirrorShift x.1), Prod.ext rfl (add_neg_cancel_right _ _)⟩
    have hk : ∀ d, D'.mirrorShift (e d) = D.mirrorShift d := fun d => by
      simp [mirrorShift, hsign]
    have he : ∀ z : Fin D.numCrossings × Fin 4,
        D.mirror.edge (turnSlot (X := D.mirror) (Equiv.refl _) (fun d => -D.mirrorShift d) z) =
          turnSlot (X := D.mirror) (Equiv.refl _) (fun d => -D.mirrorShift d) (D.edge z) :=
      fun z => by
        simp only [turnSlot, ← sub_eq_add_neg]
        exact D.mirror_edge_sub z
    have hside : ∀ z, D.mirror.IsSideOf (T.mirrorTriangle hsign).leave
        (turnSlot (X := D.mirror) (Equiv.refl _) (fun d => -D.mirrorShift d) z) ↔ T.IsSide z :=
      T.isSideOf_turnSlot (X := D.mirror) (Equiv.refl _) (fun d => -D.mirrorShift d) he
    have hm : D.mirror.slideMove (T.mirrorTriangle hsign).leave
        (turnSlot (X := D.mirror) (Equiv.refl _) (fun d => -D.mirrorShift d) y) =
        turnSlot (X := D.mirror) (Equiv.refl _) (fun d => -D.mirrorShift d)
          (D.slideMove T.leave y) :=
      T.slideMove_turnSlot (X := D.mirror) (Equiv.refl _) (fun d => -D.mirrorShift d) he y
    have hy : ¬T.IsSide y := fun h => hx ((hside y).2 h)
    show c' (mirrorPoint D' (.inl (Prod.map e id (D.mirror.slideMove
        (T.mirrorTriangle hsign).leave
        (turnSlot (X := D.mirror) (Equiv.refl _) (fun d => -D.mirrorShift d) y))))) =
      c (mirrorPoint D (.inl _))
    rw [hm]
    have back : ∀ {A : LinkDiagram} (z : Fin A.numCrossings × Fin 4),
        mirrorPoint A (.inl (z.1, z.2 + -A.mirrorShift z.1)) = .inl z := fun {A} z =>
      congrArg Sum.inl (Prod.ext rfl (neg_add_cancel_right _ _))
    have hz : (Prod.map e id (turnSlot (X := D.mirror) (Equiv.refl _)
        (fun d => -D.mirrorShift d) (D.slideMove T.leave y))) =
        ((e (D.slideMove T.leave y).1),
          (D.slideMove T.leave y).2 + -D'.mirrorShift (e (D.slideMove T.leave y).1)) :=
      Prod.ext rfl (congrArg (fun v => (D.slideMove T.leave y).2 + -v) (hk _).symm)
    exact (congrArg c' ((congrArg (fun w => mirrorPoint D' (.inl w)) hz).trans
      (back (Prod.map e id (D.slideMove T.leave y))))).trans
      ((hc y hy).trans (congrArg c (back y)).symm)

end Dressed

end SlidTriangle

end Canon.LinkDiagram
