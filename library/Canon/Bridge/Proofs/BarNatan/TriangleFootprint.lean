import Canon.Bridge.Proofs.BarNatan.TriangleUnique
import Canon.Bridge.Proofs.BarNatan.Reading
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleCircles

/-!
# Two readings of a third move have one footprint

A third move of either configuration is the slide of a triangle in the sense of
`Canon.LinkDiagram.SlidTriangle`.  As such a triangle is determined by the edges after the slide,
two third moves between the same codes, read in the same or in opposite directions and with the
same correspondence of crossings and free circles, have one footprint.

## Main results

* `Canon.LinkHomology.ReidemeisterMove.exists_slide`;
* `Canon.LinkHomology.ReidemeisterMove.Slide.hasFootprint`, `.hasReversedFootprint`;
* `Canon.LinkHomology.ReidemeisterMove.hasFootprint_of_reading_three` and its three companions
  for moves that are undone.
-/

noncomputable section

namespace Canon.LinkDiagram

variable {D X : LinkDiagram}

variable (D) in
/-- The edges of a second code read on the slots of a first, along a bijection of the
crossings. -/
def edgeAlong (e : Fin D.numCrossings ≃ Fin X.numCrossings)
    (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  Prod.map e.symm id (X.edge (Prod.map e id x))

theorem map_edgeAlong (e : Fin D.numCrossings ≃ Fin X.numCrossings)
    (x : Fin D.numCrossings × Fin 4) :
    Prod.map e id (D.edgeAlong e x) = X.edge (Prod.map e id x) :=
  Prod.ext (e.apply_symm_apply _) rfl

/-- A relabelling keeps the orientations at the slots. -/
theorem Relabelling.isOutgoing_map (M : D.Relabelling X) (x : Fin D.numCrossings × Fin 4) :
    X.isOutgoing (Prod.map M.crossing id x) = D.isOutgoing x := by
  simp [isOutgoing, M.isPositive_eq]

/-- A left colouring read through a relabelling is one. -/
theorem IsLeftColouring.comp_point {c : LinkHomology.MarkedPoint X.toUnorientedDiagram → Bool}
    (hc : X.IsLeftColouring c) (M : D.Relabelling X) :
    D.IsLeftColouring fun p => c (M.point p) where
  edge x := by
    show c (.inl (Prod.map M.crossing id (D.edge x))) = c (.inl (Prod.map M.crossing id x))
    rw [M.edge_eq, hc.edge]
  turn x := by
    have e : Prod.map M.crossing id (D.turn x) = X.turn (Prod.map M.crossing id x) := rfl
    show c (.inl (Prod.map M.crossing id (D.turn x))) =
      !((c (.inl (Prod.map M.crossing id x)) ^^ _) ^^ _)
    rw [e, hc.turn, ← e, M.isOutgoing_map, M.isOutgoing_map]

namespace SlidTriangle

variable {F : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4} (T : D.SlidTriangle F)
  {G : Fin X.numCrossings × Fin 4 → Fin X.numCrossings × Fin 4}
  (e : Fin D.numCrossings ≃ Fin X.numCrossings)

/-- Slots read in a code with renumbered crossings and turned slots. -/
def turnSlot (k : Fin D.numCrossings → Fin 4) (x : Fin D.numCrossings × Fin 4) :
    Fin X.numCrossings × Fin 4 :=
  (e x.1, x.2 + k x.1)

theorem turnSlot_bijective (k : Fin D.numCrossings → Fin 4) :
    Function.Bijective (turnSlot e k) := by
  refine ⟨fun x y h => ?_, fun y => ⟨(e.symm y.1, y.2 - k (e.symm y.1)), ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have h₁' : x.1 = y.1 := e.injective h₁
    simp only [turnSlot, h₁'] at h₂
    exact Prod.ext h₁' (add_right_cancel h₂)
  · simp [turnSlot]

theorem opposite_turnSlot (k : Fin D.numCrossings → Fin 4) (x : Fin D.numCrossings × Fin 4) :
    X.opposite (turnSlot e k x) = turnSlot e k (D.opposite x) :=
  Prod.ext rfl (by simp [turnSlot, UnorientedDiagram.opposite, add_right_comm])

section

variable (k : Fin D.numCrossings → Fin 4)
  (he : ∀ x, X.edge (turnSlot e k x) = turnSlot e k (D.edge x))

include he in
theorem isSideOf_turnSlot (x : Fin D.numCrossings × Fin 4) :
    X.IsSideOf (fun i => turnSlot e k (T.leave i)) (turnSlot e k x) ↔ T.IsSide x := by
  refine exists_congr fun i => ?_
  simp only [he, (turnSlot_bijective e k).1.eq_iff]

include he in
theorem slideMove_turnSlot (x : Fin D.numCrossings × Fin 4) :
    X.slideMove (fun i => turnSlot e k (T.leave i)) (turnSlot e k x) =
      turnSlot e k (D.slideMove T.leave x) := by
  have h : ∀ y, X.IsSideOf (fun i => turnSlot e k (T.leave i)) (turnSlot e k y) ↔ T.IsSide y :=
    T.isSideOf_turnSlot e k he
  unfold slideMove
  rw [opposite_turnSlot]
  by_cases h₁ : T.IsSide x
  · rw [if_pos ((h x).2 h₁), if_pos h₁, he, opposite_turnSlot]
  by_cases h₂ : T.IsSide (D.opposite x)
  · rw [if_neg (mt (h x).1 h₁), if_neg h₁, if_pos ((h _).2 h₂), if_pos h₂, he]
  · rw [if_neg (mt (h x).1 h₁), if_neg h₁, if_neg (mt (h _).1 h₂), if_neg h₂]

/-- The triangle in a code with renumbered crossings and turned slots. -/
def map (hG : ∀ x, G (turnSlot e k x) = turnSlot e k (F x)) : X.SlidTriangle G where
  leave i := turnSlot e k (T.leave i)
  step := T.step
  step_odd := T.step_odd
  corner_injective := fun _ _ h => T.corner_injective (e.injective h)
  edge_leave i := by
    rw [he, T.edge_leave]
    exact Prod.ext rfl (sub_add_eq_add_sub _ _ _)
  slide y := by
    obtain ⟨x, rfl⟩ := (turnSlot_bijective e k).2 y
    rw [hG, T.slide, T.slideMove_turnSlot e k he, he, T.slideMove_turnSlot e k he]

theorem isSide_map (hG : ∀ x, G (turnSlot e k x) = turnSlot e k (F x))
    (x : Fin D.numCrossings × Fin 4) :
    (T.map e k he hG).IsSide (turnSlot e k x) ↔ T.IsSide x :=
  T.isSideOf_turnSlot e k he x

theorem isCorner_map (hG : ∀ x, G (turnSlot e k x) = turnSlot e k (F x))
    (c : Fin D.numCrossings) : (T.map e k he hG).IsCorner (e c) ↔ T.IsCorner c :=
  exists_congr fun _ => e.injective.eq_iff

end

variable (he : ∀ x, X.edge (Prod.map e id x) = Prod.map e id (F x))

include he in
theorem isSideOf_opposite (x : Fin D.numCrossings × Fin 4) :
    X.IsSideOf (fun i => Prod.map e id (D.opposite (T.leave i))) (Prod.map e id x) ↔
      T.IsSide (D.opposite x) := by
  refine exists_congr fun i => ?_
  have h : F (D.opposite (T.leave i)) = D.opposite (D.edge (T.leave i)) :=
    T.isReversed_of_isSide (T.isSide_leave i)
  simp only [he, h, (e.injective.prodMap Function.injective_id).eq_iff]
  exact or_congr D.opposite_involutive.eq_iff.symm D.opposite_involutive.eq_iff.symm

include he in
theorem slideMove_opposite (x : Fin D.numCrossings × Fin 4) :
    X.slideMove (fun i => Prod.map e id (D.opposite (T.leave i))) (Prod.map e id x) =
      Prod.map e id (D.slideMove T.leave x) := by
  have ho : ∀ y, X.opposite (Prod.map e id y) = Prod.map e id (D.opposite y) := fun _ => rfl
  have hr : ∀ z, T.IsSide z → F (D.opposite z) = D.opposite (D.edge z) :=
    fun z hz => T.isReversed_of_isSide hz
  have hs : ∀ y, X.IsSideOf (fun i => Prod.map e id (D.opposite (T.leave i)))
      (Prod.map e id y) ↔ T.IsSide (D.opposite y) := T.isSideOf_opposite e he
  have hs' : X.IsSideOf (fun i => Prod.map e id (D.opposite (T.leave i)))
      (Prod.map e id (D.opposite x)) ↔ T.IsSide x := by
    rw [hs, opposite_opposite]
  unfold slideMove
  rw [ho]
  by_cases h : T.IsSide (D.opposite x)
  · have h' : ¬T.IsSide x := fun h' => T.not_isSide_opposite h' h
    have hx := hr _ h
    rw [opposite_opposite] at hx
    rw [if_pos ((hs x).2 h), he, ho, hx, opposite_opposite, if_neg h', if_pos h]
  · rw [if_neg (mt (hs x).1 h)]
    by_cases h' : T.IsSide x
    · rw [if_pos (hs'.2 h'), if_pos h', he, hr x h']
    · rw [if_neg (mt hs'.1 h'), if_neg h', if_neg h]

/-- The triangle after the slide, which slides back. -/
def reverse (hG : ∀ x, G (Prod.map e id x) = Prod.map e id (D.edge x)) : X.SlidTriangle G where
  leave i := Prod.map e id (D.opposite (T.leave i))
  step := T.step
  step_odd := T.step_odd
  corner_injective := fun _ _ h => T.corner_injective (e.injective h)
  edge_leave i := by
    rw [he, show F (D.opposite (T.leave i)) = D.opposite (D.edge (T.leave i)) from
      T.isReversed_of_isSide (T.isSide_leave i), T.edge_leave]
    exact Prod.ext rfl (sub_add_eq_add_sub _ _ _)
  slide y := by
    obtain ⟨x, rfl⟩ := (e.surjective.prodMap Function.surjective_id) y
    rw [hG, T.slideMove_opposite e he, he, T.slideMove_opposite e he, T.slide, T.move_move,
      T.move_move]

theorem isSide_reverse (hG : ∀ x, G (Prod.map e id x) = Prod.map e id (D.edge x))
    (x : Fin D.numCrossings × Fin 4) :
    (T.reverse e he hG).IsSide (Prod.map e id x) ↔ T.IsSide (D.opposite x) :=
  T.isSideOf_opposite e he x

theorem isCorner_reverse (hG : ∀ x, G (Prod.map e id x) = Prod.map e id (D.edge x))
    (c : Fin D.numCrossings) : (T.reverse e he hG).IsCorner (e c) ↔ T.IsCorner c :=
  exists_congr fun _ => e.injective.eq_iff

end SlidTriangle

end Canon.LinkDiagram

namespace Canon.LinkHomology

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

/-- The crossing after the slide of the two strands that meet at a crossing. -/
def slidCrossing : Fin D.numCrossings ≃ Fin D'.numCrossings :=
  (Equiv.swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq)

/-- The slots at which the sides begin. -/
def sideStart : Fin 3 → Fin D.numCrossings × Fin 4 :=
  ![(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
    (M.crossingC, M.u + cornerTurn M.s)]

theorem edge_sideStart (k : Fin 3) : D.edge (M.sideStart k) =
    ((M.sideStart (k + 1)).1, (M.sideStart (k + 1)).2 - cornerTurn M.s) := by
  fin_cases k <;> simp [sideStart, M.edge_ab, M.edge_bc, M.edge_ca, crossingA, crossingB,
    crossingC]

theorem isSideOf_iff (x : Fin D.numCrossings × Fin 4) :
    D.IsSideOf M.sideStart x ↔ ∃ l, M.localSlot l = x ∧ Triangle.side l ≠ l := by
  obtain ⟨e00, e01, -, -, -, e11, e12, -, e20, e21, -, -⟩ := M.localSlot_eq
  have hstart : ∀ k, M.sideStart k = M.localSlot (k, ![1, 2, 1] k) := fun k => by
    fin_cases k
    exacts [e01.symm, e12.symm, e21.symm]
  have h : ∀ l, Triangle.side l ≠ l ↔
      ∃ k : Fin 3, l = (k, ![1, 2, 1] k) ∨ l = Triangle.side (k, ![1, 2, 1] k) := by decide
  have h' : ∀ k : Fin 3, Triangle.side (k, ![1, 2, 1] k) ≠ (k, ![1, 2, 1] k) := by decide
  constructor
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨_, (hstart k).symm, h' k⟩
    · refine ⟨Triangle.side (k, ![1, 2, 1] k), ?_, (h _).2 ⟨k, .inr rfl⟩⟩
      rw [hstart, M.side_localSlot _ (h' k)]
  · rintro ⟨l, rfl, hl⟩
    obtain ⟨k, rfl | rfl⟩ := (h l).1 hl
    · exact ⟨k, .inl (hstart k).symm⟩
    · exact ⟨k, .inr (by rw [hstart, M.side_localSlot _ (h' k)])⟩

theorem slidePerm_eq_slideMove (x : Fin D.numCrossings × Fin 4) :
    M.slidePerm x = D.slideMove M.sideStart x := by
  have hopp : ∀ l : Fin 3 × Fin 4,
      D.opposite (M.localSlot l) = M.localSlot (l.1, l.2 + 2) := fun l => by
    refine Prod.ext rfl ?_
    show M.orient l.2 + M.base l.1 + 2 = M.orient (l.2 + 2) + M.base l.1
    have h : ∀ r b : Fin 4, r + b + 2 = r + 2 + b ∧ -r + b + 2 = -(r + 2) + b := by decide
    unfold orient
    split_ifs
    exacts [(h _ _).1, (h _ _).2]
  have hlocal : ∀ l : Fin 3 × Fin 4,
      (Triangle.side l ≠ l →
        Triangle.slide l = ((Triangle.side l).1, (Triangle.side l).2 + 2)) ∧
      (Triangle.side l = l → Triangle.side (l.1, l.2 + 2) ≠ (l.1, l.2 + 2) ∧
        Triangle.slide l = Triangle.side (l.1, l.2 + 2)) := by decide
  have hiff : ∀ l, D.IsSideOf M.sideStart (M.localSlot l) ↔ Triangle.side l ≠ l := fun l => by
    rw [M.isSideOf_iff]
    exact ⟨fun ⟨l', e, h⟩ => M.localSlot_injective e ▸ h, fun h => ⟨l, rfl, h⟩⟩
  by_cases hx : ∀ k, M.corner k ≠ x.1
  · have hn : ∀ y : Fin D.numCrossings × Fin 4, y.1 = x.1 → ¬D.IsSideOf M.sideStart y := by
      intro y hy h
      obtain ⟨l, rfl, -⟩ := (M.isSideOf_iff y).1 h
      exact hx l.1 hy
    rw [M.slidePerm_of_not hx, LinkDiagram.slideMove, if_neg (hn x rfl),
      if_neg (hn (D.opposite x) rfl)]
  · obtain ⟨l, rfl⟩ := (M.corner_or_not x).2 (by simpa using hx)
    rw [M.slidePerm_localSlot, LinkDiagram.slideMove]
    by_cases hl : Triangle.side l = l
    · obtain ⟨h₁, h₂⟩ := (hlocal l).2 hl
      rw [if_neg fun h => (hiff l).1 h hl, hopp, if_pos ((hiff _).2 h₁), h₂,
        M.side_localSlot _ h₁]
    · rw [if_pos ((hiff l).2 hl), M.side_localSlot l hl, hopp, (hlocal l).1 hl]

theorem slidePerm_slidePerm (x : Fin D.numCrossings × Fin 4) :
    M.slidePerm (M.slidePerm x) = x := by
  by_cases hx : ∀ k, M.corner k ≠ x.1
  · rw [M.slidePerm_of_not hx, M.slidePerm_of_not hx]
  · obtain ⟨l, rfl⟩ := (M.corner_or_not x).2 (by simpa using hx)
    rw [M.slidePerm_localSlot, M.slidePerm_localSlot, Triangle.slide_slide]

/-- The triangle of the data. -/
def slidTriangle : D.SlidTriangle (D.edgeAlong M.slidCrossing) where
  leave := M.sideStart
  step := cornerTurn M.s
  step_odd := by
    unfold cornerTurn
    split_ifs <;> simp
  corner_injective := by
    have h : (fun k => (M.sideStart k).1) = M.corner := funext fun k => by fin_cases k <;> rfl
    exact h ▸ M.corner_injective
  edge_leave := M.edge_sideStart
  slide x := by
    refine (M.slidCrossing.injective.prodMap Function.injective_id) ?_
    rw [LinkDiagram.map_edgeAlong, ← M.slidePerm_eq_slideMove, ← M.slidePerm_eq_slideMove]
    conv_lhs => rw [← M.slidePerm_slidePerm x]
    exact M.edge_slideEquiv (M.slidePerm x)

theorem isCorner_slidTriangle (c : Fin D.numCrossings) : M.slidTriangle.IsCorner c ↔
    c = M.crossingA ∨ c = M.crossingB ∨ c = M.crossingC := by
  simp [LinkDiagram.SlidTriangle.IsCorner, slidTriangle, sideStart, Fin.exists_fin_succ,
    eq_comm]

theorem slidCrossing_eq {c : Fin D.numCrossings} (h : ¬M.slidTriangle.IsCorner c) :
    M.slidCrossing c = M.samePlace c := by
  simp only [M.isCorner_slidTriangle, not_or] at h
  simp [slidCrossing, samePlace, Equiv.swap_apply_of_ne_of_ne h.1 h.2.1]

theorem slidCrossing_mem (c : Fin D.numCrossings) :
    M.slidCrossing c ∈ ({M.samePlace M.crossingA, M.samePlace M.crossingB,
      M.samePlace M.crossingC} : Finset (Fin D'.numCrossings)) ↔ M.slidTriangle.IsCorner c := by
  have hAB : M.crossingA ≠ M.crossingB := fun e => absurd (M.corner_injective e :)
    (show (0 : Fin 3) ≠ 1 by decide)
  have hAC : M.crossingA ≠ M.crossingC := fun e => absurd (M.corner_injective e :)
    (show (0 : Fin 3) ≠ 2 by decide)
  have hBC : M.crossingB ≠ M.crossingC := fun e => absurd (M.corner_injective e :)
    (show (1 : Fin 3) ≠ 2 by decide)
  rw [M.isCorner_slidTriangle]
  simp only [Finset.mem_insert, Finset.mem_singleton, slidCrossing,
    Equiv.trans_apply, finCongr_apply, samePlace, (Fin.cast_injective M.numCrossings_eq).eq_iff]
  by_cases hA : c = M.crossingA
  · simp [hA]
  by_cases hB : c = M.crossingB
  · simp [hB]
  simp [hA, hB, Equiv.swap_apply_of_ne_of_ne hA hB]

/-- A slot at which a side of the new triangle begins. -/
theorem slidSlot_sideStart (k : Fin 3) :
    slidSlot M.numCrossings_eq M.three_le M.s M.t M.u (M.sideStart k) =
      Prod.map M.slidCrossing id (D.opposite (D.edge (M.sideStart k))) := by
  rw [M.slidSlot_eq]
  show Prod.map M.slidCrossing id (M.slidePerm (M.sideStart k)) = _
  rw [M.slidePerm_eq_slideMove]
  exact congrArg _ (M.slidTriangle.move_side (M.slidTriangle.isSide_leave k))

theorem mem_sideStart (x : Fin D.numCrossings × Fin 4) :
    x ∈ [(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
      (M.crossingC, M.u + cornerTurn M.s)] ↔ ∃ k, M.sideStart k = x := by
  simp [sideStart, Fin.exists_fin_succ, eq_comm]

end ReidemeisterThreeData

namespace ReidemeisterMove

variable {D D' E E' : LinkDiagram}

/-- A move read as the slide of a triangle. -/
structure Slide (m : ReidemeisterMove D D') where
  /-- The crossings of the same two strands. -/
  crossing : Fin D.numCrossings ≃ Fin D'.numCrossings
  /-- The free circles. -/
  circle : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles
  /-- The triangle. -/
  triangle : D.SlidTriangle (D.edgeAlong crossing)
  stepRel_crossing : ∀ c d, m.stepRel.crossing c d ↔ d = crossing c
  stepRel_circle : ∀ k l, m.stepRel.circle k l ↔ l = circle k
  circlePoint_eq : ∀ k, m.circlePoint k = .inr (circle k)
  mem_innerOld : ∀ c, c ∈ m.innerOld ↔ triangle.IsCorner c
  mem_innerNew : ∀ c, crossing c ∈ m.innerNew ↔ triangle.IsCorner c
  outerCrossing_eq : ∀ c, ¬triangle.IsCorner c → m.outerCrossing c = crossing c
  isOldSide_iff : ∀ x, m.IsOldSide x ↔ triangle.IsSide x
  isNewSide_iff : ∀ x, m.IsNewSide (Prod.map crossing id x) ↔ triangle.IsSide (D.opposite x)

/-- The new sides of a triangle, given the slots at which they begin. -/
theorem mem_new_iff {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (T : D.SlidTriangle (D.edgeAlong e)) {l : List (Fin D'.numCrossings × Fin 4)}
    (hl : ∀ y, y ∈ l ↔ ∃ k, y = Prod.map e id (D.opposite (D.edge (T.leave k))))
    (x : Fin D.numCrossings × Fin 4) :
    (Prod.map e id x ∈ l ∨ D'.edge (Prod.map e id x) ∈ l) ↔ T.IsSide (D.opposite x) := by
  simp only [hl, ← LinkDiagram.map_edgeAlong, (e.injective.prodMap Function.injective_id).eq_iff]
  have h : ∀ k, D.edgeAlong e (D.opposite (D.edge (T.leave k))) = D.opposite (T.leave k) :=
    fun k => by
      have := T.isReversed_of_isSide (T.isSide_edge (T.isSide_leave k))
      rwa [LinkDiagram.SlidTriangle.IsReversed, D.edge_edge] at this
  have hF : ∀ k, D.edgeAlong e x = D.opposite (D.edge (T.leave k)) ↔ x = D.opposite (T.leave k) :=
    fun k => by
      refine ⟨fun e' => ?_, fun e' => ?_⟩
      · rw [← h k, ← e', T.slid_slid]
      · rw [e', ← h k, T.slid_slid]
  simp only [hF, LinkDiagram.SlidTriangle.IsSide, LinkDiagram.IsSideOf,
    D.opposite_involutive.eq_iff, ← exists_or, or_comm]

/-- The old sides of a triangle, given the slots at which they begin. -/
theorem mem_old_iff {F : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
    (T : D.SlidTriangle F) {l : List (Fin D.numCrossings × Fin 4)}
    (hl : ∀ y, y ∈ l ↔ ∃ k, y = T.leave k) (x : Fin D.numCrossings × Fin 4) :
    (x ∈ l ∨ D.edge x ∈ l) ↔ T.IsSide x := by
  simp only [hl, LinkDiagram.SlidTriangle.IsSide, LinkDiagram.IsSideOf, ← exists_or]
  exact exists_congr fun k => or_congr Iff.rfl
    ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [h, D.edge_edge]⟩

/-- The slide of a third move in the first configuration. -/
def slideThree (M : ReidemeisterThreeData D D') : (ReidemeisterMove.three M).Slide where
  crossing := M.slidCrossing
  circle := finCongr M.numFreeCircles_eq
  triangle := M.slidTriangle
  stepRel_crossing _ _ := Iff.rfl
  stepRel_circle _ _ := Iff.rfl
  circlePoint_eq _ := rfl
  mem_innerOld c := by simp [innerOld, M.isCorner_slidTriangle]
  mem_innerNew := M.slidCrossing_mem
  outerCrossing_eq _ h := (M.slidCrossing_eq h).symm
  isOldSide_iff := mem_old_iff _ fun y => by
    simp [oldSides, ReidemeisterThreeData.slidTriangle, ReidemeisterThreeData.sideStart,
      Fin.exists_fin_succ]
  isNewSide_iff := mem_new_iff _ fun y => by
    simp only [newSides, List.mem_map, M.mem_sideStart]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, M.slidSlot_sideStart k⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k, rfl⟩, M.slidSlot_sideStart k⟩

/-- The turn of the slots that switches a crossing. -/
abbrev mirrorTurn (D : LinkDiagram) (c : Fin D.numCrossings) : Fin 4 :=
  if D.isPositive c then 3 else 1

/-- The slide of a third move in the second configuration. -/
def slideMirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror) :
    (ReidemeisterMove.mirrorThree M).Slide :=
  let e : Fin D.numCrossings ≃ Fin D'.numCrossings := M.slidCrossing
  let i : Fin D.mirror.numCrossings ≃ Fin D.numCrossings := Equiv.refl _
  let k : Fin D.mirror.numCrossings → Fin 4 := mirrorTurn D
  have hk : ∀ c, mirrorTurn D' (e c) = mirrorTurn D c := fun c => by
    have h : (!D'.isPositive (e c)) = !D.isPositive c := M.isPositive_eq c
    simp only [mirrorTurn, Bool.not_inj h]
  have he : ∀ x, D.edge (LinkDiagram.SlidTriangle.turnSlot i k x) =
      LinkDiagram.SlidTriangle.turnSlot i k (D.mirror.edge x) := fun x =>
    ((D.rotateSlots (mirrorTurn D)).apply_symm_apply _).symm
  have hψ : ∀ x, Prod.map e id (LinkDiagram.SlidTriangle.turnSlot i k x) =
      D'.rotateSlots (mirrorTurn D') (Prod.map M.slidCrossing id x) := fun x => Prod.ext rfl (by
    show x.2 + mirrorTurn D x.1 = x.2 + mirrorTurn D' (e x.1)
    exact congrArg (x.2 + ·) (hk _).symm)
  have hG : ∀ x, D.edgeAlong e (LinkDiagram.SlidTriangle.turnSlot i k x) =
      LinkDiagram.SlidTriangle.turnSlot i k (D.mirror.edgeAlong M.slidCrossing x) := fun x =>
    (e.injective.prodMap Function.injective_id) <|
      ((LinkDiagram.map_edgeAlong e _).trans ((congrArg D'.edge (hψ x)).trans
        ((D'.rotateSlots (mirrorTurn D')).apply_symm_apply _).symm)).trans <|
        (congrArg (D'.rotateSlots (mirrorTurn D'))
          (LinkDiagram.map_edgeAlong M.slidCrossing x).symm).trans (hψ _).symm
  let T : D.SlidTriangle (D.edgeAlong e) := M.slidTriangle.map i k he hG
  have hcorner : ∀ c, T.IsCorner c ↔ M.slidTriangle.IsCorner c := fun c =>
    M.slidTriangle.isCorner_map i k he hG c
  have hold : ∀ c, c ∈ (ReidemeisterMove.mirrorThree M).innerOld ↔ T.IsCorner c := fun c => by
    refine Iff.trans ?_ ((M.isCorner_slidTriangle c).symm.trans (hcorner c).symm)
    exact Finset.mem_insert.trans
      (or_congr Iff.rfl (Finset.mem_insert.trans (or_congr Iff.rfl Finset.mem_singleton)))
  { crossing := e
    circle := finCongr M.numFreeCircles_eq
    triangle := T
    stepRel_crossing := fun _ _ => Iff.rfl
    stepRel_circle := fun _ _ => Iff.rfl
    circlePoint_eq := fun _ => rfl
    mem_innerOld := hold
    mem_innerNew := fun c => (M.slidCrossing_mem c).trans (hcorner c).symm
    outerCrossing_eq := fun c h => (M.slidCrossing_eq fun h' => h ((hcorner c).2 h')).symm
    isOldSide_iff := mem_old_iff T fun y => by
      constructor
      · intro h
        simp only [oldSides, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h
        exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
      · rintro ⟨j, rfl⟩
        fin_cases j
        exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))]
    isNewSide_iff := mem_new_iff T fun y => by
      have h : ∀ j, Prod.map e id (D.opposite (D.edge (T.leave j))) =
          D'.rotateSlots (mirrorTurn D')
            (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u (M.sideStart j)) := fun j =>
        ((congrArg (fun z => Prod.map e id (D.opposite z)) (he (M.sideStart j))).trans
          ((congrArg (Prod.map e id)
            (LinkDiagram.SlidTriangle.opposite_turnSlot i k _)).trans (hψ _))).trans
          (congrArg (D'.rotateSlots (mirrorTurn D')) (M.slidSlot_sideStart j).symm)
      refine List.mem_map.trans ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨j, rfl⟩ := (M.mem_sideStart x).1 hx
        exact ⟨j, (h j).symm⟩
      · rintro ⟨j, rfl⟩
        exact ⟨_, (M.mem_sideStart _).2 ⟨j, rfl⟩, (h j).symm⟩ }

/-- A move with the codes of a third move is the slide of a triangle. -/
theorem exists_slide {m : ReidemeisterMove D D'}
    (hm : (∃ M, m = .three M) ∨ ∃ M, m = .mirrorThree M) : Nonempty m.Slide := by
  rcases hm with ⟨M, rfl⟩ | ⟨M, rfl⟩
  exacts [⟨slideThree M⟩, ⟨slideMirrorThree M⟩]

namespace Slide

variable {m : ReidemeisterMove D D'} {n : ReidemeisterMove E E'} (S : m.Slide) (T : n.Slide)
  {L : Link} {c : MarkedPoint E.toUnorientedDiagram → Bool}

/-- **Two slides with one correspondence have one footprint.** -/
theorem hasFootprint (hE : E.IsProjectionOf L) (hc : E.IsLeftColouring c)
    (M : E.Relabelling D) (M' : E'.Relabelling D')
    (hM : ∀ c, M'.crossing (T.crossing c) = S.crossing (M.crossing c))
    (hk : ∀ k, M'.circle (T.circle k) = S.circle (M.circle k)) : n.HasFootprint m M M' := by
  have hsym : ∀ y : Fin D.numCrossings × Fin 4,
      Prod.map M.crossing id (Prod.map M.crossing.symm id y) = y :=
    fun y => Prod.ext (M.crossing.apply_symm_apply _) rfl
  have hψ : ∀ y : Fin E.numCrossings × Fin 4, Prod.map M'.crossing id (Prod.map T.crossing id y) =
      Prod.map S.crossing id (Prod.map M.crossing id y) := fun y => Prod.ext (hM y.1) rfl
  let u := LinkDiagram.SlidTriangle.turnSlot (D := D) (X := E) M.crossing.symm fun _ => 0
  have hu : ∀ x, u x = Prod.map M.crossing.symm id x := fun x => Prod.ext rfl (add_zero _)
  have he : ∀ x, E.edge (u x) = u (D.edge x) := fun x => by
    apply (M.crossing.injective.prodMap Function.injective_id)
    rw [hu, hu, M.edge_eq, hsym, hsym]
  have hG : ∀ x, E.edgeAlong T.crossing (u x) = u (D.edgeAlong S.crossing x) := fun x => by
    apply ((T.crossing.trans M'.crossing).injective.prodMap Function.injective_id)
    have e : ∀ y : Fin E.numCrossings × Fin 4, Prod.map (T.crossing.trans M'.crossing) id y =
        Prod.map M'.crossing id (Prod.map T.crossing id y) := fun _ => rfl
    rw [e, e, hu, hu, LinkDiagram.map_edgeAlong, M'.edge_eq, hψ, hψ, hsym, hsym,
      LinkDiagram.map_edgeAlong]
  let U := S.triangle.map M.crossing.symm (fun _ => 0) he hG
  have hcorner : ∀ a, T.triangle.IsCorner a ↔ S.triangle.IsCorner (M.crossing a) := fun a => by
    have := S.triangle.isCorner_map M.crossing.symm (fun _ => 0) he hG (M.crossing a)
    rw [Equiv.symm_apply_apply] at this
    exact (U.isCorner_iff T.triangle hE hc).trans this
  have hside : ∀ x, T.triangle.IsSide x ↔ S.triangle.IsSide (Prod.map M.crossing id x) :=
    fun x => by
      have := S.triangle.isSide_map M.crossing.symm (fun _ => 0) he hG (Prod.map M.crossing id x)
      rw [show LinkDiagram.SlidTriangle.turnSlot M.crossing.symm (fun _ => (0 : Fin 4))
          (Prod.map M.crossing id x) = x from
        Prod.ext (M.crossing.symm_apply_apply _) (add_zero _)] at this
      exact (U.isSide_iff T.triangle hE hc).trans this
  refine ⟨fun a => ?_, fun a => ?_, fun a ha => ?_, fun k => .inl ?_, fun x => ?_, fun x => ?_⟩
  · rw [T.mem_innerOld, S.mem_innerOld, hcorner]
  · obtain ⟨a, rfl⟩ := T.crossing.surjective a
    rw [T.mem_innerNew, hM, S.mem_innerNew, hcorner]
  · rw [T.mem_innerOld] at ha
    rw [T.outerCrossing_eq a ha, hM, S.outerCrossing_eq _ fun h => ha ((hcorner a).2 h)]
  · rw [T.circlePoint_eq, S.circlePoint_eq]
    exact congrArg Sum.inr (hk k)
  · rw [T.isOldSide_iff, S.isOldSide_iff, hside]
  · obtain ⟨x, rfl⟩ := (T.crossing.surjective.prodMap Function.surjective_id) x
    rw [T.isNewSide_iff, hψ, S.isNewSide_iff, hside]
    rfl

/-- **Two slides with inverse correspondences have reversed footprints.** -/
theorem hasReversedFootprint (hE : E.IsProjectionOf L) (hc : E.IsLeftColouring c)
    (M : E.Relabelling D') (M' : E'.Relabelling D)
    (hM : ∀ c, S.crossing (M'.crossing (T.crossing c)) = M.crossing c)
    (hk : ∀ k, S.circle (M'.circle (T.circle k)) = M.circle k) :
    n.HasReversedFootprint m M M' := by
  let e : Fin D.numCrossings ≃ Fin E.numCrossings := S.crossing.trans M.crossing.symm
  have hMe : ∀ y : Fin D.numCrossings × Fin 4,
      Prod.map M.crossing id (Prod.map e id y) = Prod.map S.crossing id y :=
    fun y => Prod.ext (M.crossing.apply_symm_apply _) rfl
  have hψ : ∀ y : Fin D.numCrossings × Fin 4,
      Prod.map M'.crossing id (Prod.map T.crossing id (Prod.map e id y)) = y :=
    fun y => Prod.ext (S.crossing.injective ((hM _).trans (M.crossing.apply_symm_apply _))) rfl
  have he : ∀ x, E.edge (Prod.map e id x) = Prod.map e id (D.edgeAlong S.crossing x) := fun x => by
    apply (M.crossing.injective.prodMap Function.injective_id)
    rw [M.edge_eq, hMe, hMe, LinkDiagram.map_edgeAlong]
  have hG : ∀ x, E.edgeAlong T.crossing (Prod.map e id x) = Prod.map e id (D.edge x) :=
    fun x => by
      apply ((T.crossing.trans M'.crossing).injective.prodMap Function.injective_id)
      have e' : ∀ y : Fin E.numCrossings × Fin 4, Prod.map (T.crossing.trans M'.crossing) id y =
          Prod.map M'.crossing id (Prod.map T.crossing id y) := fun _ => rfl
      rw [e', e', LinkDiagram.map_edgeAlong, M'.edge_eq, hψ, hψ]
  let U := S.triangle.reverse e he hG
  have hcorner : ∀ a, T.triangle.IsCorner (e a) ↔ S.triangle.IsCorner a := fun a =>
    (U.isCorner_iff T.triangle hE hc).trans (S.triangle.isCorner_reverse e he hG a)
  have hside : ∀ x, T.triangle.IsSide (Prod.map e id x) ↔ S.triangle.IsSide (D.opposite x) :=
    fun x => (U.isSide_iff T.triangle hE hc).trans (S.triangle.isSide_reverse e he hG x)
  have hMe' : ∀ a, M.crossing (e a) = S.crossing a := fun a => M.crossing.apply_symm_apply _
  have hTe : ∀ a, M'.crossing (T.crossing (e a)) = a := fun a =>
    S.crossing.injective ((hM _).trans (hMe' a))
  refine ⟨fun a => ?_, fun a => ?_, fun a ha => ?_, fun k => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    rw [T.mem_innerOld, hcorner, hMe', S.mem_innerNew]
  · obtain ⟨a, rfl⟩ := (e.trans T.crossing).surjective a
    simp only [Equiv.trans_apply]
    rw [T.mem_innerNew, hcorner, hTe, S.mem_innerOld]
  · obtain ⟨a, rfl⟩ := e.surjective a
    rw [T.mem_innerOld, hcorner] at ha
    rw [T.outerCrossing_eq _ fun h => ha ((hcorner a).1 h), hTe, S.mem_innerOld,
      S.outerCrossing_eq a ha, hMe']
    exact ⟨ha, rfl⟩
  · exact ⟨T.circle k, T.circlePoint_eq k, by rw [S.circlePoint_eq, hk]⟩
  · obtain ⟨x, rfl⟩ := (e.surjective.prodMap Function.surjective_id) x
    rw [T.isOldSide_iff, hside, hMe, S.isNewSide_iff]
  · obtain ⟨x, rfl⟩ :=
      ((e.trans T.crossing).surjective.prodMap Function.surjective_id) x
    show n.IsNewSide (Prod.map T.crossing id (Prod.map e id x)) ↔
      m.IsOldSide (Prod.map M'.crossing id (Prod.map T.crossing id (Prod.map e id x)))
    rw [T.isNewSide_iff, hψ, S.isOldSide_iff,
      show E.opposite (Prod.map e id x) = Prod.map e id (D.opposite x) from rfl, hside,
      LinkDiagram.opposite_opposite]

end Slide

/-! ### Two readings of one step -/

variable {X Y : LinkDiagram} {L : Link}
  {c : MarkedPoint X.toUnorientedDiagram → Bool} {d : MarkedPoint Y.toUnorientedDiagram → Bool}

open LinkDiagram (Relabelling)

/-- Two third moves with the relations of one step have one footprint. -/
theorem hasFootprint_of_reading_three {m : ReidemeisterMove D D'} {n : ReidemeisterMove E E'}
    {pre : X.Relabelling D} {post : D'.Relabelling Y} {pre' : X.Relabelling E}
    {post' : E'.Relabelling Y}
    (h : DressedStep.stepRel ⟨D, D', pre, .move m, post⟩ =
      DressedStep.stepRel ⟨E, E', pre', .move n, post'⟩)
    (hm : (∃ M, m = .three M) ∨ ∃ M, m = .mirrorThree M)
    (hn : (∃ M, n = .three M) ∨ ∃ M, n = .mirrorThree M) (V : X.Drawing L)
    (hc : X.IsLeftColouring c) :
    n.HasFootprint m (Relabelling.between pre pre') (Relabelling.betweenSources post post') := by
  obtain ⟨S⟩ := exists_slide hm
  obtain ⟨T⟩ := exists_slide hn
  let I : E.Relabelling X := Relabelling.between (identityRelabelling X) pre'
  refine S.hasFootprint T (V.pullback I).toVisits.isProjectionOf (hc.comp_point I) _ _
    (fun a => ?_) fun k => ?_
  · obtain ⟨a, rfl⟩ := pre'.crossing.surjective a
    have := congrFun (congrFun (congrArg StepRel.crossing h) a)
      (post'.crossing (T.crossing (pre'.crossing a)))
    rw [DressedStep.stepRel_crossing_iff, DressedStep.stepRel_crossing_iff] at this
    obtain ⟨b, hb, e⟩ := this.mpr ⟨_, (T.stepRel_crossing _ _).2 rfl, rfl⟩
    refine post.crossing.injective ?_
    rw [Relabelling.crossing_betweenSources, Relabelling.crossing_between, ← e,
      (S.stepRel_crossing _ _).1 hb]
  · obtain ⟨k, rfl⟩ := pre'.circle.surjective k
    have := congrFun (congrFun (congrArg StepRel.circle h) k)
      (post'.circle (T.circle (pre'.circle k)))
    rw [DressedStep.stepRel_circle_iff, DressedStep.stepRel_circle_iff] at this
    obtain ⟨b, hb, e⟩ := this.mpr ⟨_, (T.stepRel_circle _ _).2 rfl, rfl⟩
    refine post.circle.injective ?_
    rw [Relabelling.circle_betweenSources, Relabelling.circle_between, ← e,
      (S.stepRel_circle _ _).1 hb]

/-- Two undone third moves with the relations of one step have one footprint. -/
theorem hasFootprint_of_reading_unmove_three {m : ReidemeisterMove D' D}
    {n : ReidemeisterMove E' E} {pre : X.Relabelling D} {post : D'.Relabelling Y}
    {pre' : X.Relabelling E} {post' : E'.Relabelling Y}
    (h : DressedStep.stepRel ⟨D, D', pre, .unmove m, post⟩ =
      DressedStep.stepRel ⟨E, E', pre', .unmove n, post'⟩)
    (hm : (∃ M, m = .three M) ∨ ∃ M, m = .mirrorThree M)
    (hn : (∃ M, n = .three M) ∨ ∃ M, n = .mirrorThree M) (W : Y.Drawing L)
    (hd : Y.IsLeftColouring d) :
    n.HasFootprint m (Relabelling.betweenSources post post') (Relabelling.between pre pre') := by
  obtain ⟨S⟩ := exists_slide hm
  obtain ⟨T⟩ := exists_slide hn
  refine S.hasFootprint T (W.pullback post').toVisits.isProjectionOf (hd.comp_point post') _ _
    (fun a => ?_) fun k => ?_
  · obtain ⟨b, hb⟩ := pre'.crossing.surjective (T.crossing a)
    have := congrFun (congrFun (congrArg StepRel.crossing h) b) (post'.crossing a)
    rw [DressedStep.stepRel_crossing_iff, DressedStep.stepRel_crossing_iff] at this
    obtain ⟨a', ha', e⟩ := this.mpr ⟨a, (T.stepRel_crossing _ _).2 hb, rfl⟩
    rw [← hb, Relabelling.crossing_between, (S.stepRel_crossing _ _).1 ha']
    refine congrArg S.crossing (post.crossing.injective ?_)
    rw [Relabelling.crossing_betweenSources, e]
  · obtain ⟨b, hb⟩ := pre'.circle.surjective (T.circle k)
    have := congrFun (congrFun (congrArg StepRel.circle h) b) (post'.circle k)
    rw [DressedStep.stepRel_circle_iff, DressedStep.stepRel_circle_iff] at this
    obtain ⟨a', ha', e⟩ := this.mpr ⟨k, (T.stepRel_circle _ _).2 hb, rfl⟩
    rw [← hb, Relabelling.circle_between, (S.stepRel_circle _ _).1 ha']
    refine congrArg S.circle (post.circle.injective ?_)
    rw [Relabelling.circle_betweenSources, e]

/-- A third move and an undone one with the relations of one step have reversed footprints. -/
theorem hasReversedFootprint_of_reading_three {m : ReidemeisterMove D' D}
    {n : ReidemeisterMove E E'} {pre : X.Relabelling D} {post : D'.Relabelling Y}
    {pre' : X.Relabelling E} {post' : E'.Relabelling Y}
    (h : DressedStep.stepRel ⟨D, D', pre, .unmove m, post⟩ =
      DressedStep.stepRel ⟨E, E', pre', .move n, post'⟩)
    (hm : (∃ M, m = .three M) ∨ ∃ M, m = .mirrorThree M)
    (hn : (∃ M, n = .three M) ∨ ∃ M, n = .mirrorThree M) (V : X.Drawing L)
    (hc : X.IsLeftColouring c) :
    n.HasReversedFootprint m (Relabelling.between pre pre')
      (Relabelling.betweenSources post post') := by
  obtain ⟨S⟩ := exists_slide hm
  obtain ⟨T⟩ := exists_slide hn
  let I : E.Relabelling X := Relabelling.between (identityRelabelling X) pre'
  refine S.hasReversedFootprint T (V.pullback I).toVisits.isProjectionOf (hc.comp_point I) _ _
    (fun a => ?_) fun k => ?_
  · obtain ⟨a, rfl⟩ := pre'.crossing.surjective a
    have := congrFun (congrFun (congrArg StepRel.crossing h) a)
      (post'.crossing (T.crossing (pre'.crossing a)))
    rw [DressedStep.stepRel_crossing_iff, DressedStep.stepRel_crossing_iff] at this
    obtain ⟨b, hb, e⟩ := this.mpr ⟨_, (T.stepRel_crossing _ _).2 rfl, rfl⟩
    rw [Relabelling.crossing_between, (S.stepRel_crossing _ _).1 hb]
    refine congrArg S.crossing (post.crossing.injective ?_)
    rw [Relabelling.crossing_betweenSources, e]
  · obtain ⟨k, rfl⟩ := pre'.circle.surjective k
    have := congrFun (congrFun (congrArg StepRel.circle h) k)
      (post'.circle (T.circle (pre'.circle k)))
    rw [DressedStep.stepRel_circle_iff, DressedStep.stepRel_circle_iff] at this
    obtain ⟨b, hb, e⟩ := this.mpr ⟨_, (T.stepRel_circle _ _).2 rfl, rfl⟩
    rw [Relabelling.circle_between, (S.stepRel_circle _ _).1 hb]
    refine congrArg S.circle (post.circle.injective ?_)
    rw [Relabelling.circle_betweenSources, e]

/-- An undone third move and a third move with the relations of one step have reversed
footprints. -/
theorem hasReversedFootprint_of_reading_unmove_three {m : ReidemeisterMove D D'}
    {n : ReidemeisterMove E' E} {pre : X.Relabelling D} {post : D'.Relabelling Y}
    {pre' : X.Relabelling E} {post' : E'.Relabelling Y}
    (h : DressedStep.stepRel ⟨D, D', pre, .move m, post⟩ =
      DressedStep.stepRel ⟨E, E', pre', .unmove n, post'⟩)
    (hm : (∃ M, m = .three M) ∨ ∃ M, m = .mirrorThree M)
    (hn : (∃ M, n = .three M) ∨ ∃ M, n = .mirrorThree M) (W : Y.Drawing L)
    (hd : Y.IsLeftColouring d) :
    n.HasReversedFootprint m (Relabelling.betweenSources post post')
      (Relabelling.between pre pre') := by
  obtain ⟨S⟩ := exists_slide hm
  obtain ⟨T⟩ := exists_slide hn
  refine S.hasReversedFootprint T (W.pullback post').toVisits.isProjectionOf (hd.comp_point post')
    _ _ (fun a => ?_) fun k => ?_
  · obtain ⟨b, hb⟩ := pre'.crossing.surjective (T.crossing a)
    have := congrFun (congrFun (congrArg StepRel.crossing h) b) (post'.crossing a)
    rw [DressedStep.stepRel_crossing_iff, DressedStep.stepRel_crossing_iff] at this
    obtain ⟨a', ha', e⟩ := this.mpr ⟨a, (T.stepRel_crossing _ _).2 hb, rfl⟩
    rw [← hb, Relabelling.crossing_between, ← (S.stepRel_crossing _ _).1 ha']
    exact post.crossing.injective (by rw [Relabelling.crossing_betweenSources, e])
  · obtain ⟨b, hb⟩ := pre'.circle.surjective (T.circle k)
    have := congrFun (congrFun (congrArg StepRel.circle h) b) (post'.circle k)
    rw [DressedStep.stepRel_circle_iff, DressedStep.stepRel_circle_iff] at this
    obtain ⟨a', ha', e⟩ := this.mpr ⟨k, (T.stepRel_circle _ _).2 hb, rfl⟩
    rw [← hb, Relabelling.circle_between, ← (S.stepRel_circle _ _).1 ha']
    exact post.circle.injective (by rw [Relabelling.circle_betweenSources, e])

end ReidemeisterMove

end Canon.LinkHomology

end
