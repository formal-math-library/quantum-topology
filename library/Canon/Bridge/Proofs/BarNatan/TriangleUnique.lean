import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.MixedCrossingParity

/-!
# The triangle of a slide is determined by the slid code

Sliding a triangle turns the edges of a code into new edges on the same slots. Two triangles of one
drawn code with one slid code are equal: an edge that is reversed by the slide is a side, or lies
on a component with two crossings, or closes a figure of eight with two sides. Two components with
two crossings that meet once are impossible, and the other cases do not close up to a triangle.

## Main definitions

* `Canon.LinkDiagram.SlidTriangle`: a triangle whose slide gives the edges `F`.

## Main results

* `Canon.LinkDiagram.SlidTriangle.isSide_iff`: the sides are determined by the edges `F`.
-/

noncomputable section

namespace Canon.LinkDiagram

variable (D : LinkDiagram)

/-- A slot at an end of one of the sides that begin at the three slots. -/
def IsSideOf (z : Fin 3 → Fin D.numCrossings × Fin 4) (x : Fin D.numCrossings × Fin 4) : Prop :=
  ∃ k, x = z k ∨ x = D.edge (z k)

open scoped Classical in
/-- The move of the slots in the slide of the triangle whose sides begin at the three slots: on
each strand the two crossings change places. -/
def slideMove (z : Fin 3 → Fin D.numCrossings × Fin 4) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  if D.IsSideOf z x then D.opposite (D.edge x)
  else if D.IsSideOf z (D.opposite x) then D.edge (D.opposite x) else x

/-- A triangle of a code whose slide gives the edges `F` on the slots of the code. -/
structure SlidTriangle (F : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4) where
  /-- The slot at each corner at which the side to the next corner begins. -/
  leave : Fin 3 → Fin D.numCrossings × Fin 4
  /-- The turn at the corners. -/
  step : Fin 4
  /-- The turn is to a neighbouring slot. -/
  step_odd : step = 1 ∨ step = 3
  /-- The three corners differ. -/
  corner_injective : Function.Injective fun k => (leave k).1
  /-- The sides. -/
  edge_leave : ∀ k, D.edge (leave k) = ((leave (k + 1)).1, (leave (k + 1)).2 - step)
  /-- The slide gives `F`. -/
  slide : ∀ x, F x = D.slideMove leave (D.edge (D.slideMove leave x))

variable {D}

/-- The two slots of a strand at a crossing are each other's opposites. -/
theorem opposite_opposite (x : Fin D.numCrossings × Fin 4) :
    D.opposite (D.opposite x) = x :=
  D.opposite_involutive x

/-- Two visits on one slot's component. -/
theorem componentOf_eq_componentAt (x : Fin D.numCrossings × Fin 4) :
    D.componentOf x = D.componentAt (x.1, isUpper x) := by
  obtain ⟨c, s⟩ := x
  have h : ∀ (p : Bool) (s : Fin 4), let i := if (decide (s = 1 ∨ s = 3)) then
      (if p then (3 : Fin 4) else 1) else 0
      s = i ∨ s = i + 2 := by decide
  have hi : D.inSlot c (isUpper (c, s)) = if (decide (s = 1 ∨ s = 3)) then
      (if D.isPositive c then (3 : Fin 4) else 1) else 0 := by
    fin_cases s <;> simp [inSlot, isUpper]
  rw [componentAt]
  rcases h (D.isPositive c) s with e | e
  · show _ = D.componentOf (c, D.inSlot c (isUpper (c, s)))
    rw [hi]
    exact congrArg (fun s => D.componentOf (c, s)) e
  · show _ = D.componentOf (c, D.inSlot c (isUpper (c, s)))
    rw [hi, ← D.componentOf_opposite (c, if (decide (s = 1 ∨ s = 3)) then
      (if D.isPositive c then (3 : Fin 4) else 1) else 0)]
    exact congrArg (fun s => D.componentOf (c, s)) e

/-- A component with two crossings: the edge at the slot and the edge at its opposite join the
same two crossings straight through. -/
def IsTwoCrossing (z : Fin D.numCrossings × Fin 4) : Prop :=
  D.edge (D.opposite z) = D.opposite (D.edge z)

/-- The crossings of a component with two crossings. -/
theorem IsTwoCrossing.fst_eq {z : Fin D.numCrossings × Fin 4} (hz : IsTwoCrossing z)
    {x : Fin D.numCrossings × Fin 4} (hx : D.componentOf x = D.componentOf z) :
    x = z ∨ x = D.opposite z ∨ x = D.edge z ∨ x = D.opposite (D.edge z) := by
  let S : Set (Fin D.numCrossings × Fin 4) :=
    {x | x = z ∨ x = D.opposite z ∨ x = D.edge z ∨ x = D.opposite (D.edge z)}
  have he : ∀ x, x ∈ S → D.edge x ∈ S := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr hz))
    · exact .inl (D.edge_edge z)
    · exact .inr (.inl (by rw [← hz, D.edge_edge]))
  have ho : ∀ x, x ∈ S → D.opposite x ∈ S := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact .inr (.inl rfl)
    · exact .inl (opposite_opposite z)
    · exact .inr (.inr (.inr rfl))
    · exact .inr (.inr (.inl (opposite_opposite _)))
  have key : ∀ a b, generatedSetoid D.edge D.opposite a b → (a ∈ S ↔ b ∈ S) := by
    intro a b h
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact ⟨he a, fun h => by simpa [D.edge_edge] using he _ h⟩
      · exact ⟨ho a, fun h => by simpa [opposite_opposite] using ho _ h⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key x z (D.componentOf_eq_iff.1 hx)).2 (.inl rfl)

/-- **Two components with two crossings do not meet in one crossing.** -/
theorem IsTwoCrossing.false_of_meet {L : Link} (hD : D.IsProjectionOf L)
    {z z' : Fin D.numCrossings × Fin 4} (hz : IsTwoCrossing z) (hz' : IsTwoCrossing z')
    (hP : z'.1 = z.1) (hne : z' ≠ z) (hno : z' ≠ D.opposite z) (hQ : (D.edge z).1 ≠ z.1)
    (hR : (D.edge z').1 ≠ z.1) (hQR : (D.edge z).1 ≠ (D.edge z').1) : False := by
  have hfst : ∀ x, D.componentOf x = D.componentOf z → x.1 = z.1 ∨ x.1 = (D.edge z).1 :=
    fun x hx => by rcases hz.fst_eq hx with rfl | rfl | rfl | rfl <;>
      simp [UnorientedDiagram.opposite]
  have hfst' : ∀ x, D.componentOf x = D.componentOf z' → x.1 = z.1 ∨ x.1 = (D.edge z').1 :=
    fun x hx => by
      rcases hz'.fst_eq hx with rfl | rfl | rfl | rfl <;> simp [UnorientedDiagram.opposite, hP]
  have hcomp : D.componentOf z' ≠ D.componentOf z := fun h => by
    rcases hz.fst_eq h with e | e | e | e
    exacts [hne e, hno e, hQ (e ▸ hP), hQ (by rw [← hP, e]; rfl)]
  have hup : isUpper z' = !isUpper z := by
    obtain ⟨c, s⟩ := z
    obtain ⟨c', s'⟩ := z'
    obtain rfl : c' = c := hP
    have h : ∀ s s' : Fin 4, s' ≠ s → s' ≠ s + 2 →
        ![false, true, false, true] s' = ! ![false, true, false, true] s := by decide
    exact h s s' (fun e => hne (by rw [e])) fun e => hno (by rw [e]; rfl)
  have hat : D.componentAt (z.1, isUpper z) = D.componentOf z :=
    (componentOf_eq_componentAt z).symm
  have hat' : D.componentAt (z.1, !isUpper z) = D.componentOf z' := by
    rw [← hup, ← hP]
    exact (componentOf_eq_componentAt z').symm
  have honly : ∀ c b, D.componentAt (c, b) = D.componentOf z →
      D.componentAt (c, !b) = D.componentOf z' → c = z.1 ∧ b = isUpper z := by
    intro c b h h'
    have hc : c = z.1 := by
      rcases hfst (c, D.inSlot c b) h with e | e
      · exact e
      · rcases hfst' (c, D.inSlot c (!b)) h' with e' | e'
        · exact e'
        · exact absurd (e.symm.trans e') hQR
    refine ⟨hc, ?_⟩
    subst hc
    by_contra hb
    rw [show b = !isUpper z by cases b <;> cases h : isUpper z <;> simp_all, hat'] at h
    exact hcomp h
  have key := hD.card_over_eq (D.componentOf z) (D.componentOf z')
  cases hu : isUpper z
  · have h₁ : (Finset.univ.filter fun c => D.componentAt (c, true) = D.componentOf z ∧
        D.componentAt (c, false) = D.componentOf z') = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun c _ h => by
        simpa [hu] using (honly c true h.1 h.2).2
    have h₂ : (Finset.univ.filter fun c => D.componentAt (c, true) = D.componentOf z' ∧
        D.componentAt (c, false) = D.componentOf z) = {z.1} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => (honly c false h.2 h.1).1, ?_⟩
      rintro rfl
      rw [hu] at hat hat'
      exact ⟨hat', hat⟩
    rw [h₁, h₂] at key
    simp at key
  · have h₁ : (Finset.univ.filter fun c => D.componentAt (c, true) = D.componentOf z ∧
        D.componentAt (c, false) = D.componentOf z') = {z.1} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h => (honly c true h.1 h.2).1, ?_⟩
      rintro rfl
      rw [hu] at hat hat'
      exact ⟨hat, hat'⟩
    have h₂ : (Finset.univ.filter fun c => D.componentAt (c, true) = D.componentOf z' ∧
        D.componentAt (c, false) = D.componentOf z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun c _ h => by
        simpa [hu] using (honly c false h.2 h.1).2
    rw [h₁, h₂] at key
    simp at key

namespace IsLeftColouring

variable {c : LinkHomology.MarkedPoint D.toUnorientedDiagram → Bool} (hc : D.IsLeftColouring c)
include hc

/-- Neighbouring slots at a crossing, either way round. -/
theorem adjacent {i j : Fin D.numCrossings × Fin 4} (h : j.1 = i.1)
    (hj : j.2 = i.2 + 1 ∨ j.2 = i.2 + 3) :
    c (.inl j) = !((c (.inl i) ^^ D.isOutgoing i) ^^ D.isOutgoing j) := by
  rcases hj with e | e
  · obtain rfl : j = D.turn i := Prod.ext h e
    exact hc.turn i
  · have hi : i = D.turn j := Prod.ext h.symm (by
      show i.2 = j.2 + 1
      rw [e, add_assoc]
      simp)
    have := hc.turn j
    rw [← hi] at this
    rw [this]
    cases c (.inl j) <;> cases D.isOutgoing i <;> cases D.isOutgoing j <;> rfl

end IsLeftColouring

namespace SlidTriangle

/-- The three turns of a corner. -/
theorem fin_three (k : Fin 3) :
    k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 ∧ k + 2 + 1 = k ∧ k + 1 + 1 = k + 2 := by
  revert k
  decide

variable {F : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4} (T : D.SlidTriangle F)

/-- The slot is an end of a side. -/
abbrev IsSide (x : Fin D.numCrossings × Fin 4) : Prop := D.IsSideOf T.leave x

/-- The crossing is a corner. -/
def IsCorner (c : Fin D.numCrossings) : Prop := ∃ k, (T.leave k).1 = c

/-- The side begins at the slot. -/
def IsLeave (x : Fin D.numCrossings × Fin 4) : Prop := ∃ k, T.leave k = x

theorem isSide_edge {x : Fin D.numCrossings × Fin 4} (h : T.IsSide x) : T.IsSide (D.edge x) := by
  obtain ⟨k, rfl | rfl⟩ := h
  exacts [⟨k, .inr rfl⟩, ⟨k, .inl (D.edge_edge _)⟩]

theorem isSide_cases {x : Fin D.numCrossings × Fin 4} (h : T.IsSide x) :
    ∃ k, x = T.leave k ∨ x = ((T.leave k).1, (T.leave k).2 - T.step) := by
  obtain ⟨k, rfl | rfl⟩ := h
  exacts [⟨k, .inl rfl⟩, ⟨k + 1, .inr (T.edge_leave k)⟩]

theorem isSide_leave (k : Fin 3) : T.IsSide (T.leave k) := ⟨k, .inl rfl⟩

theorem isSide_enter (k : Fin 3) : T.IsSide ((T.leave k).1, (T.leave k).2 - T.step) := by
  refine ⟨k + 2, .inr ?_⟩
  rw [T.edge_leave, (fin_three k).2.2.2.1]

theorem not_isLeave_enter (k : Fin 3) :
    ¬T.IsLeave ((T.leave k).1, (T.leave k).2 - T.step) := by
  rintro ⟨l, hl⟩
  obtain rfl : l = k :=
    T.corner_injective (show (T.leave l).1 = (T.leave k).1 by rw [hl])
  have h : ∀ s e : Fin 4, (e = 1 ∨ e = 3) → s ≠ s - e := by decide
  exact h _ _ T.step_odd (congrArg Prod.snd hl)

theorem isCorner {x : Fin D.numCrossings × Fin 4} (h : T.IsSide x) : T.IsCorner x.1 := by
  obtain ⟨k, rfl | rfl⟩ := T.isSide_cases h <;> exact ⟨k, rfl⟩

/-- Two sides at one corner: one begins there and the other turns by the step. -/
theorem two_sides {i j : Fin D.numCrossings × Fin 4} (hi : T.IsSide i) (hj : T.IsSide j)
    (h : j.1 = i.1) (hne : j ≠ i) :
    (T.IsLeave i ∧ ¬T.IsLeave j ∧ j.2 = i.2 - T.step) ∨
      (T.IsLeave j ∧ ¬T.IsLeave i ∧ i.2 = j.2 - T.step) := by
  obtain ⟨k, hk⟩ := T.isSide_cases hi
  obtain ⟨l, hl⟩ := T.isSide_cases hj
  obtain rfl : l = k := T.corner_injective (by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> exact h)
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
  · exact absurd rfl hne
  · exact .inl ⟨⟨_, rfl⟩, T.not_isLeave_enter _, rfl⟩
  · exact .inr ⟨⟨_, rfl⟩, T.not_isLeave_enter _, rfl⟩
  · exact absurd rfl hne

theorem not_isSide_opposite {x : Fin D.numCrossings × Fin 4} (h : T.IsSide x) :
    ¬T.IsSide (D.opposite x) := fun h' => by
  have hd : ∀ s e : Fin 4, (e = 1 ∨ e = 3) → s + 2 ≠ s ∧ s + 2 ≠ s - e ∧ s ≠ s + 2 - e := by
    decide
  obtain ⟨h₁, h₂, h₃⟩ := hd x.2 T.step T.step_odd
  rcases T.two_sides h h' rfl (fun e => h₁ (congrArg Prod.snd e)) with ⟨-, -, e⟩ | ⟨-, -, e⟩
  exacts [h₂ e, h₃ e]

theorem isSide_or_opposite {x : Fin D.numCrossings × Fin 4} (h : T.IsCorner x.1) :
    T.IsSide x ∨ T.IsSide (D.opposite x) := by
  obtain ⟨k, hk⟩ := h
  have hd : ∀ s v e : Fin 4, (e = 1 ∨ e = 3) →
      v = s ∨ v = s - e ∨ v + 2 = s ∨ v + 2 = s - e := by decide
  rcases hd (T.leave k).2 x.2 T.step T.step_odd with e | e | e | e
  · exact .inl ((Prod.ext hk.symm e : x = T.leave k) ▸ T.isSide_leave k)
  · exact .inl ((Prod.ext hk.symm e : x = ((T.leave k).1, (T.leave k).2 - T.step)) ▸
      T.isSide_enter k)
  · exact .inr ((Prod.ext hk.symm e : D.opposite x = T.leave k) ▸ T.isSide_leave k)
  · exact .inr ((Prod.ext hk.symm e :
      D.opposite x = ((T.leave k).1, (T.leave k).2 - T.step)) ▸ T.isSide_enter k)

theorem edge_fst_ne {x : Fin D.numCrossings × Fin 4} (h : T.IsSide x) : (D.edge x).1 ≠ x.1 := by
  have key : ∀ k, (D.edge (T.leave k)).1 ≠ (T.leave k).1 := fun k e => by
    rw [T.edge_leave] at e
    exact (fin_three k).1 (T.corner_injective e)
  obtain ⟨k, rfl | rfl⟩ := h
  exacts [key k, fun e => key k (by rw [D.edge_edge] at e; exact e.symm)]

/-- The sides at one corner lead to different corners. -/
theorem eq_of_edge_fst_eq {i j : Fin D.numCrossings × Fin 4} (hi : T.IsSide i) (hj : T.IsSide j)
    (h : j.1 = i.1) (he : (D.edge j).1 = (D.edge i).1) : j = i := by
  by_contra hne
  have key : ∀ i j, j.1 = i.1 → T.IsSide i → T.IsSide j → T.IsLeave i → ¬T.IsLeave j →
      (D.edge j).1 ≠ (D.edge i).1 := by
    rintro i j h - hj ⟨k, rfl⟩ hjl he
    obtain ⟨l, rfl | rfl⟩ := hj
    · exact hjl ⟨l, rfl⟩
    rw [D.edge_edge, T.edge_leave] at he
    rw [T.edge_leave] at h
    have h₁ := T.corner_injective h
    have h₂ := T.corner_injective he
    exact (fin_three k).2.1 (by rw [← (fin_three k).2.2.2.2, ← h₂, h₁])
  rcases T.two_sides hi hj h hne with ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩
  exacts [key i j h hi hj h₁ h₂ he, key j i h.symm hj hi h₁ h₂ he.symm]

/-- Two corners leave one third corner. -/
theorem eq_third {a b p q : Fin D.numCrossings} (ha : T.IsCorner a) (hb : T.IsCorner b)
    (hp : T.IsCorner p) (hq : T.IsCorner q) (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (hqa : q ≠ a) (hqb : q ≠ b) : p = q := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨l, rfl⟩ := hq
  have h : ∀ i j k l : Fin 3, i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → k = l := by decide
  exact congrArg (fun k => (T.leave k).1) (h i j k l
    (fun e => hab (by rw [e])) (fun e => hpa (by rw [e])) (fun e => hpb (by rw [e]))
    (fun e => hqa (by rw [e])) fun e => hqb (by rw [e]))

theorem move_side {x : Fin D.numCrossings × Fin 4} (h : T.IsSide x) :
    D.slideMove T.leave x = D.opposite (D.edge x) := if_pos h

theorem move_opposite_side {x : Fin D.numCrossings × Fin 4} (h : T.IsSide (D.opposite x)) :
    D.slideMove T.leave x = D.edge (D.opposite x) := by
  rw [slideMove, if_neg fun h' => T.not_isSide_opposite h' h, if_pos h]

theorem move_of_not {x : Fin D.numCrossings × Fin 4} (h : ¬T.IsCorner x.1) :
    D.slideMove T.leave x = x := by
  rw [slideMove, if_neg fun h' => h (T.isCorner h'),
    if_neg fun h' : T.IsSide (D.opposite x) => h (T.isCorner h' :)]

theorem move_move (x : Fin D.numCrossings × Fin 4) :
    D.slideMove T.leave (D.slideMove T.leave x) = x := by
  by_cases h : T.IsCorner x.1
  · rcases T.isSide_or_opposite h with hs | hs
    · rw [T.move_side hs, T.move_opposite_side (by
        rw [opposite_opposite]; exact T.isSide_edge hs), opposite_opposite, D.edge_edge]
    · rw [T.move_opposite_side hs, T.move_side (T.isSide_edge hs), D.edge_edge, opposite_opposite]
  · rw [T.move_of_not h, T.move_of_not h]

include T in
/-- The slid edges pair the slots. -/
theorem slid_slid (x : Fin D.numCrossings × Fin 4) : F (F x) = x := by
  simp only [T.slide, T.move_move, D.edge_edge]

/-- The edge at the slot is reversed by the slide. -/
def IsReversed (F : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4)
    (z : Fin D.numCrossings × Fin 4) : Prop :=
  F (D.opposite z) = D.opposite (D.edge z)

include T in
theorem isReversed_edge {z : Fin D.numCrossings × Fin 4} (h : IsReversed F z) :
    IsReversed F (D.edge z) := by
  rw [IsReversed, D.edge_edge, ← h, T.slid_slid]

/-- A side is reversed. -/
theorem isReversed_of_isSide {z : Fin D.numCrossings × Fin 4} (h : T.IsSide z) :
    IsReversed F z := by
  rw [IsReversed, T.slide, T.move_opposite_side (x := D.opposite z) (by rwa [opposite_opposite]),
    opposite_opposite,
    D.edge_edge, T.move_side h]

/-- The edge closes two sides to a figure of eight. -/
structure IsEight (z : Fin D.numCrossings × Fin 4) : Prop where
  near : T.IsSide (D.opposite z)
  far : T.IsSide (D.opposite (D.edge z))
  meet : (D.edge (D.opposite z)).1 = (D.edge (D.opposite (D.edge z))).1
  loop : D.edge (D.opposite (D.edge (D.opposite z))) =
    D.opposite (D.edge (D.opposite (D.edge z)))

variable {c : LinkHomology.MarkedPoint D.toUnorientedDiagram → Bool}

/-- **The edges reversed by a slide.** -/
theorem cases_of_isReversed (hc : D.IsLeftColouring c) {z : Fin D.numCrossings × Fin 4}
    (hloop : (D.edge z).1 ≠ z.1) (h : IsReversed F z) :
    T.IsSide z ∨ IsTwoCrossing z ∨ T.IsEight z := by
  have mixed : ∀ z, IsReversed F z → T.IsSide (D.opposite z) →
      ¬T.IsCorner (D.edge z).1 → False := fun z h hi hw => by
    rw [IsReversed, T.slide, T.move_side hi] at h
    have hg : D.edge (D.opposite (D.edge (D.opposite z))) = D.opposite (D.edge z) := by
      have := congrArg (D.slideMove T.leave) h
      rwa [T.move_move, T.move_of_not (x := D.opposite (D.edge z)) hw] at this
    have h₁ := congrArg (fun x => c (.inl x)) hg
    simp only [hc.edge, hc.opposite] at h₁
    revert h₁
    cases c (.inl z) <;> simp
  by_cases hs : T.IsSide z
  · exact .inl hs
  by_cases hz : T.IsCorner z.1
  · have hi := (T.isSide_or_opposite hz).resolve_left hs
    by_cases hw : T.IsCorner (D.edge z).1
    · have hj := (T.isSide_or_opposite hw).resolve_left fun h' =>
        hs (D.edge_edge z ▸ T.isSide_edge h')
      rw [IsReversed, T.slide, T.move_side hi] at h
      have hg : D.edge (D.opposite (D.edge (D.opposite z))) =
          D.opposite (D.edge (D.opposite (D.edge z))) := by
        have := congrArg (D.slideMove T.leave) h
        rwa [T.move_move, T.move_side hj] at this
      by_cases he : D.edge (D.opposite z) = D.opposite (D.edge z)
      · exact .inr (.inl he)
      refine .inr (.inr ⟨hi, hj, ?_, hg⟩)
      have hcol := congrArg (fun x => c (.inl x)) hg
      have hadj : ∀ {i j}, T.IsSide i → T.IsSide j → j.1 = i.1 → j ≠ i →
          c (.inl j) = !((c (.inl i) ^^ D.isOutgoing i) ^^ D.isOutgoing j) := fun hi hj h hne => by
        refine hc.adjacent h ?_
        have hd : ∀ i j e : Fin 4, (e = 1 ∨ e = 3) → (j = i - e ∨ i = j - e) →
            j = i + 1 ∨ j = i + 3 := by decide
        exact hd _ _ _ T.step_odd ((T.two_sides hi hj h hne).imp (·.2.2) (·.2.2))
      by_cases hp : (D.edge (D.opposite z)).1 = (D.edge z).1
      · exfalso
        have := hadj (T.isSide_edge hi) hj hp.symm fun e => he e.symm
        simp only [hc.edge, hc.opposite, D.isOutgoing_edge, D.isOutgoing_opposite] at this hcol
        revert this hcol
        cases c (.inl z) <;> cases D.isOutgoing z <;> simp
      by_cases hq : (D.edge (D.opposite (D.edge z))).1 = z.1
      · exfalso
        have := hadj (T.isSide_edge hj) hi hq.symm fun e => he (by rw [e, D.edge_edge])
        simp only [hc.edge, hc.opposite, D.isOutgoing_edge, D.isOutgoing_opposite] at this hcol
        revert this hcol
        cases c (.inl z) <;> cases D.isOutgoing z <;> simp
      exact T.eq_third hz hw (T.isCorner (T.isSide_edge hi)) (T.isCorner (T.isSide_edge hj))
        hloop.symm (fun e => T.edge_fst_ne hi e) hp hq (fun e => T.edge_fst_ne hj e)
    · exact (mixed z h hi hw).elim
  · by_cases hw : T.IsCorner (D.edge z).1
    · refine (mixed (D.edge z) (T.isReversed_edge h) ?_ (by rwa [D.edge_edge])).elim
      exact (T.isSide_or_opposite hw).resolve_left fun h' =>
        hs (D.edge_edge z ▸ T.isSide_edge h')
    · rw [IsReversed, T.slide, T.move_of_not (x := D.opposite z) hz] at h
      have := congrArg (D.slideMove T.leave) h
      rw [T.move_move, T.move_of_not (x := D.opposite (D.edge z)) hw] at this
      exact .inr (.inl this)

/-- A figure of eight does not close to a triangle. -/
theorem IsEight.false_of_corner (hc : D.IsLeftColouring c) {z z' : Fin D.numCrossings × Fin 4}
    (hz : T.IsEight z) (hloop : (D.edge z).1 ≠ z.1) (h : z'.1 = z.1) (hne : z' ≠ z)
    (hno : z' ≠ D.opposite z) (hrev : IsReversed F z') (hloop' : (D.edge z').1 ≠ z.1)
    (hfar : (D.edge z').1 ≠ (D.edge z).1) (hT : T.IsCorner (D.edge z').1) : False := by
  obtain ⟨hi, hj, hmeet, -⟩ := hz
  have ha : T.IsCorner z.1 := (T.isCorner hi :)
  have hb : T.IsCorner (D.edge z).1 := (T.isCorner hj :)
  have hp : T.IsCorner (D.edge (D.opposite z)).1 := T.isCorner (T.isSide_edge hi)
  have hpa : (D.edge (D.opposite z)).1 ≠ z.1 := T.edge_fst_ne hi
  have hpb : (D.edge (D.opposite z)).1 ≠ (D.edge z).1 := by
    rw [hmeet]
    exact T.edge_fst_ne hj
  have hr : (D.edge z').1 = (D.edge (D.opposite z)).1 :=
    T.eq_third ha hb hT hp hloop.symm hloop' hfar hpa hpb
  have partner : ∀ s, T.IsSide s → s.1 = z.1 → s ≠ D.opposite z →
      (D.edge s).1 = (D.edge z).1 := fun s hs h' hne' => by
    refine T.eq_third ha hp (T.isCorner (T.isSide_edge hs)) hb hpa.symm ?_ ?_ hloop hpb.symm
    · rw [← h']
      exact T.edge_fst_ne hs
    · exact fun e => hne' (T.eq_of_edge_fst_eq hi hs h' e)
  rcases T.cases_of_isReversed hc (by rwa [h]) hrev with hs | hs | ⟨hi', hj', hmeet', hloop''⟩
  · exact hfar (partner z' hs h hno)
  · have hi' : T.IsSide (D.opposite z') := (T.isSide_or_opposite (h ▸ ha)).resolve_left
      fun hs' => hfar (partner z' hs' h hno)
    refine hfar ((congrArg Prod.fst hs).symm.trans (partner _ hi' h fun e => hne ?_))
    have := congrArg D.opposite e
    rwa [opposite_opposite, opposite_opposite] at this
  · have hb' : (D.edge (D.opposite z')).1 = (D.edge z).1 := partner _ hi' h fun e => hne (by
      have := congrArg D.opposite e
      rwa [opposite_opposite, opposite_opposite] at this)
    have e : D.opposite (D.edge z') = D.edge (D.opposite (D.edge z)) := by
      refine T.eq_of_edge_fst_eq (T.isSide_edge hj) hj' ?_ ?_
      · exact hr.trans hmeet
      · rw [D.edge_edge]
        exact hmeet'.symm.trans hb'
    rw [e, D.edge_edge, opposite_opposite] at hloop''
    have := D.edge_injective hloop''
    exact hloop (hb'.symm.trans (congrArg Prod.fst this :))

variable (T' : D.SlidTriangle F)

/-- The sides of a second triangle with the same slid edges are sides. -/
theorem isSide_of_isSide {L : Link} (hD : D.IsProjectionOf L) (hc : D.IsLeftColouring c)
    {x : Fin D.numCrossings × Fin 4} (hx : T'.IsSide x) : T.IsSide x := by
  let y : Fin 3 → Fin D.numCrossings × Fin 4 := T'.leave
  let a : Fin 3 → Fin D.numCrossings × Fin 4 := fun k => ((y k).1, (y k).2 - T'.step)
  have hya : ∀ k, D.edge (y k) = a (k + 1) := T'.edge_leave
  have hay : ∀ k, D.edge (a k) = y (k + 2) := fun k => by
    rw [show a k = a (k + 2 + 1) by rw [(fin_three k).2.2.2.1], ← hya, D.edge_edge]
  have hd : ∀ s e : Fin 4, (e = 1 ∨ e = 3) → s - e ≠ s ∧ s - e ≠ s + 2 ∧ s ≠ s - e + 2 := by
    decide
  have hne : ∀ k, a k ≠ y k ∧ a k ≠ D.opposite (y k) ∧ y k ≠ D.opposite (a k) := fun k => by
    obtain ⟨h₁, h₂, h₃⟩ := hd (y k).2 T'.step T'.step_odd
    exact ⟨fun e => h₁ (congrArg Prod.snd e), fun e => h₂ (congrArg Prod.snd e),
      fun e => h₃ (congrArg Prod.snd e)⟩
  have hrev : ∀ k, IsReversed F (y k) ∧ IsReversed F (a k) := fun k =>
    ⟨T'.isReversed_of_isSide (T'.isSide_leave k), T'.isReversed_of_isSide (T'.isSide_enter k)⟩
  have hinj := T'.corner_injective
  have hfar : ∀ k, (D.edge (y k)).1 ≠ (y k).1 ∧ (D.edge (a k)).1 ≠ (y k).1 ∧
      (D.edge (y k)).1 ≠ (D.edge (a k)).1 := fun k => by
    rw [hya, hay]
    exact ⟨fun e => (fin_three k).1 (hinj e), fun e => (fin_three k).2.1 (hinj e),
      fun e => (fin_three k).2.2.1 (hinj e)⟩
  have htwo : ∀ k, IsTwoCrossing (y k) → IsTwoCrossing (a k) → False := fun k h₁ h₂ =>
    h₁.false_of_meet hD h₂ rfl (hne k).1 (hne k).2.1 (hfar k).1 (hfar k).2.1 (hfar k).2.2
  have hcorner : ∀ k, T.IsCorner (y k).1 := fun k => by
    by_contra hk
    have h₁ : IsTwoCrossing (y k) := by
      rcases T.cases_of_isReversed hc (hfar k).1 (hrev k).1 with h | h | h
      exacts [absurd (T.isCorner h) hk, h, absurd (T.isCorner h.near :) hk]
    have h₂ : IsTwoCrossing (a k) := by
      rcases T.cases_of_isReversed hc (hfar k).2.1 (hrev k).2 with h | h | h
      exacts [absurd (T.isCorner h :) hk, h, absurd (T.isCorner h.near :) hk]
    exact htwo k h₁ h₂
  have hkind : ∀ k, T.IsSide (y k) ∨ IsTwoCrossing (y k) := fun k => by
    rcases T.cases_of_isReversed hc (hfar k).1 (hrev k).1 with h | h | h
    · exact .inl h
    · exact .inr h
    · refine (h.false_of_corner T hc (z' := a k) (hfar k).1 rfl (hne k).1 (hne k).2.1 (hrev k).2
        (hfar k).2.1
        (hfar k).2.2.symm ?_).elim
      rw [hay]
      exact hcorner _
  have hflip : ∀ k, IsTwoCrossing (y k) → IsTwoCrossing (a (k + 1)) := fun k h => by
    rw [IsTwoCrossing, ← hya, D.edge_edge, ← h, D.edge_edge]
  have hall : ∀ k, T.IsSide (y k) := fun k => by
    by_contra hk
    have hk2 := (hkind k).resolve_left hk
    have hside : T.IsSide (y (k + 1)) := (hkind (k + 1)).resolve_right fun h =>
      htwo (k + 1) h (hflip k hk2)
    have hside' : T.IsSide (y (k + 2)) := (hkind (k + 2)).resolve_right fun h => by
      have := hflip (k + 2) h
      rw [(fin_three k).2.2.2.1] at this
      exact htwo k hk2 this
    have hm : T.IsSide (D.opposite (a (k + 1))) := by
      rw [← hya, ← hk2]
      exact T.isSide_edge ((T.isSide_or_opposite (hcorner k)).resolve_left hk)
    have hs : T.IsSide (a (k + 2)) := by
      rw [← (fin_three k).2.2.2.2, ← hya]
      exact T.isSide_edge hside
    have key : T.IsLeave (y (k + 1)) → T.IsLeave (a (k + 2)) → False := by
      rintro ⟨l, hl⟩ h'
      have : a (k + 2) = ((T.leave (l + 1)).1, (T.leave (l + 1)).2 - T.step) := by
        rw [← T.edge_leave, hl, ← (fin_three k).2.2.2.2]
        exact (hya _).symm
      exact T.not_isLeave_enter _ (this ▸ h')
    have key' : ¬T.IsLeave (y (k + 1)) → ¬T.IsLeave (a (k + 2)) → False := by
      intro h₁ h₂
      obtain ⟨l, hl | hl⟩ := hside
      · exact h₁ ⟨l, hl.symm⟩
      · refine h₂ ⟨l, ?_⟩
        rw [← (fin_three k).2.2.2.2, ← hya, hl, D.edge_edge]
    have hd' : ∀ p q e e' : Fin 4, (e = 1 ∨ e = 3) → (e' = 1 ∨ e' = 3) →
        (p - e' + 2 = p - e → q - e' = q - e → False) ∧
        (p = p - e' + 2 - e → q = q - e' - e → False) := by decide
    have hne' : D.opposite (a (k + 1)) ≠ y (k + 1) := fun e => (hne (k + 1)).2.2 e.symm
    rcases T.two_sides hside hm rfl hne', T.two_sides hside' hs rfl (hne (k + 2)).1 with
      ⟨⟨h₁, -, e₁⟩ | ⟨-, h₁, e₁⟩, ⟨-, h₂, e₂⟩ | ⟨h₂, -, e₂⟩⟩
    · exact (hd' (y (k + 1)).2 (y (k + 2)).2 T.step T'.step T.step_odd T'.step_odd).1 e₁ e₂
    · exact key h₁ h₂
    · exact key' h₁ h₂
    · exact (hd' (y (k + 1)).2 (y (k + 2)).2 T.step T'.step T.step_odd T'.step_odd).2 e₁ e₂
  obtain ⟨k, rfl | rfl⟩ := hx
  exacts [hall k, T.isSide_edge (hall k)]

/-- **A triangle is determined by the code that its slide gives.** -/
theorem isSide_iff {L : Link} (hD : D.IsProjectionOf L) (hc : D.IsLeftColouring c)
    {x : Fin D.numCrossings × Fin 4} : T'.IsSide x ↔ T.IsSide x :=
  ⟨T.isSide_of_isSide T' hD hc, T'.isSide_of_isSide T hD hc⟩

/-- So are its corners. -/
theorem isCorner_iff {L : Link} (hD : D.IsProjectionOf L) (hc : D.IsLeftColouring c)
    {d : Fin D.numCrossings} : T'.IsCorner d ↔ T.IsCorner d := by
  constructor
  · rintro ⟨k, rfl⟩
    exact T.isCorner ((T.isSide_iff T' hD hc).1 (T'.isSide_leave k))
  · rintro ⟨k, rfl⟩
    exact T'.isCorner ((T.isSide_iff T' hD hc).2 (T.isSide_leave k))

end SlidTriangle

end Canon.LinkDiagram
