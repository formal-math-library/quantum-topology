/-
Quandle colourings of oriented diagrams as functions on over-arcs.
-/
import Canon.Diagram.QuandleCocycle

/-!
# Quandle colourings as functions on over-arcs

An over-arc of a link diagram runs from one undercrossing to the next and passes over the crossings
in between. A colouring of an oriented diagram gives an element of the quandle `X` to each over-arc.
At a crossing whose over-arc has the colour `y`, the under-arc on its left has the colour `x * y`,
where `x` is that of the under-arc on its right (`IsColouring`). The colourings of
`Diagram.PD.QuandleColouring`, which are functions on the darts, are the same (`exists_equiv`).
-/

open Diagram Quandles

namespace Checks.Quandle

/-- The over-arcs of a diagram that meet a crossing: the classes of darts, with the two darts of an
edge and the two darts of an over strand at a crossing in one class. -/
def OverArc (D : PD) : Type :=
  Quot fun x y : D.Dart => y = D.edge x ∨ D.isOver x = true ∧ y = D.opp x

/-- A function on the over-arcs and on the components without crossings is a colouring by the
quandle `X`: at each crossing, with `d` the dart at which the over strand leaves, the colour of the
under-arc on its left, at the next dart counterclockwise, is that of the under-arc on its right
acted on by that of the over-arc. -/
def IsColouring {D : PD} (o : D.Orientation) {X : Type*} [Quandle X]
    (f : OverArc D ⊕ Fin D.loops → X) : Prop :=
  ∀ d, D.isOver d = true → o.out d = true →
    f (.inl (Quot.mk _ (D.rot d))) =
      f (.inl (Quot.mk _ d)) ◃ f (.inl (Quot.mk _ (D.opp (D.rot d))))

/-- The under dart on the right of the over strand that leaves at the dart `d`. -/
theorem rightUnderDart_eq {D : PD} (o : D.Orientation) {d : D.Dart} (hd : D.isOver d = true)
    (ho : o.out d = true) : D.rightUnderDart o d.1 = D.opp (D.rot d) := by
  obtain ⟨c, i⟩ := d
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have h : D.oddOver c = decide (i = 1 ∨ i = 3) :=
    (eq_of_beq ((D.isOver_eq c i).symm.trans hd)).symm
  unfold PD.rightUnderDart PD.rot PD.opp
  rw [h]
  obtain rfl | rfl | rfl | rfl := (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
  · simp [ho, (by decide : ¬((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3))]
    decide
  · simp [ho]
    decide
  · rw [h2, Bool.not_eq_true'] at ho
    simp [ho, (by decide : ¬((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3))]
    decide
  · rw [h3, Bool.not_eq_true'] at ho
    simp [ho]
    decide

/-- The over strand leaves each crossing at one of its darts. -/
theorem exists_isOver_out {D : PD} (o : D.Orientation) (c : D.Crossing) :
    ∃ d : D.Dart, d.1 = c ∧ D.isOver d = true ∧ o.out d = true := by
  have key : ∀ i : ZMod 4, D.isOver (c, i) = true → D.isOver (c, i + 2) = true →
      ∃ d : D.Dart, d.1 = c ∧ D.isOver d = true ∧ o.out d = true := fun i h h' => by
    cases ho : o.out (c, i)
    · exact ⟨D.opp (c, i), rfl, h', by rw [o.out_opp, ho]; rfl⟩
    · exact ⟨(c, i), rfl, h, ho⟩
  have h : ∀ i, D.isOver (c, i + 2) = D.isOver (c, i) := fun i => by
    rw [← one_add_one_eq_two, ← add_assoc, D.isOver_rot, D.isOver_rot, Bool.not_not]
  cases h0 : D.isOver (c, 0)
  · have h1 : D.isOver (c, 0 + 1) = true := by rw [D.isOver_rot, h0]; rfl
    exact key (0 + 1) h1 (by rw [h, h1])
  · exact key 0 h0 (by rw [h, h0])

/-- Crossing a strand twice leads back. -/
theorem opp_opp_rot {D : PD} (d : D.Dart) : D.opp (D.opp (D.rot d)) = D.rot d :=
  Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 1 + 2 + 2 = i + 1) d.2)

/-- The dart after the one on the right of the over strand. -/
theorem rot_opp_rot {D : PD} (d : D.Dart) : D.rot (D.opp (D.rot d)) = d :=
  Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 1 + 2 + 1 = i) d.2)

/-- **The definition on over-arcs.** Colourings of the darts are functions on the over-arcs and on
the components without crossings that obey the rule at each crossing. -/
theorem exists_equiv (D : PD) (o : D.Orientation) (X : Type*) [Quandle X] :
    ∃ e : D.QuandleColouring o X ≃ {f : OverArc D ⊕ Fin D.loops → X // IsColouring o f},
      ∀ C, (∀ d, (e C).1 (.inl (Quot.mk _ d)) = C.dart d) ∧ ∀ i, (e C).1 (.inr i) = C.loop i := by
  refine ⟨{
    toFun := fun C => ⟨Sum.elim (Quot.lift C.dart ?_) C.loop, fun d hd ho => ?_⟩
    invFun := fun f => {
      dart := fun d => f.1 (.inl (Quot.mk _ d))
      loop := fun i => f.1 (.inr i)
      dart_edge := fun d => congrArg (fun a => f.1 (.inl a)) (Quot.sound (.inl rfl)).symm
      dart_opp := fun d hd => congrArg (fun a => f.1 (.inl a)) (Quot.sound (.inr ⟨hd, rfl⟩)).symm
      dart_act := fun c => ?_ }
    left_inv := fun C => rfl
    right_inv := fun f => Subtype.ext (funext fun a => ?_) }, fun C => ⟨fun d => rfl, fun i => rfl⟩⟩
  · rintro a b (rfl | ⟨ha, rfl⟩)
    exacts [(C.dart_edge a).symm, (C.dart_opp a ha).symm]
  · have h := C.dart_act d.1
    rw [rightUnderDart_eq o hd ho, opp_opp_rot, rot_opp_rot] at h
    exact h
  · obtain ⟨d, rfl, hd, ho⟩ := exists_isOver_out o c
    rw [rightUnderDart_eq o hd ho, opp_opp_rot, rot_opp_rot]
    exact f.2 d hd ho
  · rcases a with d | i
    · induction d using Quot.ind
      rfl
    · rfl

end Checks.Quandle
