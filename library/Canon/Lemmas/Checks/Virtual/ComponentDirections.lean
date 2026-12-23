/-
An orientation of a virtual link diagram is a direction for each of its components.
-/
import Canon.Diagram.Component
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Virtual.OrientedDiagram

/-!
# Oriented virtual link diagrams

A virtual link is oriented by choosing a direction for each component.  In the library an oriented
virtual link diagram carries a direction at every end of every arc, subject to rules at the arcs and
at the double points.  The two agree: the oriented diagrams on one picture correspond to the choices
of one of two directions for each component.

## Main result

* `Checks.ComponentDirections.exists_equiv`
-/

namespace Checks.ComponentDirections

open Diagram Virtual

/-- Two orientations of a code differ at one end of an arc exactly if they differ at all ends on its
component. -/
theorem xor_out_eq {P : PD} (o o' : P.Orientation) {d d' : P.Dart} (h : P.componentSetoid d d') :
    (o.out d ^^ o'.out d) = (o.out d' ^^ o'.out d') := by
  induction h with
  | rel d d' h =>
    rcases h with rfl | rfl
    · rw [o.out_edge, o'.out_edge, Bool.not_xor_not]
    · rw [o.out_opp, o'.out_opp, Bool.not_xor_not]
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- **A direction for each component.** The orientations with which a virtual link diagram `D` is an
oriented diagram correspond to the functions from the components to a set of two elements: two
orientations have the same value at a component exactly when they direct it in the same way. -/
theorem exists_equiv (D : LinkDiagram) :
    ∃ e : {X : OrientedDiagram // X.toLinkDiagram = D} ≃ (D.code.Component → Bool),
      ∀ o o' : D.code.Orientation,
        (∀ d, e ⟨⟨D, o⟩, rfl⟩ (D.code.componentOf d) = e ⟨⟨D, o'⟩, rfl⟩ (D.code.componentOf d) ↔
          o.out d = o'.out d) ∧
        ∀ k, e ⟨⟨D, o⟩, rfl⟩ (D.code.loopComponent k) = e ⟨⟨D, o'⟩, rfl⟩ (D.code.loopComponent k) ↔
          o.loopDir k = o'.loopDir k := by
  have hcard : 0 < Nat.card D.code.Orientation := by
    rw [PD.card_orientation]
    positivity
  obtain ⟨o₀⟩ := (Nat.card_pos_iff.1 hcard).1
  have hcancel : ∀ a b : Bool, ((a ^^ b) ^^ b) = a := by decide
  refine ⟨{
    toFun := fun X => Sum.elim
      (Quotient.lift (fun d => (X.2 ▸ X.1.orientation : D.code.Orientation).out d ^^ o₀.out d)
        fun _ _ h => xor_out_eq _ _ h)
      fun k => (X.2 ▸ X.1.orientation : D.code.Orientation).loopDir k ^^ o₀.loopDir k
    invFun := fun φ => ⟨⟨D, {
      out := fun d => φ (D.code.componentOf d) ^^ o₀.out d
      out_edge := fun d => by
        have h : D.code.componentOf (D.code.edge d) = D.code.componentOf d :=
          congrArg Sum.inl (Quotient.sound (.symm _ _ (.rel _ _ (Or.inl rfl))))
        rw [h, o₀.out_edge, Bool.xor_not]
      out_opp := fun d => by
        have h : D.code.componentOf (D.code.opp d) = D.code.componentOf d :=
          congrArg Sum.inl (Quotient.sound (.symm _ _ (.rel _ _ (Or.inr rfl))))
        rw [h, o₀.out_opp, Bool.xor_not]
      loopDir := fun k => φ (D.code.loopComponent k) ^^ o₀.loopDir k }⟩, rfl⟩
    left_inv := ?_
    right_inv := ?_ }, fun o o' => ⟨fun d => ?_, fun k => ?_⟩⟩
  · rintro ⟨⟨D', o⟩, rfl⟩
    refine Subtype.ext (congrArg (OrientedDiagram.mk D') ?_)
    obtain ⟨out, _, _, loopDir⟩ := o
    congr 1
    · funext d
      exact hcancel _ _
    · funext k
      exact hcancel _ _
  · intro φ
    funext c
    rcases c with c | k
    · induction c using Quotient.inductionOn with
      | h d => exact hcancel _ _
    · exact hcancel _ _
  · exact Bool.xor_left_inj
  · exact Bool.xor_left_inj

end Checks.ComponentDirections
