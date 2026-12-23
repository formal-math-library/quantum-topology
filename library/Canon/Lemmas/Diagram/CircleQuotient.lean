import Canon.Diagram.Circle

/-!
# The circles of a state as classes of darts

`Canon.Diagram.Circle` names each circle of a state through a crossing by the first dart on it.
This file identifies the circles with the classes of darts under `Diagram.PD.circleSetoid`,
together with the components that meet no crossing.

* `Diagram.PD.circleEquivQuotient`: the identification.
* `Diagram.PD.circleEquivQuotient_dartCircle`: it sends the circle through a dart to the class of
  the dart.
-/

namespace Diagram

namespace PD

/-- The circles of a state are the classes of darts that lie on one circle, together with the
components that meet no crossing. -/
def circleEquivQuotient (D : PD) (s : D.State) :
    D.Circle s ≃ Quotient (D.circleSetoid s) ⊕ Fin D.loops :=
  Equiv.sumCongr
    { toFun := fun d => Quotient.mk (D.circleSetoid s) d.1
      invFun := Quotient.lift (fun d => ⟨D.circleRoot s d, D.isFirstOnCircle_circleRoot s d⟩)
        (fun _ _ h => Subtype.ext (D.circleRoot_eq_of_circleRel h))
      left_inv := fun d => Subtype.ext ((D.circleRoot_eq_self_iff s d.1).2 d.2)
      right_inv := fun q => Quotient.inductionOn q fun d =>
        Quotient.sound ((D.circleSetoid s).symm (D.circleRel_circleRoot s d)) }
    (Equiv.refl _)

/-- The identification of the circles of a state with classes of darts sends the circle through a
dart to the class of that dart. -/
theorem circleEquivQuotient_dartCircle (D : PD) (s : D.State) (d : D.Dart) :
    D.circleEquivQuotient s (D.dartCircle s d) = Sum.inl (Quotient.mk (D.circleSetoid s) d) :=
  congrArg Sum.inl (Quotient.sound ((D.circleSetoid s).symm (D.circleRel_circleRoot s d)))

end PD

end Diagram
