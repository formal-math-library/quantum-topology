import Canon.CobordismGeneral.Rotation.Proofs.Assembly
import Canon.CobordismGeneral.Rotation.Proofs.Detection
import Canon.CobordismGeneral.Rotation.Statements

/-!
# Rotating the framed point is seen by a field theory: proof

Some field theory with values in the sign Picard groupoid sends the point to an odd object.  In
its signs the full turn of the point becomes, through a kink that is cut in the middle and folded
onto a circle bounding a disc, the exchange of two odd objects, so it has the sign one.

## Main results

* `CobordismGeneral.exists_field_theory_valueOnObjects_fullTurnLoop_proved`: the theorem.
-/

open CategoryTheory HigherCat HigherBord

namespace CobordismGeneral

/-- **Rotating the framed point is seen by a field theory.**

Route: the page proves nothing about detection; it gets the action of the rotations from the
framed cobordism hypothesis and leaves the comparison with the Serre automorphism as an exercise.
Here the cobordism hypothesis (`HigherBord.cobordism_hypothesis_framed_proved`) gives a theory
into the sign Picard groupoid with an odd value at the point (`exists_theory_signNerveGamma`).
Departing from the page, the turn is computed without the Serre automorphism: it is the difference
of two bands of a circle which bounds a disc, and straightening a kink made of the two halves of
this circle turns it into the exchange of two odd objects
(`Rotation.val_fullTurnLoop_eq_one`), which is not trivial in that groupoid
(`Rotation.exists_isEmpty_compStruct_of_sign`). -/
theorem exists_field_theory_valueOnObjects_fullTurnLoop_proved (n : ℕ) :
    ∃ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2), IsSymmetricMonoidalComplete C ∧
      ∃ Z : (symmMonoidalFun (PBordFrGamma (n + 2) (n + 2)) C).Obj,
        ¬ SSet.Truncated.HomotopicL ((fullTurnLoop n).map (valueOnObjects Z)).toTruncated
          (SSet.Edge.id ((valueOnObjects Z).app _ (PBordFrGamma.point (n + 2)))).toTruncated :=
  let ⟨C, hC, Z, hZ⟩ :=
    Rotation.exists_isEmpty_compStruct_of_sign n fun R h => Rotation.val_fullTurnLoop_eq_one R h
  ⟨C, hC, Z, fun ⟨c⟩ => hZ.false (SSet.Edge.CompStruct.ofTruncated c)⟩

end CobordismGeneral
