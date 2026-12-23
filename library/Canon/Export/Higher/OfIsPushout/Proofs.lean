import Canon.Bridge.Proofs.Export.Higher.KanQuillen
import Canon.Export.Higher.OfIsPushout.Statements

/-!
# Proof of the cobase change of trivial cofibrations
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- The cobase change of a trivial cofibration of simplicial sets is a weak equivalence.

Route: `Canon.IsWeakEquivalence.of_isPushout`, whose notion of weak equivalence is identified
with the one used here by `HigherCat.Bridge.isWeakEquivalence_iff`. -/
theorem isWeakEquivalence_of_isPushout_proved {A B C P : SSet.{u}} {f : A ⟶ C} {i : A ⟶ B}
    {g : C ⟶ P} {h : B ⟶ P} (sq : IsPushout f i g h) [Mono i]
    (hi : HigherCat.IsWeakEquivalence i) : HigherCat.IsWeakEquivalence g :=
  Higher.isWeakEquivalence_of_isPushout sq hi

end Export
