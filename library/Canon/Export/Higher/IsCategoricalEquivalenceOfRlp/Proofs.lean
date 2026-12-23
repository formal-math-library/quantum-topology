import Canon.Export.Higher.IsCategoricalEquivalenceOfRlp.Statements
import Canon.Lemmas.Export.Higher.TrivialFibration

/-!
# Proof that trivial fibrations are categorical equivalences
-/

universe u

open CategoryTheory

namespace Export

/-- A map of simplicial sets lifting against all monomorphisms is a categorical equivalence.

Route: direct, departing from the older `SSet.isCategoricalEquivalence_of_rlp`, whose conclusion
is only sufficient for the criterion stated here.  A section exists by lifting from the empty
subobject; the composite back is joined to the identity on the nerve of the free isomorphism by
`Export.exists_interval_homotopy`, so `Export.nonempty_iso_hoFunctor_of_edge` makes restriction
along the section a quasi-inverse: `Export.isEquivalence_hoFunctor_pre_of_trivialFibrations`. -/
theorem isCategoricalEquivalence_of_rlp_proved {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : IsJoyalEquivalence p :=
  fun Q _ ↦ isEquivalence_hoFunctor_pre_of_trivialFibrations hp Q

end Export
