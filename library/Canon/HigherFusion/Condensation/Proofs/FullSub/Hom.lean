import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.HigherFusion.Condensation.FullSubArrows

/-!
# Full subobjects are full

The inclusion of a full subobject induces isomorphisms of all spaces of arrows, so it is fully
faithful.

## Main results

* `HigherFusion.Condensation.isFullyFaithful_fullSubι`
-/

universe u

open CategoryTheory Opposite HigherCat

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The inclusion of a full subobject is fully faithful. -/
theorem isFullyFaithful_fullSubι (X : NUpleSimplicialSpace.{u} (n + 1))
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex (n + 1)))))) :
    IsFullyFaithful (fullSubι X S) := fun _ _ =>
  isDwyerKanEquivalence_of_isIso _

end HigherFusion.Condensation
