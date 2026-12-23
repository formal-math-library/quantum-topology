import Canon.CobordismSingularities.Proofs.Excision.BandLocality
import Canon.CobordismSingularities.Proofs.Excision.BandSplit
import Canon.CobordismSingularities.Proofs.Excision.Theorem

/-!
# The union of the allowed parts in the configurations with a band

The configurations with a band inside the lower set and those inside the set of one label include
locally in the linked narrow ones, and these, when the top strata have links, in all configurations
with bands.  So the union of the parts of the band is an equivalence into them for every target,
which is what excision without bands asks of the model with bands.

## Main results

* `CobordismSingularities.Excision.attached_le_bandSub`: the parts lie in the class.
* `CobordismSingularities.Excision.isEquivFor_attached_bandSub`: their union is an equivalence.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Excision

open Collar (attached)

variable {n k : ℕ} (X : SingularityShape n (k + 1))

/-- The parts of the band lie in the configurations with a band. -/
theorem attached_le_bandSub :
    attached (valueSetSub (D := bandType X) (bandLower X) (isOpen_bandLower X) (bandSub X))
        (fun x ↦ valueSetSub (D := bandType X) (bandUpper X x) (isOpen_bandUpper X x) (bandSub X)) ≤
      bandSub X :=
  (attached_valueSetSub_le (D := bandType X) (R := bandedLinkage X) (isOpen_bandLower X)
    (isOpen_bandUpper X)).trans (Sub.inter_le_right _ _)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **Excision with bands.** When the top strata have links, the union of the parts of the band is
an equivalence into the configurations with bands for every target. -/
theorem isEquivFor_attached_bandSub (hC : IsTarget C) (hk : k + 1 ≤ n)
    (hlink : ∀ x : X.Label (Fin.last k).succ, X.IsLink (Fin.last k) x) :
    IsEquivFor C (Sub.homOfLE (attached_le_bandSub X)) :=
  isEquivFor_attached_of_steps hC _ _ (isLocal_attached_bandSub_le X hk)
    (isLocal_linkedNarrowSub_bandSub X hk hlink)

end CobordismSingularities.Excision
