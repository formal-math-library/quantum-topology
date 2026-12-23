import Canon.HigherFusion.Condensation.Proofs.Restriction.Enlargement

/-!
# Strict extension

Maps from an exhausting full subobject into a condensation complete target extend once maps from
it into locally condensation complete targets extend after fully faithful enlargements of these.

## Main results

* `HigherFusion.Condensation.strictExtension_of_enlargement`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- **Strict extension from enlargements.** -/
theorem strictExtension_of_enlargement (huniq : StrictUniqueness.{u} n)
    (henl : ∀ (T D : NUpleSimplicialSpace.{u} (n + 1))
      (S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1)))))),
      IsCompleteNFoldSegal T → Canon.IsInjectivelyFibrant T → IsCompleteNFoldSegal D →
      Canon.IsInjectivelyFibrant D → IsLocallyCondensationComplete D →
      (∀ t : T.Obj, ∃ s : T.Obj, SSet.π₀.mk s ∈ S ∧ Condenses T s t) →
      ∀ F : fullSub T S ⟶ D, Mono F →
        ∃ (Y : NUpleSimplicialSpace.{u} (n + 1)) (g : D ⟶ Y) (ψ : T ⟶ Y),
          IsCompleteNFoldSegal Y ∧ IsLocallyCondensationComplete Y ∧ IsFullyFaithful g ∧
            SSet.π₀.mk (coherentNat.ofNatTrans (fullSubι T S ≫ ψ)) =
              SSet.π₀.mk (coherentNat.ofNatTrans (F ≫ g))) :
    StrictExtension.{u} n := by
  intro T D S hT fT hD fD cD hS F hF
  obtain ⟨Y, g, ψ, hY, lY, hg, e⟩ := henl T D S hT fT hD fD cD.1 hS F hF
  exact exists_extension_of_enlargement huniq hT fT hD fD cD hS hY lY hg e

end HigherFusion.Condensation
