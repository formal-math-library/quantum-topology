import Canon.HigherFusion.Condensation.Proofs.Existence.ExtendThroughFamily
import Canon.HigherFusion.Condensation.Proofs.Existence.ReplacementFamily
import Canon.HigherFusion.Condensation.Proofs.Restriction.StrictExtension
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# Enlargements of targets

A monomorphism from a full subobject of `T` into a complete, locally condensation complete target
extends to `T` after a fully faithful functor from the target into another one: the completion of
the nerve of the slices of the target and the replacements of the parts of the slices of `T`.
Strict extension follows from strict uniqueness.

## Main results

* `HigherFusion.Condensation.exists_enlargement`
* `HigherFusion.Condensation.strictExtension`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

open Canon (IsInjectivelyFibrant MultiSimplicialSpace)

variable {n : ℕ} (hU : ∀ m < n, RestrictionEquivalence.{u} m)

include hU

/-- **Extension after an enlargement of the target.** -/
theorem exists_enlargement {T D : NUpleSimplicialSpace.{u} (n + 1)}
    {S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1)))))}
    (hT : IsCompleteNFoldSegal T) (fT : IsInjectivelyFibrant T) (hD : IsCompleteNFoldSegal D)
    (fD : IsInjectivelyFibrant D) (lD : IsLocallyCondensationComplete D)
    (F : fullSub T S ⟶ D) [Mono F] :
    ∃ (Y : NUpleSimplicialSpace.{u} (n + 1)) (g : D ⟶ Y) (ψ : T ⟶ Y),
      IsCompleteNFoldSegal Y ∧ IsLocallyCondensationComplete Y ∧ IsFullyFaithful g ∧
        SSet.π₀.mk (coherentNat.ofNatTrans (fullSubι T S ≫ ψ)) =
          SSet.π₀.mk (coherentNat.ofNatTrans (F ≫ g)) := by
  obtain ⟨Q, η, hQ, hη, hw⟩ := exists_replacementFamily hU hT fT hD fD S F
  have hloc := isLocalFibration_withSlices hD fD lD hQ
  have hσ := isDwyerKanEquivalence_sliceNerveMap (n := n) (B := D) (y := fun x => x) fD hD.1
    fun z => ⟨z, isEquivalentObj_self D z⟩
  obtain ⟨Y, c, g, hcY, fY, lY, hg, e⟩ := exists_completion_withSlices hD fD
    (fun i => (hloc i).isRightFibration.isInjectiveFibration)
    (fun i => (hloc i).isNUpleSegal hD fD) hσ
    (fun _ j => (hloc j).isCompleteNFoldSegal_underlyingMaps hD fD)
    fun i j => (hloc j).isCondensationComplete_underlyingMaps hD fD hU
      ((hloc i).isInnerConstant hD fD)
  obtain ⟨ψ, hψ, -⟩ := exists_extendThroughFamily (F := F) (a := fun t => t) (η := η) hT fT
    hD fD (fun i => (hloc i).isRightFibration) hη (fun t j k => hw t _ (hloc j) k) hcY.2.1 fY c g e
  exact ⟨Y, g, ψ, hcY.2.1, lY, hg, hψ⟩

/-- **Strict extension**, from strict uniqueness and the restriction equivalences in fewer
directions. -/
theorem strictExtension (huniq : StrictUniqueness.{u} n) : StrictExtension.{u} n :=
  strictExtension_of_enlargement huniq fun _ _ _ hT fT hD fD lD _ F _ =>
    exists_enlargement hU hT fT hD fD lD F

end HigherFusion.Condensation
