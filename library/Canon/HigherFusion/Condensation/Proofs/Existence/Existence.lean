import Canon.HigherFusion.Condensation.Proofs.Existence.ExtendThroughFamily
import Canon.HigherFusion.Condensation.Proofs.Existence.MonoStep
import Canon.HigherFusion.Condensation.Proofs.Existence.ReplacementFamily
import Canon.HigherFusion.Condensation.Proofs.Existence.Step

/-!
# Steps which split monads

In a locally condensation complete base every monomorphic monad splits after the enlargement by
the family of replacements of the parts of slices of the walking condensation over the monads:
given the restriction equivalences in fewer directions, a splitting step exists.

## Main results

* `HigherFusion.Condensation.exists_splitting_step`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

open Canon (IsInjectivelyFibrant MultiSimplicialSpace)

variable {n : ℕ}

/-- **Splitting steps exist.** Given the restriction equivalences below `n`, every locally
condensation complete base has a fully faithful functor exhausted by condensates into another one
in which its monads split. -/
theorem exists_splitting_step (hU : ∀ m < n, RestrictionEquivalence.{u} m)
    (B : NUpleSimplicialSpace.{u} (n + 1)) (hB : IsCompleteNFoldSegal B)
    (fB : IsInjectivelyFibrant B) (lB : IsLocallyCondensationComplete B) :
    ∃ (B' : NUpleSimplicialSpace.{u} (n + 1)) (g : B ⟶ B'), IsCompleteNFoldSegal B' ∧
      IsInjectivelyFibrant B' ∧ IsLocallyCondensationComplete B' ∧ IsFullyFaithful g ∧
      CondensatesExhaust g ∧
      ∀ {R : NUpleSimplicialSpace.{u} (n + 1)} (i : condensationPresentation.{u} (n + 1) ⟶ R),
        IsFreeOn i → ∀ φ : (coherentNat (modelMonad i) B) _⦋0⦌,
          SplitsIn i ((coherentNat.postcomp _ g).app (op ⦋0⦌) φ) := by
  obtain ⟨R₀, i₀, hi₀, hR₀⟩ := exists_fibrantModel.{u} n
  refine exists_splitting_step_of_mono hi₀ hR₀ (fun B hB fB lB => ?_) B hB fB lB
  choose Q η hQ hη hηy using fun φ : {φ : modelMonad i₀ ⟶ B // Mono φ} =>
    exists_replacementFamily hU hi₀.1 hR₀ hB fB (monadComponent i₀) φ.1
  let P : MonadLabel i₀ B → Over (B : MultiSimplicialSpace.{u} (n + 1)) := fun i => Q i.1 i.2
  have hP := isLocalFibration_withSlices hB fB lB (Q := P) fun i => hQ i.1 i.2
  refine exists_monoStep_of_family hi₀ hB fB P (fun i => (hP i).1.1)
    (fun i => IsLocalFibration.isNUpleSegal hB fB (hP i))
    (isDwyerKanEquivalence_sliceNerveMap fB hB.1 fun z => ⟨z, IsEquivalentObj.refl _ _⟩)
    (fun i j => IsLocalFibration.isCompleteNFoldSegal_underlyingMaps hB fB (hP j))
    (fun i j => IsLocalFibration.isCondensationComplete_underlyingMaps hB fB hU
      (IsLocalFibration.isInnerConstant hB fB (hP i)) (hP j)) fun Y c g hc fY e φ hφ => ?_
  let φ₀ : fullSub R₀ (monadComponent i₀) ⟶ B := φ
  have : Mono φ₀ := hφ
  exact exists_extendThroughFamily φ₀ (Q := P) (a := fun t => (⟨φ, hφ⟩, t)) (η := η ⟨φ, hφ⟩)
    hi₀.1 hR₀ hB fB (fun i => (hP i).1) (hη ⟨φ, hφ⟩) (fun t j => hηy ⟨φ, hφ⟩ t _ (hP j))
    hc.2.1 fY c g e

end HigherFusion.Condensation
