import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.HigherCat.CoherentNat

/-!
# Completions of n-fold Segal spaces and coherent transformations out of them

Every n-fold Segal space has a completion, which can be taken injectively fibrant, and coherent
transformations into a complete n-fold Segal space do not see the difference between an n-fold
Segal space and its completion.

## Main results

* `HigherFusion.Condensation.exists_isCompletion`: completions exist.
* `HigherFusion.Condensation.exists_isCompletion_isInjectivelyFibrant`: fibrant ones exist.
* `HigherFusion.Condensation.isWeakEquivalence_precomp_of_isCompletion`: restriction along a
  completion is a weak equivalence of coherent transformations into complete spaces.
* `HigherFusion.Condensation.bijective_mapπ₀_precomp_of_isCompletion`: its effect on components.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- A complete n-fold Segal space stays one in the injective replacement. -/
theorem canon_isCompleteNFoldSegalSpace_replacement {D : NUpleSimplicialSpace.{u} n}
    (hD : IsCompleteNFoldSegal D) :
    Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace
        (Canon.InjectiveReplacement.obj D) ∧
      Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj D) := by
  have h := Bridge.canon_isCompleteNFoldSegalSpace hD
  have hf : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj D) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun k => h.isKan k
  exact ⟨h.of_levelwise (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit D)
    hf.kanComplex_obj, hf⟩

/-- **Completions exist.** An n-fold Segal space with Kan levels has a completion. -/
theorem exists_isCompletion_of_kan {X : NUpleSimplicialSpace.{u} n} (hX : IsNFoldSegal X)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) :
    ∃ (Y : NUpleSimplicialSpace.{u} n) (c : X ⟶ Y), IsCompletion c ∧
      Canon.IsInjectivelyFibrant Y := by
  have h := Bridge.canon_isNFoldSegalSpace hX kX
  obtain ⟨Y, η, hη⟩ := Canon.MultiSimplicialSpace.exists_isCompletion h
  let j := Canon.InjectiveReplacement.unit Y
  have hj := Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y
  have hf : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj Y) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun k => hη.isComplete.isKan k
  have hc := hη.isComplete.of_levelwise hj hf.kanComplex_obj
  refine ⟨_, η ≫ j, ⟨hX, Bridge.isCompleteNFoldSegal_of_canon hc,
    isDwyerKanEquivalence_of_universal ⟨h, hc, fun Z hZ hZ' => ?_⟩⟩, hf⟩
  rw [Canon.mapSpace.precomp_comp]
  exact (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hj hZ').comp
    (hη.universal Z hZ hZ')

/-- An n-fold Segal space with at least one direction has an injectively fibrant completion. -/
theorem exists_isCompletion_isInjectivelyFibrant {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) :
    ∃ (Y : NUpleSimplicialSpace.{u} (n + 1)) (c : X ⟶ Y), IsCompletion c ∧
      Canon.IsInjectivelyFibrant Y :=
  exists_isCompletion_of_kan hX (IsNFoldSegal.kanComplex_level hX)

/-- An n-fold Segal space with at least one direction has a completion. -/
theorem exists_isCompletion {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X) :
    ∃ (Y : NUpleSimplicialSpace.{u} (n + 1)) (c : X ⟶ Y), IsCompletion c :=
  let ⟨Y, c, hc, _⟩ := exists_isCompletion_isInjectivelyFibrant hX
  ⟨Y, c, hc⟩

/-- **Completions are universal.** Restriction along a completion is a weak equivalence of
coherent transformations into every complete n-fold Segal space. -/
theorem isWeakEquivalence_precomp_of_isCompletion {X Y D : NUpleSimplicialSpace.{u} (n + 1)}
    {c : X ⟶ Y} (hc : IsCompletion c) (hD : IsCompleteNFoldSegal D) :
    IsWeakEquivalence (coherentNat.precomp c D) := by
  obtain ⟨hR, hR'⟩ := canon_isCompleteNFoldSegalSpace_replacement hD
  rw [Bridge.precomp_eq]
  exact (isWeakEquivalence_of_isIso _).comp (((Bridge.isWeakEquivalence_iff _).1
    (Bridge.isWeakEquivalence_precomp_of_isCompletion_of_kan hc
      (IsNFoldSegal.kanComplex_level hc.1) (IsNFoldSegal.kanComplex_level hc.2.1.1) hR hR')).comp
    (isWeakEquivalence_of_isIso _))

/-- Restriction along a completion is a bijection on homotopy classes of coherent
transformations into every complete n-fold Segal space. -/
theorem bijective_mapπ₀_precomp_of_isCompletion {X Y D : NUpleSimplicialSpace.{u} (n + 1)}
    {c : X ⟶ Y} (hc : IsCompletion c) (hD : IsCompleteNFoldSegal D) :
    Function.Bijective (SSet.mapπ₀ (coherentNat.precomp c D)) :=
  (isWeakEquivalence_precomp_of_isCompletion hc hD).bijective_mapπ₀

end HigherFusion.Condensation
