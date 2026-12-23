import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.FurtherProofs.CatC.Proofs.FibrantCompletion

/-!
# The universal property of the completion

A map `i : X ⟶ Y` from an n-fold Segal space to a complete one is a completion exactly when it is
universal among the maps to complete n-fold Segal spaces: restriction along `i` is a weak homotopy
equivalence from the space of maps `Y ⟶ Z` to the space of maps `X ⟶ Z` for every complete `Z`.
Every n-fold Segal space has a completion.

## Main results

* `Checks.HigherCatDuals.isCompletion_iff_universal`
* `Checks.HigherCatDuals.exists_isCompletion`
-/

universe u

open CategoryTheory HigherCat HigherCat.Bridge
open Canon (mapSpace)

namespace Checks.HigherCatDuals

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}

/-- Conjugation by isomorphisms keeps weak homotopy equivalences. -/
theorem isWeakEquivalence_conj_iff {A B C D : SSet.{u}} (a : A ≅ B) (m : B ⟶ C) (b : D ≅ C)
    {f : A ⟶ D} (hf : f = a.hom ≫ m ≫ b.inv) :
    Canon.IsWeakEquivalence f ↔ Canon.IsWeakEquivalence m := by
  rw [hf]
  exact (Canon.IsWeakEquivalence.comp_iff_right (.of_isIso a.hom)).trans
    (Canon.IsWeakEquivalence.comp_iff_left (.of_isIso b.inv))

/-- Restriction of coherent transformations along `i` into `Z` is a weak homotopy equivalence
exactly when restriction of strict ones into the injectively fibrant replacement of `Z` is. -/
theorem isWeakEquivalence_precomp_iff (i : X ⟶ Y) (Z : NUpleSimplicialSpace.{u} n) :
    IsWeakEquivalence (coherentNat.precomp i Z) ↔
      Canon.IsWeakEquivalence (mapSpace.precomp i (Canon.InjectiveReplacement.obj Z)) :=
  (isWeakEquivalence_iff _).symm.trans (isWeakEquivalence_conj_iff _ _ _ (precomp_eq i Z))

/-- **The universal property of the completion**: a map from an n-fold Segal space with Kan levels
to a complete n-fold Segal space is a completion exactly when restriction along it is a weak
homotopy equivalence of the spaces of maps into every complete n-fold Segal space. -/
theorem isCompletion_iff_universal (i : X ⟶ Y) (hX : IsNFoldSegal X)
    (kX : ∀ k, SSet.KanComplex (X.obj k)) (hY : IsCompleteNFoldSegal Y) :
    IsCompletion i ↔ ∀ Z : NUpleSimplicialSpace.{u} n, IsCompleteNFoldSegal Z →
      IsWeakEquivalence (coherentNat.precomp i Z) := by
  refine ⟨fun h Z hZ => (isWeakEquivalence_precomp_iff i Z).2 ?_, fun h => ⟨hX, hY, ?_⟩⟩
  · have hI := Canon.InjectiveReplacement.isInjectivelyFibrant
      (canon_isCompleteNFoldSegalSpace hZ).isKan
    exact (CobordismGeneral.Models.isStablyLocal_of_isCompletion_of_kan h kX
      fun k => hY.2.1 k.unop).isWeakEquivalence_precomp
        ((canon_isCompleteNFoldSegalSpace hZ).of_levelwise
          (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Z) hI.kanComplex_obj) hI
  · refine isDwyerKanEquivalence_of_universal
      ⟨canon_isNFoldSegalSpace hX kX, canon_isCompleteNFoldSegalSpace hY, fun Z hZ hZ' => ?_⟩
    have hI := Canon.InjectiveReplacement.isInjectivelyFibrant hZ.isKan
    have hu := fun W => mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Z) hZ' hI W
    have key := (isWeakEquivalence_precomp_iff i Z).1 (h Z (isCompleteNFoldSegal_of_canon hZ))
    have e : mapSpace.precomp i Z ≫ mapSpace.postcomp X (Canon.InjectiveReplacement.unit Z) =
        mapSpace.postcomp Y (Canon.InjectiveReplacement.unit Z) ≫
          mapSpace.precomp i (Canon.InjectiveReplacement.obj Z) := by
      ext l φ
      rfl
    refine (Canon.IsWeakEquivalence.comp_iff_left (hu X)).1 ?_
    rw [e]
    exact (hu Y).comp key

/-- Every n-fold Segal space with Kan levels has a completion. -/
theorem exists_isCompletion (hX : IsNFoldSegal X) (kX : ∀ k, SSet.KanComplex (X.obj k)) :
    ∃ (Y : NUpleSimplicialSpace.{u} n) (i : X ⟶ Y), IsCompletion i := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} n
  have h := Canon.MultiSimplicialSpace.isCompletion_of_completionCells
    (canon_isNFoldSegalSpace hX kX) (hL X).1 (hL X).2
  exact ⟨L.obj X, η.app X, hX, isCompleteNFoldSegal_of_canon h.isComplete,
    isDwyerKanEquivalence_of_universal h⟩

end Checks.HigherCatDuals
