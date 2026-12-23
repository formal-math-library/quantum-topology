import Canon.Bridge.Proofs.HigherCat.Completion.Replacement
import Canon.Bridge.Proofs.HigherCat.Completion.Universal
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence

/-!
# Replacements and completions through a comparison

A functor from `Γ` with a levelwise weak equivalence to the functor induced by a symmetric
monoidal n-fold Segal space of the library `Canon.GammaSpace` has only symmetric monoidal
replacements by Kan complexes, and one of them has a completion value by value.

## Main results

* `HigherCat.Bridge.isNFoldSegal_of_comparison`
* `HigherCat.Bridge.isSymmetricMonoidal_of_comparison`
* `HigherCat.Bridge.exists_isCompletion_of_comparison`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {d : ℕ} {Y : Canon.GammaSpace.{u} d}

/-- A symmetric monoidal n-fold Segal space of the first definition gives one of the second. -/
theorem isSymmetricMonoidal_ofGammaSpace (h : Y.IsSymmetricMonoidalNFoldSegalSpace) :
    IsSymmetricMonoidal (ofGammaSpace Y) := by
  refine ⟨fun m => isNFoldSegal_of_canon (h.isNFold m), fun m k => ?_⟩
  have e : (fun β : Fin m => ((ofGammaSpace Y).map (SegalGamma.segalMorphism m β)).app k) =
      fun β : Fin m => (Y.levelMap (Canon.SegalGamma.proj m β)).app k := funext fun β =>
    congrArg (fun t => (Y.levels.map t).app k) (toCanonGamma_map_segalMorphism m β)
  rw [e]
  exact (isWeakEquivalence_iff _).1 (h.segal m k)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} d} (c : A ⟶ ofGammaSpace Y)
  (hc : ∀ m K, IsWeakEquivalence ((c.app m).app K))
  (hY : Y.IsSymmetricMonoidalNFoldSegalSpace) (kY : ∀ p, SSet.KanComplex (Y.obj p))

include hc hY kY

/-- The replacements by Kan complexes of the underlying space are n-fold Segal spaces. -/
theorem isNFoldSegal_of_comparison {Z P : NUpleSimplicialSpace.{u} d} (e : A.obj (1 : ℕ) ≅ Z)
    (j : Z ⟶ P) (hj : ∀ K, IsWeakEquivalence (j.app K)) (kP : ∀ K, SSet.KanComplex (P.obj K)) :
    IsNFoldSegal P :=
  (isNFoldSegal_iff_of_common_source (e.hom ≫ j) (c.app (1 : ℕ))
    (fun K => (isWeakEquivalence_of_isIso (e.hom.app K)).comp (hj K)) (hc (1 : ℕ)) kP
    fun _ => kY _).2 (isNFoldSegal_of_canon (hY.isNFold 1))

/-- The replacements by Kan complexes are symmetric monoidal. -/
theorem isSymmetricMonoidal_of_comparison {P : SegalGamma ⥤ NUpleSimplicialSpace.{u} d}
    (j : A ⟶ P) (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K))
    (kP : ∀ m K, SSet.KanComplex ((P.obj m).obj K)) : IsSymmetricMonoidal P :=
  (isSymmetricMonoidal_iff_of_common_source j c hj hc kP fun _ _ => kY _).2
    (isSymmetricMonoidal_ofGammaSpace hY)

omit kY in
/-- A replacement by Kan complexes with a completion at every value exists. -/
theorem exists_isCompletion_of_comparison :
    ∃ (P B : SegalGamma ⥤ NUpleSimplicialSpace.{u} d) (j : A ⟶ P) (i : P ⟶ B),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (i.app m) := by
  obtain ⟨B, η, hη⟩ := Canon.GammaSpace.exists_isCompletion hY.isNFold
  exact ⟨ofGammaSpace Y, ofGammaSpace B, c,
    Functor.whiskerLeft toCanonGamma (Functor.curry.map η), hc, fun m =>
      ⟨isNFoldSegal_of_canon (hY.isNFold m), isCompleteNFoldSegal_of_canon (hη.level m).isComplete,
        isDwyerKanEquivalence_of_universal (hη.level m)⟩⟩

end HigherCat.Bridge
