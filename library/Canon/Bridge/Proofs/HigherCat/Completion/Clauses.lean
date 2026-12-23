import Canon.Bridge.Proofs.HigherCat.Completion.Comparison
import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.CobordismLurie.Completion

/-!
# The symmetric monoidal structure of a diagram with a comparison

Let a functor from `Γ` have a levelwise weak equivalence to one induced by a symmetric monoidal
n-fold Segal space of the library `Canon.GammaSpace`. Then its replacements by Kan complexes,
and those of a space isomorphic to its value at `⟨1⟩`, are Segal spaces, completions of such
replacements exist, and all of them are symmetric monoidal.

## Main results

* `HigherCat.Bridge.segal_and_completion_of_comparison`
-/

universe u

open CategoryTheory CobordismLurie

namespace HigherCat.Bridge

variable {d : ℕ} {Y : Canon.GammaSpace.{u} d} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} d}
  {Z : NUpleSimplicialSpace.{u} d}

/-- The Segal conditions and the completion of a functor with a comparison. -/
theorem segal_and_completion_of_comparison (c : A ⟶ ofGammaSpace Y)
    (hc : ∀ m K, IsWeakEquivalence ((c.app m).app K))
    (hY : Y.IsSymmetricMonoidalNFoldSegalSpace) (kY : ∀ p, SSet.KanComplex (Y.obj p))
    (e : Nonempty (A.obj (1 : ℕ) ≅ Z)) :
    (∀ (P' : NUpleSimplicialSpace.{u} d) (j : Z ⟶ P'),
      (∀ K, IsWeakEquivalence (j.app K)) → (∀ K, SSet.KanComplex (P'.obj K)) →
        IsNFoldSegal P') ∧
    Nonempty (A.obj (1 : ℕ) ≅ Z) ∧
    (∀ (P' : SegalGamma ⥤ NUpleSimplicialSpace.{u} d) (j : A ⟶ P'),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) →
        (∀ m K, SSet.KanComplex ((P'.obj m).obj K)) → IsSymmetricMonoidal P') ∧
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} d) (k : A ⟶ B), IsCompletionOfGamma k) ∧
    ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} d) (k : A ⟶ B), IsCompletionOfGamma k →
      IsSymmetricMonoidalComplete B :=
  ⟨fun _ j hj kP => isNFoldSegal_of_comparison c hc hY kY e.some j hj kP, e,
    fun _ j hj kP => isSymmetricMonoidal_of_comparison c hc hY kY j hj kP,
    let ⟨P, B, j, i, hj, hi⟩ := exists_isCompletion_of_comparison c hc hY
    ⟨B, j ≫ i, P, j, i, rfl, hj, hi⟩, fun _ _ ⟨_, j, i, _, hj, hi⟩ =>
      isSymmetricMonoidalComplete_of_isCompletion c hc hY j i hj hi⟩

end HigherCat.Bridge
