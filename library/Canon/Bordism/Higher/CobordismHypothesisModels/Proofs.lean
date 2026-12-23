import Canon.Bordism.Higher.CobordismHypothesisModels.Statements
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CompletedTheories
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FramedCategory
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FramedDuals
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FullyDualizable.Reflection
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Model.Framed
import Canon.StandardForms.AnySize.Framed.Proofs

/-!
# The cobordism hypothesis in every model: proof

A proof of `HigherBord.cobordism_hypothesis_framed_of_model`, by transporting the framed
cobordism hypothesis for complete `n`-fold Segal spaces.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.SymmMonoidalObject
open CobordismGeneral.Models

namespace HigherBord

/-- The cobordism hypothesis holds in every model of (∞,n)-categories.

Route: Lurie's theorem for complete `n`-fold Segal spaces with levels in any universe is
`StandardForms.AnySize.cobordism_hypothesis_framed_proved`, moved to a category of framed bordisms
by `exists_weakEquivalence_fullyDualizableCore_of_framed`; that category exists by
`exists_isFramedBordismCategory`, and its point is fully dualizable by
`isFullyDualizable_point_of_isFramedBordismCategory`. Transfer to an equivalent model is
`cobordism_hypothesis_of_framed_facts`. Departure: the unicity theorem of Barwick and Schommer-Pries
is in the statement's convention and is not used; full dualizability is carried along equivalences
by `isFullyDualizable_of_levelwise`, from the framed theorem. -/
theorem cobordism_hypothesis_framed_of_model_proved (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (SSet.NerveLocalization (InftyNCat.{u} n) (levelwiseWeakEquivalences n)) ∧
    (∃ (B : SegalGamma ⥤ InftyNCat.{u} n)
        (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶
          B ⋙ ObjectProperty.ι _), IsFramedBordismCategory k) ∧
      ∀ (CSS : SSet.NerveLocalization (InftyNCat.{u} n) (levelwiseWeakEquivalences n))
        (C : SSet.{u + 1}) (e : CSS.obj ⟶ C) (he : InfinityCat.IsEquivalence e),
      ∀ (D : SymmMonoidalObject C) (B : SegalGamma ⥤ InftyNCat.{u} n)
        (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶
          B ⋙ ObjectProperty.ι _), IsFramedBordismCategory k →
        let b := ((k.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
          (ULift.up (PBordFrGamma.point n))
        let L := CSS.loc ≫ e
        (∃ φ, SymmMonoidalObject.IsEvaluation L ⟨CSS, e, he, rfl⟩ B D b φ) ∧
          ∀ φ, SymmMonoidalObject.IsEvaluation L ⟨CSS, e, he, rfl⟩ B D b φ →
            ∃ ψ : SymmMonoidalObject.funSpace L ⟨CSS, e, he, rfl⟩ B D ⟶
                (SymmMonoidalObject.fullyDualizableSpace L ⟨CSS, e, he, rfl⟩ D : SSet),
              ψ ≫ (SymmMonoidalObject.fullyDualizableSpace L ⟨CSS, e, he, rfl⟩ D).ι = φ ∧
                IsWeakEquivalence ψ :=
  have hCH := fun (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
      (hD : IsSymmetricMonoidalComplete D) =>
    ((StandardForms.AnySize.cobordism_hypothesis_framed_proved n D hD).1 hn).2
  cobordism_hypothesis_of_framed_facts n (exists_isFramedBordismCategory n)
    (fun B k hk =>
      have hB := isSymmetricMonoidalComplete_of_isFramedBordismCategory hk
      ⟨hB, isFullyDualizable_point_of_isFramedBordismCategory hB (hCH _ hB),
        fun _ hD₀ => exists_weakEquivalence_fullyDualizableCore_of_framed B k hk _ hD₀
          (hCH _ hD₀)⟩)
    (isFullyDualizable_of_levelwise hCH)

/-- The theorem for complete `n`-fold Segal spaces with levels in the lowest universe. -/
example (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (SSet.NerveLocalization (InftyNCat.{0} n) (levelwiseWeakEquivalences n)) ∧
    (∃ (B : SegalGamma ⥤ InftyNCat.{0} n)
        (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶
          B ⋙ ObjectProperty.ι _), IsFramedBordismCategory k) ∧
      ∀ (CSS : SSet.NerveLocalization (InftyNCat.{0} n) (levelwiseWeakEquivalences n))
        (C : SSet.{1}) (e : CSS.obj ⟶ C) (he : InfinityCat.IsEquivalence e),
      ∀ (D : SymmMonoidalObject C) (B : SegalGamma ⥤ InftyNCat.{0} n)
        (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶
          B ⋙ ObjectProperty.ι _), IsFramedBordismCategory k →
        let b := ((k.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
          (ULift.up (PBordFrGamma.point n))
        let L := CSS.loc ≫ e
        (∃ φ, SymmMonoidalObject.IsEvaluation L ⟨CSS, e, he, rfl⟩ B D b φ) ∧
          ∀ φ, SymmMonoidalObject.IsEvaluation L ⟨CSS, e, he, rfl⟩ B D b φ →
            ∃ ψ : SymmMonoidalObject.funSpace L ⟨CSS, e, he, rfl⟩ B D ⟶
                (SymmMonoidalObject.fullyDualizableSpace L ⟨CSS, e, he, rfl⟩ D : SSet),
              ψ ≫ (SymmMonoidalObject.fullyDualizableSpace L ⟨CSS, e, he, rfl⟩ D).ι = φ ∧
                IsWeakEquivalence ψ :=
  cobordism_hypothesis_framed_of_model_proved.{0} n hn

end HigherBord
