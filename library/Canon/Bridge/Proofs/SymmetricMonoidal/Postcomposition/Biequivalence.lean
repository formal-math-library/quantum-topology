/-
Bicategories of homomorphisms into equivalent targets.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Postcomposition.LiftModel
import Canon.Bridge.Proofs.SymmetricMonoidal.Postcomposition.LocalEquivalence
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Biequivalence.Composite
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.PulledModel

/-!
# Homomorphisms out of a presented bicategory into equivalent targets

If `W : M → N` is a homomorphism whose pseudofunctor is an equivalence of bicategories, the
homomorphisms out of `P.Free` into `M` and into `N` form equivalent bicategories: both receive an
equivalence from the bicategory of models in `M`, by evaluation and by evaluation followed by `W`.

## Main results

* `Canon.SymmetricMonoidalPresentation.Free.isBiequivalence_postPseudofunctor`.
* `Canon.SymmetricMonoidalPresentation.Free.biequivalent_homomorphism_of_target`: the two
  bicategories of homomorphisms are equivalent.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

noncomputable section

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory

variable (P : SymmetricMonoidalPresentation.{u}) (M : Type u₁) [Bicategory.{w₁, v₁} M]
  [SymmetricMonoidalBicategory M]

/-- Evaluation is an equivalence from the bicategory of models. -/
theorem isBiequivalence_forget_models :
    IsBiequivalence (InducedBicategory.forget :
      StrictPseudofunctor (Models P M) _).toPseudofunctor where
  essSurj H := by
    obtain ⟨I, f, g, ⟨u⟩, ⟨v⟩⟩ := exists_model_areEquivalentObjects H
    exact ⟨I, g, f, ⟨v.symm⟩, ⟨u.symm⟩⟩
  isEquivalence_mapFunctor X Y :=
    { faithful := ⟨fun h => InducedBicategory.hom₂_ext h⟩
      full := ⟨fun θ => ⟨⟨θ⟩, rfl⟩⟩
      essSurj := ⟨fun θ => ⟨InducedBicategory.mkHom θ, ⟨Iso.refl _⟩⟩⟩ }

variable {M} {N : Type u₂} [Bicategory.{w₂, v₂} N] [SymmetricMonoidalBicategory N]
  {W : SymmetricMonoidalHomomorphism M N}

/-- Following evaluations by an equivalence is an equivalence. -/
theorem isBiequivalence_postPseudofunctor (hW : IsBiequivalence W.toPseudofunctor) :
    IsBiequivalence (postPseudofunctor P W) where
  essSurj H := by
    obtain ⟨I, f, g, ⟨u⟩, ⟨v⟩⟩ := exists_model_areEquivalentObjects_restrict H W hW
    exact ⟨I, g, f, ⟨v.symm⟩, ⟨u.symm⟩⟩
  isEquivalence_mapFunctor X Y := by
    have := hW.isEquivalence_mapFunctor
    exact isEquivalence_mapFunctor_postPseudofunctor P W X Y

/-- Equivalent targets have equivalent bicategories of homomorphisms out of `P.Free`. -/
theorem biequivalent_homomorphism_of_target (hW : IsBiequivalence W.toPseudofunctor) :
    Biequivalent (SymmetricMonoidalHomomorphism P.Free N)
      (SymmetricMonoidalHomomorphism P.Free M) := by
  obtain ⟨G, hG⟩ := Biequivalent.symm ⟨_, isBiequivalence_postPseudofunctor P hW⟩
  exact ⟨_, hG.comp (isBiequivalence_forget_models P M)⟩

end Canon.SymmetricMonoidalPresentation.Free
