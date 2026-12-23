/-
Models of a presentation pushed forward along equivalences.
-/
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Biequivalence.Composite
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Biequivalence.Invariance
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPrecomposition
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.PulledModel

/-!
# Models pushed forward along equivalences

A model of a presentation in `M` whose evaluation is a biequivalence and an equivalence of
symmetric monoidal bicategories from `M` to `C` give a model in `C` whose evaluation is a
biequivalence.

## Main results

* `Canon.Bridge.isEquivalence_restrict`: an equivalence restricted along such an evaluation is one.
* `Canon.Bridge.exists_model_isBiequivalence`: the model in `C`.
-/

universe u t v w t' v' w'

open CategoryTheory Bicategory

namespace Canon.Bridge

open SymmetricMonoidalPresentation.Free

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {C : Type t'} [Bicategory.{w', v'} C]
  [SymmetricMonoidalBicategory C] {I : P.Model M} {W : SymmetricMonoidalHomomorphism M C}

/-- An equivalence restricted along an evaluation that is a biequivalence is an equivalence. -/
theorem isEquivalence_restrict (hI : IsBiequivalence (evalPseudofunctor I))
    (hW : W.IsEquivalence) : (restrict I W).IsEquivalence where
  essSurj := (hI.comp hW).essSurj
  isEquivalence_mapFunctor := (hI.comp hW).isEquivalence_mapFunctor

/-- An equivalence out of a bicategory with a presentation gives a presentation of its target. -/
theorem exists_model_isBiequivalence (hI : IsBiequivalence (evalPseudofunctor I))
    (hW : W.IsEquivalence) :
    ∃ J : P.Model C, IsBiequivalence (evalPseudofunctor J) :=
  let ⟨J, hJ⟩ := exists_model_areEquivalentObjects (restrict I W)
  ⟨J, (isEquivalence_restrict hI hW).of_areEquivalentObjects hJ⟩

end Canon.Bridge
