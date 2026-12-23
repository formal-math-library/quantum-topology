/-
Models with prescribed values at the generating objects.
-/
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Biequivalence.Invariance
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.TransportModel

/-!
# Models with prescribed values at the generating objects

A homomorphism out of a presented symmetric monoidal bicategory is equivalent to evaluation in a
model whose values at the generating objects are any objects equivalent to its own.  In
particular the values of a model at the generating objects can be replaced by equivalent objects
without losing that evaluation is a biequivalence.

## Main results

* `Canon.Bridge.exists_model_obj_eq`: the model of a homomorphism with prescribed objects.
* `Canon.Bridge.exists_model_obj_eq_of_isBiequivalence`: the change of the objects of a model.
-/

universe w v u u'

open CategoryTheory Bicategory CategoryTheory.Prod

namespace Canon.Bridge

open SymmetricMonoidalBicategoryData SymmetricMonoidalComputad SymmetricMonoidalHomomorphism
  SymmetricMonoidalPresentation.Free

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] (H : SymmetricMonoidalHomomorphism P.Free C) {o : P.Obj → C}
  (e : ∀ x, H.obj (SymmetricMonoidalPresentation.Free.mk (.of x)) ≌ o x)

/-- The value at a word compared with the product of the prescribed objects at its letters. -/
@[reducible]
def changeComparison : ∀ w : Word P.Obj,
    H.obj (SymmetricMonoidalPresentation.Free.mk w) ⟶ w.eval o
  | .unit => H.unitComparison.inv ≫ 𝟙 _
  | .of x => (e x).hom
  | .tensor a b => (H.tensorComparison (.mk a) (.mk b)).inv ≫
      tensorHom (changeComparison a) (changeComparison b) ≫ 𝟙 _

/-- The comparisons with prescribed objects have weak inverses. -/
def changeComparisonInverse : ∀ w : Word P.Obj,
    Σ g : w.eval o ⟶ H.obj (SymmetricMonoidalPresentation.Free.mk w),
      WeakInverse (changeComparison H e w) g
  | .unit => ⟨_, (WeakInverse.ofEquivalence H.unitComparison).symm.comp (WeakInverse.id _)⟩
  | .of x => ⟨_, WeakInverse.ofEquivalence (e x)⟩
  | .tensor a b => ⟨_, (WeakInverse.ofEquivalence (H.tensorComparison _ _)).symm.comp
      (((changeComparisonInverse a).2.tensor (changeComparisonInverse b).2).comp
        (WeakInverse.id _))⟩

include e in
/-- A homomorphism is equivalent to evaluation in a model with prescribed equivalent objects. -/
theorem exists_model_obj_eq :
    ∃ J : P.Model C, J.obj = o ∧ AreEquivalentObjects H (evalHomomorphism J) := by
  let base : (coherencePresentation P).Model C :=
    { obj := o
      hom := fun {x y} f => (changeComparisonInverse H e x).1 ≫ H.map (ofHom f) ≫
        changeComparison H e y
      hom₂ := fun η => η.2.elim
      rel := fun h => h.elim }
  let D : Components (includeHomomorphism H).toSymmetricMonoidalHomomorphismData
      (evalHomomorphism base).toSymmetricMonoidalHomomorphismData :=
    { app := fun a => changeComparison H e a.word
      tensorCell := fun a b => (λ_ _).symm ≪≫
        whiskerRightIso (H.tensorComparison (includeObj a) (includeObj b)).unit
          (tensorHom (changeComparison H e a.word) (changeComparison H e b.word) ≫ 𝟙 _) ≪≫
        α_ _ _ _
      unitCell := (α_ _ _ _).symm ≪≫ whiskerRightIso H.unitComparison.unit.symm _ ≪≫ λ_ _ }
  exact ⟨transportModel D
      (fun {x y} f => (α_ _ _ _).symm ≪≫
        whiskerRightIso (changeComparisonInverse H e x).2.unit.symm
          (H.map (ofHom f) ≫ changeComparison H e y) ≪≫ λ_ _)
      (changeComparisonInverse H e),
    rfl, areEquivalentObjects_transportModel _ _ _⟩

/-- The values of a model at the generating objects can be replaced by equivalent objects, and
evaluation stays a biequivalence. -/
theorem exists_model_obj_eq_of_isBiequivalence {I : P.Model C}
    (hI : IsBiequivalence (evalPseudofunctor I)) {o : P.Obj → C}
    (h : ∀ x, Nonempty (I.obj x ≌ o x)) :
    ∃ J : P.Model C, J.obj = o ∧ IsBiequivalence (evalPseudofunctor J) :=
  let ⟨J, hJ, hJ'⟩ := exists_model_obj_eq (evalHomomorphism I) fun x => (h x).some
  ⟨J, hJ, SymmetricMonoidalHomomorphism.IsEquivalence.of_areEquivalentObjects
    (H := evalHomomorphism I) hI hJ'⟩

end Canon.Bridge
