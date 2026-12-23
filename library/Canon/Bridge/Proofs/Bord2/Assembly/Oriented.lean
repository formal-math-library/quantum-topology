/-
Bicategories equivalent to the oriented bordism bicategory of points.
-/
import Canon.Bridge.Proofs.Bord2.CalabiYau.Model
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.ObjectChange
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.PushModel
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Equivalence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.CuspCoherence

/-!
# Bicategories equivalent to the oriented bordisms of points

Let `B` be a bundled symmetric monoidal bicategory with an equivalence from the bicategory of
points, Moore bordisms and classes of 2-bordisms with signs in `ℤˣ`. Then `B` is presented by the
oriented presentation, with any object equivalent to the image of the positive point as the value
of that generator. Hence that object underlies a Calabi–Yau object determined by its duality
data, and the homomorphisms out of `B` are classified by their values there.

## Main results

* `Canon.Bridge.Oriented.exists_model_plus`: the model in `B`.
* `Canon.Bridge.Oriented.calabiYau_classification`: the classification of homomorphisms.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge.Oriented

open Bord2.Oriented SymmetricMonoidalPresentation.Free

attribute [local instance] symMon

variable {B : SymMonBicat.{w₁, v₁, u₁}}
  {W : Canon.SymmetricMonoidalHomomorphism (BordismPoints ℤˣ) B.carrier}

/-- An equivalence from the oriented bordisms of points gives a model of the oriented presentation
in its target whose evaluation is a biequivalence. -/
theorem exists_model (hW : W.IsEquivalence) :
    ∃ I : presentation.Model B.carrier, IsBiequivalence (evalPseudofunctor I) :=
  exists_model_isBiequivalence (I := pointModel) (isEquivalence_evalHomomorphism cuspCoherence) hW

/-- The model can be chosen with any object equivalent to the image of the positive point as the
value of the positive generator. -/
theorem exists_model_plus (hW : W.IsEquivalence) {x : B.carrier}
    (hx : Nonempty (W.obj (BordismPoints.point (1 : ℤˣ)) ≌ x)) :
    ∃ I : presentation.Model B.carrier,
      I.evalObj universalData.plus.word = x ∧ IsBiequivalence (evalPseudofunctor I) := by
  obtain ⟨I, hI, hI'⟩ := exists_model_obj_eq (restrict pointModel W)
    (o := fun p => match p with
      | .plus => x
      | .minus => W.obj (pointModel.obj .minus))
    fun p => match p with
      | .plus => hx.some
      | .minus => Bicategory.Equivalence.id _
  exact ⟨I, congrFun hI _, SymmetricMonoidalHomomorphism.IsEquivalence.of_areEquivalentObjects
    (isEquivalence_restrict (I := pointModel) (isEquivalence_evalHomomorphism cuspCoherence) hW)
    hI'⟩

/-- The classification of homomorphisms out of `B` by Calabi–Yau objects. -/
theorem calabiYau_classification (hW : W.IsEquivalence) {x : B.carrier}
    (hx : Nonempty (W.obj (BordismPoints.point (1 : ℤˣ)) ≌ x)) :
    (∃ P : B.CalabiYauObject, P.dual.pair.left = x) ∧
      (∀ P P' : B.CalabiYauObject, P.dual.pair.left = x → P'.dual = P.dual → P' = P) ∧
      ∀ P : B.CalabiYauObject, P.dual.pair.left = x → ∀ C : SymMonBicat.{w₂, v₂, u₂},
        ∃ Φ : Bicategory.SymmetricMonoidalHomomorphism B C ⥤ᵖ C.CalabiYauObject,
          Φ.IsEquivalence ∧
            (∀ Z : Bicategory.SymmetricMonoidalHomomorphism B C,
              Φ.obj Z = Z.calabiYauValue P) ∧
            (∀ {Z Z' : Bicategory.SymmetricMonoidalHomomorphism B C}
              (θ : Bicategory.SymmetricMonoidalTransformation Z Z'),
              HEq (Φ.map θ).1 (θ.app P.dual.pair.left)) ∧
            (∀ {Z Z' : Bicategory.SymmetricMonoidalHomomorphism B C}
              {θ θ' : Bicategory.SymmetricMonoidalTransformation Z Z'} (m : θ.Modification θ'),
              HEq (Φ.map₂ m).hom (m.app P.dual.pair.left)) ∧
            (∀ Z : Bicategory.SymmetricMonoidalHomomorphism
                B C,
              HEq (Φ.mapId Z).hom.hom (𝟙 (𝟙 (Z.obj P.dual.pair.left)))) ∧
            ∀ {Z Z' Z'' : Bicategory.SymmetricMonoidalHomomorphism
                B C}
              (θ : Z ⟶ Z') (θ' : Z' ⟶ Z''),
              HEq (Φ.mapComp θ θ').hom.hom
                (𝟙 (θ.app P.dual.pair.left ≫ θ'.app P.dual.pair.left)) := by
  obtain ⟨I, rfl, hI⟩ := exists_model_plus hW hx
  exact ⟨exists_calabiYauObject_plus I, fun P P' hP h => eq_of_dual_eq_plus hI hP h,
    fun P hP C => exists_equivalence_calabiYau_plus hI P hP C⟩

end Canon.Bridge.Oriented
