/-
Calabi–Yau objects at the positive point of a model of the oriented presentation.
-/
import Canon.Bridge.Proofs.Bord2.CalabiYau.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.PreCoherence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Coherence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedHypothesis

/-!
# The positive point of a bicategory presented by the oriented presentation

When evaluation in a model of the oriented presentation in a symmetric monoidal bicategory `B` is a
biequivalence, the value of the positive point underlies a Calabi–Yau object which is determined by
its duality data, and evaluation at any Calabi–Yau object on it classifies homomorphisms out of
`B`.

## Main results

* `Canon.Bridge.subsingleton_serre_plus`: one trivialisation in the presented bicategory.
* `Canon.Bridge.exists_calabiYauObject_plus`, `Canon.Bridge.eq_of_dual_eq_plus`: the Calabi–Yau
  objects on the value of the positive point.
* `Canon.Bridge.exists_equivalence_calabiYau_plus`: evaluation at one of them.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

open Bord2.Oriented SymmetricMonoidalPresentation.Free

/-- The positive point of the presented bicategory has one trivialisation of its Serre
automorphism: evaluation at points and elbows is faithful and the positive point of bordisms has
only one. -/
theorem subsingleton_serre_plus :
    Subsingleton (serreAutomorphism plusSerreData ≅ 𝟙 universalData.plus) := by
  have hF : IsBiequivalence (evalPseudofunctor pointModel) :=
    isEquivalence_evalHomomorphism exists_isShuffle_of_isPastingOf
  have := hF.isEquivalence_mapFunctor universalData.plus universalData.plus
  refine ⟨fun a b => Iso.ext (((evalPseudofunctor pointModel).mapFunctor _ _).map_injective ?_)⟩
  exact congrArg Iso.hom
    ((BordismPoints.subsingleton_iso_id (a := (1 : ℤˣ)) _).elim
      (evalIso pointModel a) (evalIso pointModel b))

variable {B : SymMonBicat.{w₁, v₁, u₁}}

attribute [local instance] symMon

variable {I : presentation.Model B.carrier} (hI : IsBiequivalence (evalPseudofunctor I))

include hI in
/-- The value of the positive point has one trivialisation of its Serre automorphism. -/
theorem subsingleton_serre_evalSerreData :
    Subsingleton (serreAutomorphism (evalSerreData I plusSerreData) ≅
      𝟙 (I.evalObj universalData.plus.word)) := by
  have := subsingleton_serre_plus
  have := hI.isEquivalence_mapFunctor universalData.plus universalData.plus
  let F := (evalPseudofunctor I).mapFunctor universalData.plus universalData.plus
  have key : ∀ a : serreAutomorphism (evalSerreData I plusSerreData) ≅
      𝟙 (I.evalObj universalData.plus.word), a = evalIso I plusTrivialisation := fun a => by
    have e : F.preimageIso (X := serreAutomorphism plusSerreData) (Y := 𝟙 universalData.plus) a =
        plusTrivialisation := Subsingleton.elim _ _
    rw [← e]
    exact Iso.ext (F.map_preimage (X := serreAutomorphism plusSerreData)
      (Y := 𝟙 universalData.plus) a.hom).symm
  exact ⟨fun a b => (key a).trans (key b).symm⟩

variable (I) in
/-- The value of the positive point is fully dualizable. -/
theorem isFullyDualizableObject_evalObj_plus :
    IsFullyDualizableObject (I.evalObj universalData.plus.word) :=
  isFullyDualizableObject_plus.map (evalHomomorphism I).toSymmetricMonoidalHomomorphismData

variable (I) in
/-- The value of the positive point underlies a Calabi–Yau object. -/
theorem exists_calabiYauObject_plus :
    ∃ P : B.CalabiYauObject, P.dual.pair.left = I.evalObj universalData.plus.word :=
  ⟨⟨toAdjointDualPair (evalSerreData I plusSerreData),
    (isFullyDualizableObject_iff B _).2 (isFullyDualizableObject_evalObj_plus I),
    evalTrivialisation I plusTrivialisation⟩, rfl⟩

include hI in
/-- A Calabi–Yau object on the value of the positive point is determined by its duality data. -/
theorem eq_of_dual_eq_plus {P P' : B.CalabiYauObject}
    (hP : P.dual.pair.left = I.evalObj universalData.plus.word) (h : P'.dual = P.dual) : P' = P :=
  eq_of_dual_eq (subsingleton_serre_evalSerreData hI) hP h

include hI in
/-- The homomorphisms out of `B` are classified by their images of a Calabi–Yau object on the value
of the positive point. -/
theorem exists_equivalence_calabiYau_plus (P : B.CalabiYauObject)
    (hP : P.dual.pair.left = I.evalObj universalData.plus.word) (C : SymMonBicat.{w₂, v₂, u₂}) :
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
            (𝟙 (θ.app P.dual.pair.left ≫ θ'.app P.dual.pair.left)) :=
  exists_equivalence_calabiYau_of_unique (subsingleton_serre_evalSerreData hI)
    (isEvaluationAt_restriction I (IsEvaluationAt.isEvaluationAt_evaluation C.carrier
      isFullyDualizableObject_plus plusTrivialisation))
    ((isBiequivalence_restrictionPseudofunctor (I := I) C.carrier hI).comp
      (show IsBiequivalence (Bord2.Oriented.evaluation C.carrier) from
        ⟨fun Y => (exists_evaluation_obj_eq (hasCompletions Pre.cuspCoherence) Y).elim fun Z hZ =>
            ⟨Z, hZ.symm ▸ ⟨𝟙 Y, 𝟙 Y, ⟨(ρ_ _).symm⟩, ⟨ρ_ _⟩⟩⟩,
          isEquivalence_mapFunctor_evaluation⟩)) P hP

end Canon.Bridge
