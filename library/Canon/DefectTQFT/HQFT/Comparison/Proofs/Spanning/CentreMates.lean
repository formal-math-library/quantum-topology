/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.TensorCat.GradingDual
import Canon.TensorCat.GCentre

/-!
# Mates of morphisms of the `G`-centre

Two objects of the centre whose objects below are paired have mated half-braidings when the mate
of the half-braiding of the first at an object is that of the second at its dual.  Products and
objects isomorphic along a morphism whose mate is an identity keep this.  For two such pairs a
morphism below between the second objects that commutes with the half-braidings is the mate of a
morphism of the centre between the first ones.

## Main definitions

* `TensorCat.Grading.GCentre.MatesHalfBraiding`: mated half-braidings.

## Main results

* `TensorCat.Grading.GCentre.MatesHalfBraiding.tensor`, `.of_hom`: products and isomorphic objects.
* `TensorCat.Grading.GCentre.exists_hom_rightMate_eq`: mates of morphisms of the centre.
-/

open CategoryTheory MonoidalCategory Pivotal CenterInduction

universe w w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C}

/-- The half-braidings of two objects of the centre with paired objects below are mates. -/
def MatesHalfBraiding (A A' : γ.GCentre) [ExactPairing A.1 A'.1] : Prop :=
  ∀ (U U' : C) [ExactPairing U U'] (hU : γ.component 1 U) (hU' : γ.component 1 U'),
    rightMate (A.1 ⊗ U) (U' ⊗ A'.1) (U ⊗ A.1) (A'.1 ⊗ U') (A.2.β U hU).hom =
      (A'.2.β U' hU').hom

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Products of mated half-braidings are mated. -/
theorem MatesHalfBraiding.tensor {A A' B B' : γ.GCentre} [ExactPairing A.1 A'.1]
    [ExactPairing B.1 B'.1] (hA : MatesHalfBraiding A A') (hB : MatesHalfBraiding B B') :
    letI : ExactPairing (A ⊗ B).1 (B' ⊗ A').1 :=
      (inferInstance : ExactPairing (A.1 ⊗ B.1) (B'.1 ⊗ A'.1))
    MatesHalfBraiding (A ⊗ B) (B' ⊗ A') := by
  intro U U' _ hU hU'
  change rightMate ((A.1 ⊗ B.1) ⊗ U) (U' ⊗ (B'.1 ⊗ A'.1)) (U ⊗ (A.1 ⊗ B.1))
      ((B'.1 ⊗ A'.1) ⊗ U') (α_ _ _ _ ≪≫ whiskerLeftIso A.1 (B.2.β U hU) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (A.2.β U hU) B.1 ≪≫ α_ _ _ _).hom =
    (α_ _ _ _ ≪≫ whiskerLeftIso B'.1 (A'.2.β U' hU') ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (B'.2.β U' hU') A'.1 ≪≫ α_ _ _ _).hom
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [rightMate_comp (Y' := (U' ⊗ B'.1) ⊗ A'.1), rightMate_comp (Y' := (B'.1 ⊗ U') ⊗ A'.1),
    rightMate_comp (Y' := B'.1 ⊗ (U' ⊗ A'.1)), rightMate_comp (Y' := B'.1 ⊗ (A'.1 ⊗ U')),
    rightMate_associator_hom, rightMate_associator_hom, rightMate_associator_inv,
    rightMate_whiskerLeft, rightMate_whiskerRight, hA U U' hU hU', hB U U' hU hU']
  simp only [Category.assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- An object with a morphism of the centre to one with mated half-braidings, whose mate is the
identity, has them. -/
theorem MatesHalfBraiding.of_hom {A A₀ A' : γ.GCentre} [ExactPairing A.1 A'.1]
    [ExactPairing A₀.1 A'.1] (φ : A ⟶ A₀) (hφ : rightMate A.1 A'.1 A₀.1 A'.1 φ.f = 𝟙 A'.1)
    (h : MatesHalfBraiding A₀ A') : MatesHalfBraiding A A' := by
  intro U U' _ hU hU'
  have hc := congrArg (rightMate (A.1 ⊗ U) (U' ⊗ A'.1) (U ⊗ A₀.1) (A'.1 ⊗ U')) (φ.comm U hU)
  rw [rightMate_comp (Y' := U' ⊗ A'.1), rightMate_comp (Y' := A'.1 ⊗ U'), rightMate_whiskerRight,
    rightMate_whiskerLeft, hφ, h U U' hU hU', whiskerLeft_id, id_whiskerRight, Category.comp_id,
    Category.id_comp] at hc
  exact hc.symm

variable [RightRigidCategory C]

omit [MonoidalLinear k C] in
/-- **A morphism below that commutes with mated half-braidings** is the mate of a morphism of the
centre. -/
theorem exists_hom_rightMate_eq {A A' B B' : γ.GCentre} [ExactPairing A.1 A'.1]
    [ExactPairing B.1 B'.1] (hA : MatesHalfBraiding A A') (hB : MatesHalfBraiding B B')
    (φ : B'.1 ⟶ A'.1)
    (hφ : ∀ U (hU : γ.component 1 U),
      φ ▷ U ≫ (A'.2.β U hU).hom = (B'.2.β U hU).hom ≫ U ◁ φ) :
    ∃ f : A ⟶ B, rightMate A.1 A'.1 B.1 B'.1 f.f = φ := by
  refine ⟨⟨leftMate B'.1 B.1 A'.1 A.1 φ, fun U hU => ?_⟩, rightMate_leftMate _ _ _ _ φ⟩
  have hU' : γ.component 1 (Uᘁ : C) := by
    simpa using γ.of_exactPairing_right U (Uᘁ : C) hU
  refine (rightMateEquiv (A.1 ⊗ U) ((Uᘁ : C) ⊗ A'.1) (U ⊗ B.1) (B'.1 ⊗ (Uᘁ : C))).injective ?_
  change rightMate _ _ _ _ _ = rightMate _ _ _ _ _
  rw [rightMate_comp (Y' := (Uᘁ : C) ⊗ B'.1), rightMate_comp (Y' := A'.1 ⊗ (Uᘁ : C)),
    rightMate_whiskerRight, rightMate_whiskerLeft, rightMate_leftMate, hA U (Uᘁ : C) hU hU',
    hB U (Uᘁ : C) hU hU', hφ (Uᘁ : C) hU']

end TensorCat.Grading.GCentre

end
