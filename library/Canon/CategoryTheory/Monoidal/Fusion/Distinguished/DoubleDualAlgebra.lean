import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.HopfFreeSwap

universe w v₁ u₁ v₃ u₃

namespace CategoryTheory

open MonoidalCategory

namespace ExactPairing

section Conjugation

variable {C : Type*} [Category C] [MonoidalCategory C] (X Y A : C) [ExactPairing X Y]
  [MonObj A]

/-- The multiplication of the conjugation algebra `X ⊗ A ⊗ Y` of an algebra `A` by an exact
pairing `(X, Y)` (EGNO: `Y = X∗`): evaluate the inner `Y ⊗ X ⟶ 1`, then multiply in `A`,
`(X ⊗ A ⊗ Y) ⊗ (X ⊗ A ⊗ Y) ⟶ X ⊗ A ⊗ A ⊗ Y ⟶ X ⊗ A ⊗ Y`. It is the algebra structure of the
right-hand side `(D ⊠ 1) ⊗ A ⊗ (D ⊠ 1)∗` of (7.65), at `X = D ⊠ 1`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
def conjugationMul : (X ⊗ (A ⊗ Y)) ⊗ (X ⊗ (A ⊗ Y)) ⟶ X ⊗ (A ⊗ Y) :=
  𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y) ⊗≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y

/-- The unit of the conjugation algebra `X ⊗ A ⊗ Y`: coevaluation `1 ⟶ X ⊗ Y`, then the unit of
`A` in the middle.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
def conjugationOne : 𝟙_ C ⟶ X ⊗ (A ⊗ Y) :=
  η_ X Y ⊗≫ X ◁ (MonObj.one : 𝟙_ C ⟶ A) ▷ Y

/-- The conjugation multiplication is associative: both ways of multiplying three factors
evaluate the two inner pairings `Y ⊗ X ⟶ 1` and then multiply in `A`; they agree by the
interchange law and the associativity of `A`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65) (⸢isomorphism of algebras⸣), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationMul_assoc :
    conjugationMul X Y A ▷ (X ⊗ (A ⊗ Y)) ≫ conjugationMul X Y A =
      (α_ _ _ _).hom ≫ (X ⊗ (A ⊗ Y)) ◁ conjugationMul X Y A ≫ conjugationMul X Y A := by
  have h := whisker_exchange (X ◁ (MonObj.mul : A ⊗ A ⟶ A)) (ε_ X Y ▷ (A ⊗ Y))
  calc _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y ⊗ X ⊗ A ⊗ Y) ⊗≫
        ((X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ▷ ((Y ⊗ X) ⊗ (A ⊗ Y)) ≫
          (X ⊗ A) ◁ (ε_ X Y ▷ (A ⊗ Y))) ⊗≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y := by
        simp only [conjugationMul]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y ⊗ X ⊗ A ⊗ Y) ⊗≫
        ((X ⊗ (A ⊗ A)) ◁ (ε_ X Y ▷ (A ⊗ Y)) ≫
          (X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ▷ (𝟙_ C ⊗ (A ⊗ Y))) ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y := by rw [h]
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y ⊗ X ⊗ A ⊗ Y) ⊗≫
        (X ⊗ A ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y) ⊗≫
        X ◁ ((MonObj.mul : A ⊗ A ⟶ A) ▷ A ≫ (MonObj.mul : A ⊗ A ⟶ A)) ▷ Y := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y ⊗ X ⊗ A ⊗ Y) ⊗≫
        (X ⊗ A ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y) ⊗≫
        X ◁ ((α_ A A A).hom ≫ A ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫
          (MonObj.mul : A ⊗ A ⟶ A)) ▷ Y := by
        rw [MonObj.mul_assoc]
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ (ε_ X Y ▷ (A ⊗ (Y ⊗ X)) ≫ 𝟙_ C ◁ (A ◁ ε_ X Y)) ▷ (A ⊗ Y) ⊗≫
        X ◁ A ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y ⊗≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ((Y ⊗ X) ◁ (A ◁ ε_ X Y) ≫ ε_ X Y ▷ (A ⊗ 𝟙_ C)) ▷ (A ⊗ Y) ⊗≫
        X ◁ A ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y ⊗≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ Y ⊗ X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y) ⊗≫
        (X ⊗ A) ◁ (ε_ X Y ▷ ((A ⊗ A) ⊗ Y) ≫ 𝟙_ C ◁ ((MonObj.mul : A ⊗ A ⟶ A) ▷ Y)) ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ Y ⊗ X ⊗ A) ◁ ε_ X Y ▷ (A ⊗ Y) ⊗≫
        (X ⊗ A) ◁ ((Y ⊗ X) ◁ ((MonObj.mul : A ⊗ A ⟶ A) ▷ Y) ≫ ε_ X Y ▷ (A ⊗ Y)) ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y := by
        rw [whisker_exchange]
    _ = _ := by simp only [conjugationMul]; monoidal

/-- The left unit law of the conjugation algebra: the unit of `A` is absorbed by its
multiplication, and coevaluation followed by evaluation is the identity of `X` (the zigzag
identity of the pairing).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65) (⸢isomorphism of algebras⸣), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationOne_mul :
    conjugationOne X Y A ▷ (X ⊗ (A ⊗ Y)) ≫ conjugationMul X Y A = (λ_ _).hom := by
  calc _ = 𝟙 _ ⊗≫ η_ X Y ▷ (X ⊗ A ⊗ Y) ⊗≫
        X ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ (Y ⊗ X) ≫ A ◁ ε_ X Y) ▷ (A ⊗ Y) ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y := by
        simp only [conjugationOne, conjugationMul]; monoidal
    _ = 𝟙 _ ⊗≫ η_ X Y ▷ (X ⊗ A ⊗ Y) ⊗≫
        X ◁ (𝟙_ C ◁ ε_ X Y ≫ (MonObj.one : 𝟙_ C ⟶ A) ▷ 𝟙_ C) ▷ (A ⊗ Y) ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ▷ (A ⊗ Y) ⊗≫
        X ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ A ≫ (MonObj.mul : A ⊗ A ⟶ A)) ▷ Y := by
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'', MonObj.one_mul]; monoidal

/-- The right unit law of the conjugation algebra: the unit of `A` is absorbed by its
multiplication, and the other zigzag identity `Y ⟶ Y ⊗ X ⊗ Y ⟶ Y` is the identity.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65) (⸢isomorphism of algebras⸣), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationMul_one :
    (X ⊗ (A ⊗ Y)) ◁ conjugationOne X Y A ≫ conjugationMul X Y A = (ρ_ _).hom := by
  calc _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ Y) ◁ η_ X Y ⊗≫
        (X ⊗ A) ◁ ((Y ⊗ X) ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ Y) ≫ ε_ X Y ▷ (A ⊗ Y)) ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y := by
        simp only [conjugationOne, conjugationMul]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ Y) ◁ η_ X Y ⊗≫
        (X ⊗ A) ◁ (ε_ X Y ▷ (𝟙_ C ⊗ Y) ≫ 𝟙_ C ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ Y)) ⊗≫
        X ◁ (MonObj.mul : A ⊗ A ⟶ A) ▷ Y := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫
        X ◁ (A ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ (MonObj.mul : A ⊗ A ⟶ A)) ▷ Y := by
        monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'', MonObj.mul_one]; monoidal

/-- The conjugation algebra `X ⊗ A ⊗ Y` of an algebra `A` by an exact pairing `(X, Y)`, with
`conjugationMul` and `conjugationOne`: EGNO's algebra `(D ⊠ 1) ⊗ A ⊗ (D ⊠ 1)∗` of (7.65) at
`X = D ⊠ 1`, `Y = (D ⊠ 1)∗`. A definition, not a global instance.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
@[reducible]
def conjugationMonObj : MonObj (X ⊗ (A ⊗ Y)) where
  one := conjugationOne X Y A
  mul := conjugationMul X Y A
  one_mul := conjugationOne_mul X Y A
  mul_one := conjugationMul_one X Y A
  mul_assoc := conjugationMul_assoc X Y A

end Conjugation

end ExactPairing

section DualTwist

variable {C : Type*} [Category C] [MonoidalCategory C] {X A : C} [HasRightDual X]
  [HasRightDual A]

/-- The evaluation of `(X ⊗ A)∗` against `X ⊗ A`, read through `(X ⊗ A)∗ ≅ A∗ ⊗ X∗`: evaluate
`X∗` against `X` inside, then `A∗` against `A`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 2.10.7 (b) (`U ⊗ V` has the
left dual `V∗ ⊗ U∗`), pdf p. 59.

Catalogue: qt-def-spherical-structure-2. -/
theorem rightDualTensorIso_inv_evaluation [HasRightDual (X ⊗ A)] :
    (rightDualTensorIso X A).inv ▷ (X ⊗ A) ≫ ε_ (X ⊗ A) ((X ⊗ A)ᘁ : C) =
      𝟙 _ ⊗≫ (Aᘁ : C) ◁ (ε_ X (Xᘁ : C) ▷ A) ⊗≫ ε_ A (Aᘁ : C) := by
  have h := @rightAdjointMate_comp_evaluation C _ _ (X ⊗ A) (X ⊗ A)
    ⟨((X ⊗ A)ᘁ : C)⟩ ⟨(Aᘁ : C) ⊗ (Xᘁ : C)⟩ (𝟙 _)
  refine h.trans ?_
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact ExactPairing.tensor_evaluation

variable [HasRightDual (Aᘁ : C)] [HasRightDual (X ⊗ A)]

/-- The isomorphism `A∗∗ ≅ X ⊗ A ⊗ X∗` produced by an isomorphism `u : X ⊗ A ≅ A∗`: the dual
`u∗ : A∗∗ ≅ (X ⊗ A)∗`, then `(X ⊗ A)∗ ≅ A∗ ⊗ X∗`, then `u⁻¹` on the first factor. At
`X = D ⊠ 1` and `u` the isomorphism (7.59) it is EGNO's (7.65).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def MonoidalCategory.doubleDualIsoOfDualIso (u : X ⊗ A ≅ (Aᘁ : C)) :
    ((Aᘁ : C)ᘁ : C) ≅ X ⊗ (A ⊗ (Xᘁ : C)) :=
  { hom := (u.hom)ᘁ
    inv := (u.inv)ᘁ
    hom_inv_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
    inv_hom_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id] } ≪≫
    rightDualTensorIso X A ≪≫ whiskerRightIso u.symm _ ≪≫ α_ _ _ _

/-- The pairing of `A∗∗` with `A∗` read through `doubleDualIsoOfDualIso u` and `u`: for
`b = x ⊗ a ⊗ ξ` and `y = x' ⊗ a'`,
`⟨(doubleDualIsoOfDualIso u)⁻¹ b, u y⟩ = ⟨ξ, x'⟩ ⟨u (x ⊗ a), a'⟩`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem MonoidalCategory.doubleDualIsoOfDualIso_inv_pairing (u : X ⊗ A ≅ (Aᘁ : C)) :
    (X ⊗ (A ⊗ (Xᘁ : C))) ◁ u.hom ≫ (doubleDualIsoOfDualIso u).inv ▷ (Aᘁ : C) ≫
        ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) =
      𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by
  have hinv : (doubleDualIsoOfDualIso u).inv = (α_ X A (Xᘁ : C)).inv ≫ u.hom ▷ (Xᘁ : C) ≫
      (rightDualTensorIso X A).inv ≫ (u.inv)ᘁ := by
    simp [doubleDualIsoOfDualIso]
  rw [hinv, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc, Category.assoc, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, rightDualTensorIso_inv_evaluation]
  calc _ = 𝟙 _ ⊗≫ (u.hom ▷ ((Xᘁ : C) ⊗ X) ≫ (Aᘁ : C) ◁ ε_ X (Xᘁ : C)) ▷ A ⊗≫
        ε_ A (Aᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ A) ◁ ε_ X (Xᘁ : C) ≫ u.hom ▷ 𝟙_ C) ▷ A ⊗≫ ε_ A (Aᘁ : C) := by
        rw [← whisker_exchange]
    _ = _ := by monoidal

end DualTwist

namespace MonoidalCategory

section DoubleDualAlgebra

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- The comultiplication `A∗ ⟶ A∗ ⊗ A∗` of the dual of an algebra: the dual of the multiplication
followed by `(A ⊗ A)∗ ≅ A∗ ⊗ A∗`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def dualComul (A : C) [MonObj A] : (Aᘁ : C) ⟶ (Aᘁ : C) ⊗ (Aᘁ : C) :=
  (MonObj.mul : A ⊗ A ⟶ A)ᘁ ≫ (rightDualTensorIso A A).hom

/-- The multiplication `A∗∗ ⊗ A∗∗ ⟶ A∗∗` of the double dual of an algebra: the dual of
`dualComul` after `A∗∗ ⊗ A∗∗ ≅ (A∗ ⊗ A∗)∗`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def doubleDualMul (A : C) [MonObj A] :
    ((Aᘁ : C)ᘁ : C) ⊗ ((Aᘁ : C)ᘁ : C) ⟶ ((Aᘁ : C)ᘁ : C) :=
  (rightDualTensorIso (Aᘁ : C) (Aᘁ : C)).inv ≫ (dualComul A)ᘁ

/-- The unit `1 ⟶ A∗∗` of the double dual of an algebra: the transpose of the evaluation
`A∗ ⟶ 1` at the unit of `A` (`φ ↦ φ(1)`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def doubleDualOne (A : C) [MonObj A] : 𝟙_ C ⟶ ((Aᘁ : C)ᘁ : C) :=
  η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫
    ((ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ ε_ A (Aᘁ : C)) ▷
      ((Aᘁ : C)ᘁ : C) ≫ (λ_ _).hom

/-- Maps into a right dual are determined by their evaluation.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 2.10.8, pdf p. 59.

Catalogue: qt-def-spherical-structure-2. -/
theorem eq_of_whiskerRight_evaluation {Z M : C} {f g : Z ⟶ (Mᘁ : C)}
    (h : f ▷ M ≫ ε_ M (Mᘁ : C) = g ▷ M ≫ ε_ M (Mᘁ : C)) : f = g := by
  have h' := congrArg (tensorRightHomEquiv Z M (Mᘁ : C) (𝟙_ C)) h
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation] at h'
  simpa using h'

/-- The right action (7.58) on `M∗` is the transpose of `M∗ ⊗ A ⊗ M ⟶ M∗ ⊗ M ⟶ 1`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.18, formula (7.58), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem dualRightAction_whiskerRight_evaluation' {A M : C} (p : A ⊗ M ⟶ M) :
    dualRightAction p ▷ M ≫ ε_ M (Mᘁ : C) = (α_ (Mᘁ : C) A M).hom ≫ (Mᘁ : C) ◁ p ≫
      ε_ M (Mᘁ : C) := by
  apply (tensorRightHomEquiv ((Mᘁ : C) ⊗ A) M (Mᘁ : C) (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, dualRightAction, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The comultiplication of `A∗` is the transpose of the multiplication of `A`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem dualComul_evaluation (A : C) [MonObj A] :
    dualComul A ▷ (A ⊗ A) ≫ ε_ (A ⊗ A) ((Aᘁ : C) ⊗ (Aᘁ : C)) =
      (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ ε_ A (Aᘁ : C) := by
  have h := @rightAdjointMate_comp_evaluation C _ _ (A ⊗ A) (A ⊗ A)
    ⟨(Aᘁ : C) ⊗ (Aᘁ : C)⟩ ⟨((A ⊗ A)ᘁ : C)⟩ (𝟙 _)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  rw [dualComul, comp_whiskerRight, Category.assoc]
  erw [h]
  exact rightAdjointMate_comp_evaluation _

/-- Contracting the second leg of the comultiplication of `A∗` with `A` is the action (7.58).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194; formula (7.58), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem dualComul_contract (A : C) [MonObj A] :
    dualComul A ▷ A ≫ (α_ _ _ _).hom ≫ (Aᘁ : C) ◁ ε_ A (Aᘁ : C) ≫ (ρ_ _).hom =
      dualRightAction (MonObj.mul : A ⊗ A ⟶ A) := by
  apply eq_of_whiskerRight_evaluation
  rw [dualRightAction_whiskerRight_evaluation', ← dualComul_evaluation,
    ExactPairing.tensor_evaluation]
  monoidal

/-- Contracting the first leg of the comultiplication of `A∗` with `Θ : Z ⊗ A∗ ⟶ 1` and
evaluating the second against `A` is `Θ` after the action (7.58).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem dualComul_contract_left {Z : C} (A : C) [MonObj A] (Θ : Z ⊗ (Aᘁ : C) ⟶ 𝟙_ C) :
    (Z ◁ dualComul A ≫ (α_ Z (Aᘁ : C) (Aᘁ : C)).inv ≫ Θ ▷ (Aᘁ : C) ≫ (λ_ _).hom) ▷ A ≫
        ε_ A (Aᘁ : C) =
      (α_ Z (Aᘁ : C) A).hom ≫ Z ◁ dualRightAction (MonObj.mul : A ⊗ A ⟶ A) ≫ Θ := by
  calc _ = 𝟙 _ ⊗≫ Z ◁ (dualComul A ▷ A) ⊗≫
        (Θ ▷ ((Aᘁ : C) ⊗ A) ≫ 𝟙_ C ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ (dualComul A ▷ A) ⊗≫
        ((Z ⊗ (Aᘁ : C)) ◁ ε_ A (Aᘁ : C) ≫ Θ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = (α_ Z (Aᘁ : C) A).hom ≫ Z ◁ (dualComul A ▷ A ≫ (α_ _ _ _).hom ≫
        (Aᘁ : C) ◁ ε_ A (Aᘁ : C) ≫ (ρ_ _).hom) ≫ Θ := by monoidal
    _ = _ := by rw [dualComul_contract]

/-- The evaluation of `A∗∗` against `A∗` after the multiplication of `A∗∗`: the comultiplication
of `A∗`, then the nested evaluation.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem doubleDualMul_evaluation (A : C) [MonObj A] :
    doubleDualMul A ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) =
      (((Aᘁ : C)ᘁ : C) ⊗ ((Aᘁ : C)ᘁ : C)) ◁ dualComul A ≫
        𝟙 _ ⊗≫ ((Aᘁ : C)ᘁ : C) ◁ (ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ (Aᘁ : C)) ⊗≫
        ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) := by
  rw [doubleDualMul, comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, rightDualTensorIso_inv_evaluation]

/-- The unit of `A∗∗` evaluated against `φ ∈ A∗` is `φ(1)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem doubleDualOne_evaluation (A : C) [MonObj A] :
    doubleDualOne A ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) =
      (λ_ (Aᘁ : C)).hom ≫ (ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫
        ε_ A (Aᘁ : C) := by
  set t := (ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ ε_ A (Aᘁ : C)
  calc _ = 𝟙 _ ⊗≫ (η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ (Aᘁ : C) ≫
        (t ▷ ((Aᘁ : C)ᘁ : C)) ▷ (Aᘁ : C)) ⊗≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) := by
        simp only [doubleDualOne, t]; monoidal
    _ = 𝟙 _ ⊗≫ η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ (Aᘁ : C) ⊗≫
        (t ▷ (((Aᘁ : C)ᘁ : C) ⊗ (Aᘁ : C)) ≫ 𝟙_ C ◁ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ (Aᘁ : C) ⊗≫
        ((Aᘁ : C) ◁ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫ t ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ (Aᘁ : C) ⊗≫
        (Aᘁ : C) ◁ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)) ⊗≫ t := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; simp only [t]; monoidal

variable {X A : C} [MonObj A] (u : X ⊗ A ≅ (Aᘁ : C))
  (hu : u.hom ▷ A ≫ dualRightAction (MonObj.mul : A ⊗ A ⟶ A) =
    (α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ u.hom)

include hu in
/-- The module clause of (7.59), evaluated: `⟨u (x ⊗ a a₀), a'⟩ = ⟨u (x ⊗ a), a₀ a'⟩`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.18, formulas (7.58), (7.59),
pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem dualIso_mul_evaluation :
    (X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ u.hom) ▷ A ≫ ε_ A (Aᘁ : C) =
      (α_ X A A).inv ▷ A ≫ (u.hom ▷ A) ▷ A ≫ (α_ (Aᘁ : C) A A).hom ≫
        (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ ε_ A (Aᘁ : C) := by
  have h : X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ u.hom =
      (α_ X A A).inv ≫ u.hom ▷ A ≫ dualRightAction (MonObj.mul : A ⊗ A ⟶ A) := by
    rw [hu, Iso.inv_hom_id_assoc]
  rw [h, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    dualRightAction_whiskerRight_evaluation']

/-- The pairing `⟨ξ, x'⟩ ⟨u (x ⊗ a), a'⟩` of `b = x ⊗ a ⊗ ξ` with `y = x' ⊗ a'`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
def dualIsoPairing : (X ⊗ (A ⊗ (Xᘁ : C))) ⊗ (X ⊗ A) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C)

variable (X A) in
/-- The action `b ▹ y = ⟨ξ, x'⟩ x ⊗ a a'` of `b = x ⊗ a ⊗ ξ` on `y = x' ⊗ a'`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
def conjugationAct : (X ⊗ (A ⊗ (Xᘁ : C))) ⊗ (X ⊗ A) ⟶ X ⊗ A :=
  𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)

include hu in
/-- `⟨u (b ▹ y), a⟩ = ⟨b, y a⟩`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationAct_evaluation :
    (α_ _ _ _).hom ≫ (X ⊗ (A ⊗ (Xᘁ : C))) ◁ ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫
        dualIsoPairing u =
      conjugationAct X A ▷ A ≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by
  calc _ = 𝟙 _ ⊗≫ (((X ⊗ A) ⊗ ((Xᘁ : C) ⊗ X)) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫
        ((X ⊗ A) ◁ ε_ X (Xᘁ : C)) ▷ A) ⊗≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by
        simp only [dualIsoPairing]; monoidal
    _ = 𝟙 _ ⊗≫ (((X ⊗ A) ◁ ε_ X (Xᘁ : C)) ▷ (A ⊗ A) ≫
        ((X ⊗ A) ⊗ 𝟙_ C) ◁ (MonObj.mul : A ⊗ A ⟶ A)) ⊗≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((X ⊗ A) ◁ ε_ X (Xᘁ : C)) ▷ (A ⊗ A) ⊗≫
        ((X ⊗ A) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ u.hom ▷ A) ≫ ε_ A (Aᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ A) ◁ ε_ X (Xᘁ : C)) ▷ (A ⊗ A) ⊗≫
        (u.hom ▷ (A ⊗ A) ≫ (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫ ε_ A (Aᘁ : C) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((X ⊗ A) ◁ ε_ X (Xᘁ : C)) ▷ (A ⊗ A) ⊗≫
        ((α_ X A A).inv ▷ A ≫ (u.hom ▷ A) ▷ A ≫ (α_ (Aᘁ : C) A A).hom ≫
          (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ ε_ A (Aᘁ : C)) := by monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ A) ◁ ε_ X (Xᘁ : C)) ▷ (A ⊗ A) ⊗≫
        ((X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ u.hom) ▷ A ≫ ε_ A (Aᘁ : C)) := by
        rw [dualIso_mul_evaluation u hu]
    _ = _ := by simp only [conjugationAct]; monoidal

include hu in
/-- `η = (doubleDualIsoOfDualIso u)⁻¹ b` contracted with the first leg of the comultiplication of
`u y` leaves `u (b ▹ y)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem doubleDualIsoOfDualIso_inv_contract :
    (X ⊗ (A ⊗ (Xᘁ : C))) ◁ u.hom ≫ (doubleDualIsoOfDualIso u).inv ▷ (Aᘁ : C) ≫
        (((Aᘁ : C)ᘁ : C) ◁ dualComul A ≫ (α_ _ _ _).inv ≫
          ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ (Aᘁ : C) ≫ (λ_ _).hom) =
      conjugationAct X A ≫ u.hom := by
  apply eq_of_whiskerRight_evaluation (M := A)
  calc _ = ((X ⊗ (A ⊗ (Xᘁ : C))) ◁ u.hom) ▷ A ≫
        ((doubleDualIsoOfDualIso u).inv ▷ (Aᘁ : C)) ▷ A ≫ (α_ _ _ _).hom ≫
        ((Aᘁ : C)ᘁ : C) ◁ dualRightAction (MonObj.mul : A ⊗ A ⟶ A) ≫
        ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) := by
        rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
          dualComul_contract_left]
    _ = (α_ _ _ _).hom ≫ (X ⊗ (A ⊗ (Xᘁ : C))) ◁
          (u.hom ▷ A ≫ dualRightAction (MonObj.mul : A ⊗ A ⟶ A)) ≫
        (doubleDualIsoOfDualIso u).inv ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) := by
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
          associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (α_ _ _ _).hom ≫ (X ⊗ (A ⊗ (Xᘁ : C))) ◁
          ((α_ X A A).hom ≫ X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫ dualIsoPairing u := by
        rw [hu, dualIsoPairing, ← doubleDualIsoOfDualIso_inv_pairing u]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [conjugationAct_evaluation u hu, comp_whiskerRight, Category.assoc]

include hu in
/-- `⟨b b', y⟩ = ⟨b, b' ▹ y⟩` for the pairing `dualIsoPairing u`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationMul_dualIsoPairing :
    ExactPairing.conjugationMul X (Xᘁ : C) A ▷ (X ⊗ A) ≫ dualIsoPairing u =
      (α_ _ _ _).hom ≫ (X ⊗ (A ⊗ (Xᘁ : C))) ◁ conjugationAct X A ≫ dualIsoPairing u := by
  have hL : ExactPairing.conjugationMul X (Xᘁ : C) A ▷ (X ⊗ A) ≫ dualIsoPairing u =
      𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ (A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ⊗≫
        (X ⊗ A ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫ u.hom ▷ (A ⊗ A) ⊗≫
        (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ ε_ A (Aᘁ : C) := by
    calc _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ (A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ⊗≫
          ((X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ▷ (((Xᘁ : C) ⊗ X) ⊗ A) ≫
            (X ⊗ A) ◁ (ε_ X (Xᘁ : C) ▷ A)) ⊗≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by
          simp only [ExactPairing.conjugationMul, dualIsoPairing]; monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ (A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ⊗≫
          ((X ⊗ (A ⊗ A)) ◁ (ε_ X (Xᘁ : C) ▷ A) ≫
            (X ◁ (MonObj.mul : A ⊗ A ⟶ A)) ▷ (𝟙_ C ⊗ A)) ⊗≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ (A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ⊗≫
          (X ⊗ A ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫
          ((X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ u.hom) ▷ A ≫ ε_ A (Aᘁ : C)) := by monoidal
      _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ (A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ⊗≫
          (X ⊗ A ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫
          ((α_ X A A).inv ▷ A ≫ (u.hom ▷ A) ▷ A ≫ (α_ (Aᘁ : C) A A).hom ≫
            (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ ε_ A (Aᘁ : C)) := by
          rw [dualIso_mul_evaluation u hu]
      _ = _ := by monoidal
  rw [hL]
  symm
  calc _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫
        (((X ⊗ A) ⊗ ((Xᘁ : C) ⊗ X)) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫
          ((X ⊗ A) ◁ ε_ X (Xᘁ : C)) ▷ A) ⊗≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by
        simp only [conjugationAct, dualIsoPairing]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫
        (((X ⊗ A) ◁ ε_ X (Xᘁ : C)) ▷ (A ⊗ A) ≫
          ((X ⊗ A) ⊗ 𝟙_ C) ◁ (MonObj.mul : A ⊗ A ⟶ A)) ⊗≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫
        ((X ⊗ A) ◁ ε_ X (Xᘁ : C)) ▷ (A ⊗ A) ⊗≫
        ((X ⊗ A) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ u.hom ▷ A) ≫ ε_ A (Aᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A ⊗ (Xᘁ : C) ⊗ X ⊗ A) ◁ ε_ X (Xᘁ : C) ▷ A ⊗≫
        ((X ⊗ A) ◁ ε_ X (Xᘁ : C)) ▷ (A ⊗ A) ⊗≫
        (u.hom ▷ (A ⊗ A) ≫ (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫ ε_ A (Aᘁ : C) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ (((Xᘁ : C) ⊗ X) ◁ (A ◁ ε_ X (Xᘁ : C)) ≫
          ε_ X (Xᘁ : C) ▷ (A ⊗ 𝟙_ C)) ▷ A ⊗≫
        (u.hom ▷ (A ⊗ A) ≫ (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫ ε_ A (Aᘁ : C) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ A) ◁ (ε_ X (Xᘁ : C) ▷ (A ⊗ ((Xᘁ : C) ⊗ X)) ≫
          𝟙_ C ◁ (A ◁ ε_ X (Xᘁ : C))) ▷ A ⊗≫
        (u.hom ▷ (A ⊗ A) ≫ (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A)) ≫ ε_ A (Aᘁ : C) := by
        rw [whisker_exchange]
    _ = _ := by monoidal

include hu in
/-- EGNO (7.65), ⸢isomorphism of algebras⸣, its multiplicative half: for `u : X ⊗ A ≅ A∗` an
isomorphism of right `A`-modules (`hu`, the clause of (7.59)), the inverse of
`doubleDualIsoOfDualIso u` carries the conjugation multiplication of `X ⊗ A ⊗ X∗` to the
multiplication `doubleDualMul` of `A∗∗`. Proved by evaluating both sides against `A∗ ≅ X ⊗ A`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationMul_doubleDualIsoOfDualIso_inv :
    ExactPairing.conjugationMul X (Xᘁ : C) A ≫ (doubleDualIsoOfDualIso u).inv =
      ((doubleDualIsoOfDualIso u).inv ⊗ₘ (doubleDualIsoOfDualIso u).inv) ≫
        doubleDualMul A := by
  apply eq_of_whiskerRight_evaluation (M := (Aᘁ : C))
  rw [← cancel_epi (((X ⊗ (A ⊗ (Xᘁ : C))) ⊗ (X ⊗ (A ⊗ (Xᘁ : C)))) ◁ u.hom)]
  calc _ = ExactPairing.conjugationMul X (Xᘁ : C) A ▷ (X ⊗ A) ≫ dualIsoPairing u := by
        rw [comp_whiskerRight, Category.assoc, whisker_exchange_assoc,
          doubleDualIsoOfDualIso_inv_pairing u]
        rfl
    _ = (α_ _ _ _).hom ≫ (X ⊗ (A ⊗ (Xᘁ : C))) ◁ conjugationAct X A ≫ dualIsoPairing u :=
        conjugationMul_dualIsoPairing u hu
    _ = (α_ _ _ _).hom ≫ (X ⊗ (A ⊗ (Xᘁ : C))) ◁
          ((X ⊗ (A ⊗ (Xᘁ : C))) ◁ u.hom ≫ (doubleDualIsoOfDualIso u).inv ▷ (Aᘁ : C) ≫
            (((Aᘁ : C)ᘁ : C) ◁ dualComul A ≫ (α_ _ _ _).inv ≫
              ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ (Aᘁ : C) ≫ (λ_ _).hom)) ≫
          (doubleDualIsoOfDualIso u).inv ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) := by
        rw [doubleDualIsoOfDualIso_inv_contract u hu, MonoidalCategory.whiskerLeft_comp,
          Category.assoc, doubleDualIsoOfDualIso_inv_pairing u]
        rfl
    _ = _ := by
        rw [comp_whiskerRight, Category.assoc, doubleDualMul_evaluation,
          reassoc_of% (whisker_exchange ((doubleDualIsoOfDualIso u).inv ⊗ₘ
            (doubleDualIsoOfDualIso u).inv) u.hom), whisker_exchange_assoc,
          reassoc_of% (whisker_exchange (doubleDualIsoOfDualIso u).inv u.hom)]
        simp only [tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
        monoidal

include hu in
/-- EGNO (7.65), ⸢isomorphism of algebras⸣, its unit half: the inverse of
`doubleDualIsoOfDualIso u` carries the unit of the conjugation algebra `X ⊗ A ⊗ X∗` to the unit
`doubleDualOne` of `A∗∗`, for `u : X ⊗ A ≅ A∗` an isomorphism of right `A`-modules (`hu`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem conjugationOne_doubleDualIsoOfDualIso_inv :
    ExactPairing.conjugationOne X (Xᘁ : C) A ≫ (doubleDualIsoOfDualIso u).inv =
      doubleDualOne A := by
  apply eq_of_whiskerRight_evaluation (M := (Aᘁ : C))
  rw [← cancel_epi (𝟙_ C ◁ u.hom)]
  have h1 := whisker_exchange (MonObj.one : 𝟙_ C ⟶ A) (ε_ X (Xᘁ : C))
  have h2 := whisker_exchange ((α_ X A A).inv ≫ u.hom ▷ A) (MonObj.one : 𝟙_ C ⟶ A)
  have h3 := whisker_exchange (X ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ A)) (MonObj.one : 𝟙_ C ⟶ A)
  have h4 := whisker_exchange u.hom (MonObj.one : 𝟙_ C ⟶ A)
  calc _ = ExactPairing.conjugationOne X (Xᘁ : C) A ▷ (X ⊗ A) ≫ dualIsoPairing u := by
        rw [comp_whiskerRight, Category.assoc, whisker_exchange_assoc,
          doubleDualIsoOfDualIso_inv_pairing u]
        rfl
    _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ (X ⊗ A) ⊗≫
        X ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ ((Xᘁ : C) ⊗ X) ≫ A ◁ ε_ X (Xᘁ : C)) ▷ A ⊗≫
        u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by
        simp only [ExactPairing.conjugationOne, dualIsoPairing]; monoidal
    _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ (X ⊗ A) ⊗≫
        X ◁ (𝟙_ C ◁ ε_ X (Xᘁ : C) ≫ (MonObj.one : 𝟙_ C ⟶ A) ▷ 𝟙_ C) ▷ A ⊗≫
        u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by
        rw [← h1]
    _ = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ▷ A ⊗≫
        (X ◁ (MonObj.one : 𝟙_ C ⟶ A)) ▷ A ⊗≫ u.hom ▷ A ≫ ε_ A (Aᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ (MonObj.one : 𝟙_ C ⟶ A)) ▷ A ⊗≫ u.hom ▷ A ⊗≫
        (Aᘁ : C) ◁ (A ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ (MonObj.mul : A ⊗ A ⟶ A)) ⊗≫
        ε_ A (Aᘁ : C) := by
        rw [ExactPairing.evaluation_coevaluation'', MonObj.mul_one]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ A)) ▷ 𝟙_ C ⊗≫
        (((α_ X A A).inv ≫ u.hom ▷ A) ▷ 𝟙_ C ≫ ((Aᘁ : C) ⊗ A) ◁ (MonObj.one : 𝟙_ C ⟶ A)) ⊗≫
        (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ ε_ A (Aᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ A)) ▷ 𝟙_ C ⊗≫
        ((X ⊗ (A ⊗ A)) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫
          ((α_ X A A).inv ≫ u.hom ▷ A) ▷ A) ⊗≫
        (Aᘁ : C) ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ ε_ A (Aᘁ : C) := by
        rw [h2]
    _ = 𝟙 _ ⊗≫ ((X ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ A)) ▷ 𝟙_ C ≫
          (X ⊗ (A ⊗ A)) ◁ (MonObj.one : 𝟙_ C ⟶ A)) ⊗≫
        ((X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ u.hom) ▷ A ≫ ε_ A (Aᘁ : C)) := by
        rw [dualIso_mul_evaluation u hu]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ (𝟙_ C ⊗ A)) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫
          (X ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ A)) ▷ A) ⊗≫
        ((X ◁ (MonObj.mul : A ⊗ A ⟶ A) ≫ u.hom) ▷ A ≫ ε_ A (Aᘁ : C)) := by
        rw [← h3]
    _ = 𝟙 _ ⊗≫ (X ⊗ (𝟙_ C ⊗ A)) ◁ (MonObj.one : 𝟙_ C ⟶ A) ⊗≫
        (X ◁ ((MonObj.one : 𝟙_ C ⟶ A) ▷ A ≫ (MonObj.mul : A ⊗ A ⟶ A)) ≫ u.hom) ▷ A ⊗≫
        ε_ A (Aᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ A) ◁ (MonObj.one : 𝟙_ C ⟶ A) ≫ u.hom ▷ A) ⊗≫ ε_ A (Aᘁ : C) := by
        rw [MonObj.one_mul]; monoidal
    _ = 𝟙 _ ⊗≫ (u.hom ▷ 𝟙_ C ≫ (Aᘁ : C) ◁ (MonObj.one : 𝟙_ C ⟶ A)) ⊗≫
        ε_ A (Aᘁ : C) := by
        rw [h4]
    _ = _ := by
        rw [doubleDualOne_evaluation]; monoidal

end DoubleDualAlgebra

end MonoidalCategory

namespace EnvelopingCategory.DualDistinguishedObject

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] {E : EnvelopingCategory k T P}
  [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T] [RightRigidCategory P]
  {hE : E.IsNaturalAction}

/-- EGNO's isomorphism (7.65) `A∗∗ ≅ (D ⊠ 1) ⊗ A ⊗ (D ⊠ 1)∗` of objects, produced by the
isomorphism (7.59) `u : (D ⊠ 1) ⊗ A ≅ A∗` of the dual distinguished object: it is
`MonoidalCategory.doubleDualIsoOfDualIso u` at `X = D ⊠ 1`. EGNO's `X∗` is Mathlib's right dual
`Xᘁ`. The print calls it an isomorphism of algebras (for the double dual of the algebra `A` on
the left and the conjugation algebra `ExactPairing.conjugationMonObj` on the right): proved in
`doubleDualIso_inv_mul` and `doubleDualIso_inv_one`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def doubleDualIso (D : E.DualDistinguishedObject hE) :
    (((((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))ᘁ : P)ᘁ : P) ≅
      (E.tensor.obj D.obj).obj (𝟙_ T) ⊗
        (((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⊗ (((E.tensor.obj D.obj).obj (𝟙_ T))ᘁ : P)) :=
  MonoidalCategory.doubleDualIsoOfDualIso D.iso

/-- The pairing of `A∗∗` with `A∗` read through (7.65) and (7.59): for `b = x ⊗ a ⊗ ξ` in
`(D ⊠ 1) ⊗ A ⊗ (D ⊠ 1)∗` and `y = x' ⊗ a'` in `(D ⊠ 1) ⊗ A`,
`⟨(7.65)⁻¹ b, u y⟩ = ⟨ξ, x'⟩ ⟨u (x ⊗ a), a'⟩`, `u` the isomorphism (7.59).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194; formula (7.59), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem doubleDualIso_inv_pairing (D : E.DualDistinguishedObject hE) :
    _ ◁ D.iso.hom ≫ D.doubleDualIso.inv ▷ _ ≫
        ε_ ((((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))ᘁ : P) (((((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))ᘁ : P)ᘁ : P) =
      𝟙 _ ⊗≫ ((E.tensor.obj D.obj).obj (𝟙_ T) ⊗ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T))) ◁
          ε_ ((E.tensor.obj D.obj).obj (𝟙_ T)) (((E.tensor.obj D.obj).obj (𝟙_ T))ᘁ : P) ▷
            ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ⊗≫
        D.iso.hom ▷ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫
          ε_ ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ((((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)))ᘁ : P) :=
  MonoidalCategory.doubleDualIsoOfDualIso_inv_pairing D.iso

/-- EGNO (7.65), ⸢isomorphism of algebras⸣, multiplicative half: the inverse of
`A∗∗ ≅ (D ⊠ 1) ⊗ A ⊗ (D ⊠ 1)∗` carries the conjugation multiplication to the multiplication of
`A∗∗`, the double dual of the multiplication of the canonical algebra `A`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem doubleDualIso_inv_mul (D : E.DualDistinguishedObject hE) :
    ExactPairing.conjugationMul ((E.tensor.obj D.obj).obj (𝟙_ T))
        (((E.tensor.obj D.obj).obj (𝟙_ T))ᘁ : P) ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫
        D.doubleDualIso.inv =
      (D.doubleDualIso.inv ⊗ₘ D.doubleDualIso.inv) ≫
        MonoidalCategory.doubleDualMul ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) :=
  MonoidalCategory.conjugationMul_doubleDualIsoOfDualIso_inv D.iso D.iso_hom_act

/-- EGNO (7.65), ⸢isomorphism of algebras⸣, unit half: the inverse of
`A∗∗ ≅ (D ⊠ 1) ⊗ A ⊗ (D ⊠ 1)∗` carries the unit of the conjugation algebra to the unit of `A∗∗`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, proof of Theorem 7.19.1, formula
(7.65), pdf p. 194.

Catalogue: qt-def-spherical-structure-2. -/
theorem doubleDualIso_inv_one (D : E.DualDistinguishedObject hE) :
    ExactPairing.conjugationOne ((E.tensor.obj D.obj).obj (𝟙_ T))
        (((E.tensor.obj D.obj).obj (𝟙_ T))ᘁ : P) ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫
        D.doubleDualIso.inv =
      MonoidalCategory.doubleDualOne ((MonoidalLeftAction.internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) :=
  MonoidalCategory.conjugationOne_doubleDualIsoOfDualIso_inv D.iso D.iso_hom_act

end EnvelopingCategory.DualDistinguishedObject

end CategoryTheory
