/-
The shuffle axioms for the exchange of the factors of a product of categories.
-/
import Canon.Lemmas.Bicategory.CatSymmetric

/-!
# The shuffle axioms of the exchange of factors of categories

The two remaining axioms of a braided monoidal bicategory for the exchange of the factors of a
product of categories.  Each constraint 2-cell of the product, of the associativity and of the exchange
has components `eqToHom`, and so has each 2-cell built from them by the operations which occur
in the axioms; both sides of an axiom are then equal by
`CategoryTheory.CatCartesian.IsEqToHom.ext`.

## Main results

* `CategoryTheory.CatCartesian.shuffleThreeOne`, `CategoryTheory.CatCartesian.shuffleTwoTwo`:
  the axioms (SM3.ii) and (SM4) for the exchange.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.CatCartesian

/-! ### The constraint 2-cells -/

/-- The tensor product of two invertible 2-cells of `Cat` with components `eqToHom` has components
`eqToHom`. -/
theorem isEqToHom_tensorHomIso {X X' Y Y' : Cat.{v, u}} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    {e₁ : f ≅ f'} {e₂ : g ≅ g'} (h₁ : IsEqToHom e₁.hom) (h₂ : IsEqToHom e₂.hom) :
    IsEqToHom (tensorAssociator.tensorHomIso e₁ e₂).hom :=
  h₁.prodMap₂ h₂

/-- The comparison of the tensor product of two identity functors with the identity functor has
components `eqToHom`. -/
theorem isEqToHom_tensorIdIso (X Y : Cat.{v, u}) :
    IsEqToHom (tensorAssociator.tensorIdIso X Y).hom :=
  isEqToHom_id _

/-- The tensorator of the cartesian product on `Cat` has components `eqToHom`. -/
theorem isEqToHom_tensorator {a a' a'' b b' b'' : Cat.{v, u}} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') :
    IsEqToHom (tensorator tensorAssociator.tensor f f' g g').hom :=
  isEqToHom_id _

/-- The naturality 2-cell of the associator of the cartesian product on `Cat` at three functors has
components `eqToHom`. -/
theorem isEqToHom_assocNat {X Y Z X' Y' Z' : Cat.{v, u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') : IsEqToHom (tensorAssociator.assocNat f g h).hom :=
  isEqToHom_id _

/-- The naturality 2-cell of the inverse associator of the cartesian product on `Cat` at three
functors has components `eqToHom`. -/
theorem isEqToHom_assocInvNat {X Y Z X' Y' Z' : Cat.{v, u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') : IsEqToHom (tensorAssociator.assocInvNat f g h).hom :=
  isEqToHom_id _

/-- The unit of the associator equivalence of the cartesian product on `Cat` has components
`eqToHom`. -/
theorem isEqToHom_assocUnitIso (X Y Z : Cat.{v, u}) :
    IsEqToHom (tensorAssociator.assocUnitIso X Y Z).hom :=
  isEqToHom_id _

/-- The counit of the associator equivalence of the cartesian product on `Cat` has components
`eqToHom`. -/
theorem isEqToHom_assocCounitIso (X Y Z : Cat.{v, u}) :
    IsEqToHom (tensorAssociator.assocCounitIso X Y Z).hom :=
  isEqToHom_id _

/-- The pentagonator of the cartesian product on `Cat` has components `eqToHom`. -/
theorem isEqToHom_pentagonator (A B C D : Cat.{v, u}) :
    IsEqToHom (pentagonator.app A B C D).hom :=
  isEqToHom_id _

/-- The naturality 2-cell of the braiding of the cartesian product on `Cat` at two functors has
components `eqToHom`. -/
theorem isEqToHom_bNat {A B A' B' : Cat.{v, u}} (f : A ⟶ A') (g : B ⟶ B') :
    IsEqToHom (braiding.bNat f g).hom :=
  isEqToHom_id _

/-- The hexagonator `hexR` of the cartesian product on `Cat` has components `eqToHom`. -/
theorem isEqToHom_hexR (A B C : Cat.{v, u}) : IsEqToHom (hexagonators.hexR A B C).hom :=
  isEqToHom_id _

/-- The hexagonator `hexS` of the cartesian product on `Cat` has components `eqToHom`. -/
theorem isEqToHom_hexS (A B C : Cat.{v, u}) : IsEqToHom (hexagonators.hexS A B C).hom :=
  isEqToHom_id _

/-! ### The 2-cells built from them -/

/-- Tensoring on the left with a category an invertible 2-cell between threefold composites with
components `eqToHom` gives a 2-cell with components `eqToHom`. -/
theorem isEqToHom_tensorLeftIso3 (X : Cat.{v, u}) {a b c d b' c' : Cat.{v, u}} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
    {e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃} (h : IsEqToHom e.hom) :
    IsEqToHom (tensorAssociator.tensorLeftIso3 X e).hom := by
  unfold TensorAssociator.tensorLeftIso3
  repeat' first
    | with_reducible exact isEqToHom_id _
    | with_reducible exact isEqToHom_refl _
    | with_reducible exact isEqToHom_associator _ _ _
    | with_reducible exact isEqToHom_leftUnitor _
    | with_reducible exact isEqToHom_rightUnitor _
    | with_reducible apply IsEqToHom.comp
    | with_reducible apply IsEqToHom.whiskerLeft
    | with_reducible apply IsEqToHom.whiskerRight
    | with_reducible apply IsEqToHom.bicategoricalComp
    | with_reducible apply IsEqToHom.inv
    | with_reducible apply IsEqToHom.trans
    | with_reducible apply IsEqToHom.symm
    | with_reducible apply IsEqToHom.whiskerLeftIso
    | with_reducible apply IsEqToHom.whiskerRightIso
    | with_reducible apply isEqToHom_tensorHomIso
    | with_reducible exact isEqToHom_tensorIdIso _ _
    | with_reducible exact isEqToHom_tensorator _ _ _ _
    | with_reducible exact isEqToHom_assocNat _ _ _
    | with_reducible exact isEqToHom_assocInvNat _ _ _
    | with_reducible exact isEqToHom_assocUnitIso _ _ _
    | with_reducible exact isEqToHom_assocCounitIso _ _ _
    | with_reducible exact isEqToHom_pentagonator _ _ _ _
    | with_reducible exact isEqToHom_bNat _ _
    | with_reducible exact isEqToHom_hexR _ _ _
    | with_reducible exact isEqToHom_hexS _ _ _
    | with_reducible_and_instances exact isEqToHom_refl _
    | with_reducible_and_instances apply IsEqToHom.trans
    | with_reducible_and_instances apply IsEqToHom.whiskerLeftIso
    | with_reducible_and_instances apply IsEqToHom.whiskerRightIso
      | exact h

/-- Tensoring on the right with a category an invertible 2-cell between threefold composites with
components `eqToHom` gives a 2-cell with components `eqToHom`. -/
theorem isEqToHom_tensorRightIso3 {a b c d b' c' : Cat.{v, u}} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
    {e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃} (h : IsEqToHom e.hom) (Z : Cat.{v, u}) :
    IsEqToHom (tensorAssociator.tensorRightIso3 e Z).hom := by
  unfold TensorAssociator.tensorRightIso3
  repeat' first
    | with_reducible exact isEqToHom_id _
    | with_reducible exact isEqToHom_refl _
    | with_reducible exact isEqToHom_associator _ _ _
    | with_reducible exact isEqToHom_leftUnitor _
    | with_reducible exact isEqToHom_rightUnitor _
    | with_reducible apply IsEqToHom.comp
    | with_reducible apply IsEqToHom.whiskerLeft
    | with_reducible apply IsEqToHom.whiskerRight
    | with_reducible apply IsEqToHom.bicategoricalComp
    | with_reducible apply IsEqToHom.inv
    | with_reducible apply IsEqToHom.trans
    | with_reducible apply IsEqToHom.symm
    | with_reducible apply IsEqToHom.whiskerLeftIso
    | with_reducible apply IsEqToHom.whiskerRightIso
    | with_reducible apply isEqToHom_tensorHomIso
    | with_reducible exact isEqToHom_tensorIdIso _ _
    | with_reducible exact isEqToHom_tensorator _ _ _ _
    | with_reducible exact isEqToHom_assocNat _ _ _
    | with_reducible exact isEqToHom_assocInvNat _ _ _
    | with_reducible exact isEqToHom_assocUnitIso _ _ _
    | with_reducible exact isEqToHom_assocCounitIso _ _ _
    | with_reducible exact isEqToHom_pentagonator _ _ _ _
    | with_reducible exact isEqToHom_bNat _ _
    | with_reducible exact isEqToHom_hexR _ _ _
    | with_reducible exact isEqToHom_hexS _ _ _
    | with_reducible_and_instances exact isEqToHom_refl _
    | with_reducible_and_instances apply IsEqToHom.trans
    | with_reducible_and_instances apply IsEqToHom.whiskerLeftIso
    | with_reducible_and_instances apply IsEqToHom.whiskerRightIso
      | exact h

/-- Tensoring on the left with a category an invertible 2-cell `𝟙 Y ≅ f ≫ g` with components
`eqToHom` gives a 2-cell with components `eqToHom`. -/
theorem isEqToHom_whiskerTensorLeft (X : Cat.{v, u}) {Y Y' : Cat.{v, u}} {f : Y ⟶ Y'}
    {g : Y' ⟶ Y} {e : 𝟙 Y ≅ f ≫ g} (h : IsEqToHom e.hom) :
    IsEqToHom (tensorAssociator.whiskerTensorLeft X e).hom := by
  unfold TensorAssociator.whiskerTensorLeft
  repeat' first
    | with_reducible exact isEqToHom_id _
    | with_reducible exact isEqToHom_refl _
    | with_reducible exact isEqToHom_associator _ _ _
    | with_reducible exact isEqToHom_leftUnitor _
    | with_reducible exact isEqToHom_rightUnitor _
    | with_reducible apply IsEqToHom.comp
    | with_reducible apply IsEqToHom.whiskerLeft
    | with_reducible apply IsEqToHom.whiskerRight
    | with_reducible apply IsEqToHom.bicategoricalComp
    | with_reducible apply IsEqToHom.inv
    | with_reducible apply IsEqToHom.trans
    | with_reducible apply IsEqToHom.symm
    | with_reducible apply IsEqToHom.whiskerLeftIso
    | with_reducible apply IsEqToHom.whiskerRightIso
    | with_reducible apply isEqToHom_tensorHomIso
    | with_reducible exact isEqToHom_tensorIdIso _ _
    | with_reducible exact isEqToHom_tensorator _ _ _ _
    | with_reducible exact isEqToHom_assocNat _ _ _
    | with_reducible exact isEqToHom_assocInvNat _ _ _
    | with_reducible exact isEqToHom_assocUnitIso _ _ _
    | with_reducible exact isEqToHom_assocCounitIso _ _ _
    | with_reducible exact isEqToHom_pentagonator _ _ _ _
    | with_reducible exact isEqToHom_bNat _ _
    | with_reducible exact isEqToHom_hexR _ _ _
    | with_reducible exact isEqToHom_hexS _ _ _
    | with_reducible_and_instances exact isEqToHom_refl _
    | with_reducible_and_instances apply IsEqToHom.trans
    | with_reducible_and_instances apply IsEqToHom.whiskerLeftIso
    | with_reducible_and_instances apply IsEqToHom.whiskerRightIso
      | exact h

/-- Tensoring on the right with a category an invertible 2-cell `𝟙 Y ≅ f ≫ g` with components
`eqToHom` gives a 2-cell with components `eqToHom`. -/
theorem isEqToHom_whiskerTensorRight {Y Y' : Cat.{v, u}} {f : Y ⟶ Y'}
    {g : Y' ⟶ Y} {e : 𝟙 Y ≅ f ≫ g} (h : IsEqToHom e.hom) (Z : Cat.{v, u}) :
    IsEqToHom (tensorAssociator.whiskerTensorRight e Z).hom := by
  unfold TensorAssociator.whiskerTensorRight
  repeat' first
    | with_reducible exact isEqToHom_id _
    | with_reducible exact isEqToHom_refl _
    | with_reducible exact isEqToHom_associator _ _ _
    | with_reducible exact isEqToHom_leftUnitor _
    | with_reducible exact isEqToHom_rightUnitor _
    | with_reducible apply IsEqToHom.comp
    | with_reducible apply IsEqToHom.whiskerLeft
    | with_reducible apply IsEqToHom.whiskerRight
    | with_reducible apply IsEqToHom.bicategoricalComp
    | with_reducible apply IsEqToHom.inv
    | with_reducible apply IsEqToHom.trans
    | with_reducible apply IsEqToHom.symm
    | with_reducible apply IsEqToHom.whiskerLeftIso
    | with_reducible apply IsEqToHom.whiskerRightIso
    | with_reducible apply isEqToHom_tensorHomIso
    | with_reducible exact isEqToHom_tensorIdIso _ _
    | with_reducible exact isEqToHom_tensorator _ _ _ _
    | with_reducible exact isEqToHom_assocNat _ _ _
    | with_reducible exact isEqToHom_assocInvNat _ _ _
    | with_reducible exact isEqToHom_assocUnitIso _ _ _
    | with_reducible exact isEqToHom_assocCounitIso _ _ _
    | with_reducible exact isEqToHom_pentagonator _ _ _ _
    | with_reducible exact isEqToHom_bNat _ _
    | with_reducible exact isEqToHom_hexR _ _ _
    | with_reducible exact isEqToHom_hexS _ _ _
    | with_reducible_and_instances exact isEqToHom_refl _
    | with_reducible_and_instances apply IsEqToHom.trans
    | with_reducible_and_instances apply IsEqToHom.whiskerLeftIso
    | with_reducible_and_instances apply IsEqToHom.whiskerRightIso
      | exact h

/-- The interchange 2-cell of two functors for the cartesian product on `Cat` has components
`eqToHom`. -/
theorem isEqToHom_tensorInterchange {X X' Y Y' : Cat.{v, u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    IsEqToHom (tensorAssociator.tensorInterchange f g).hom := by
  unfold TensorAssociator.tensorInterchange
  repeat' first
    | with_reducible exact isEqToHom_id _
    | with_reducible exact isEqToHom_refl _
    | with_reducible exact isEqToHom_associator _ _ _
    | with_reducible exact isEqToHom_leftUnitor _
    | with_reducible exact isEqToHom_rightUnitor _
    | with_reducible apply IsEqToHom.comp
    | with_reducible apply IsEqToHom.whiskerLeft
    | with_reducible apply IsEqToHom.whiskerRight
    | with_reducible apply IsEqToHom.bicategoricalComp
    | with_reducible apply IsEqToHom.inv
    | with_reducible apply IsEqToHom.trans
    | with_reducible apply IsEqToHom.symm
    | with_reducible apply IsEqToHom.whiskerLeftIso
    | with_reducible apply IsEqToHom.whiskerRightIso
    | with_reducible apply isEqToHom_tensorHomIso
    | with_reducible exact isEqToHom_tensorIdIso _ _
    | with_reducible exact isEqToHom_tensorator _ _ _ _

set_option maxHeartbeats 4000000 in
-- the conjugate is a pasting of units and counits with identity components
/-- The conjugate `conjApp` of the pentagonator of the cartesian product on `Cat` under the
associator adjunctions has components `eqToHom`. -/
theorem isEqToHom_conjApp (A B C D : Cat.{v, u}) :
    IsEqToHom (pentagonator.conjApp A B C D).hom := by
  repeat' first
    | with_reducible exact isEqToHom_id _
    | with_reducible apply IsEqToHom.comp
    | with_reducible apply IsEqToHom.whiskerLeft
    | with_reducible apply IsEqToHom.whiskerRight
    | exact isEqToHom_id _
    | apply IsEqToHom.comp
    | apply IsEqToHom.whiskerLeft

/-- The 2-cell `leftMate` of the pentagonator of the cartesian product on `Cat` has components
`eqToHom`. -/
theorem isEqToHom_leftMate (A B C D : Cat.{v, u}) :
    IsEqToHom (pentagonator.leftMate A B C D) := by
  unfold Pentagonator.leftMate
  repeat' first
    | with_reducible exact isEqToHom_id _
    | with_reducible exact isEqToHom_refl _
    | with_reducible exact isEqToHom_associator _ _ _
    | with_reducible exact isEqToHom_leftUnitor _
    | with_reducible exact isEqToHom_rightUnitor _
    | with_reducible apply IsEqToHom.comp
    | with_reducible apply IsEqToHom.whiskerLeft
    | with_reducible apply IsEqToHom.whiskerRight
    | with_reducible apply IsEqToHom.bicategoricalComp
    | with_reducible apply IsEqToHom.inv
    | with_reducible apply IsEqToHom.trans
    | with_reducible apply IsEqToHom.symm
    | with_reducible apply IsEqToHom.whiskerLeftIso
    | with_reducible apply IsEqToHom.whiskerRightIso
    | with_reducible apply isEqToHom_tensorHomIso
    | with_reducible exact isEqToHom_tensorIdIso _ _
    | with_reducible exact isEqToHom_tensorator _ _ _ _
    | with_reducible exact isEqToHom_assocNat _ _ _
    | with_reducible exact isEqToHom_assocInvNat _ _ _
    | with_reducible exact isEqToHom_assocUnitIso _ _ _
    | with_reducible exact isEqToHom_assocCounitIso _ _ _
    | with_reducible exact isEqToHom_pentagonator _ _ _ _
    | with_reducible exact isEqToHom_bNat _ _
    | with_reducible exact isEqToHom_hexR _ _ _
    | with_reducible exact isEqToHom_hexS _ _ _
    | with_reducible apply isEqToHom_tensorLeftIso3
    | with_reducible apply isEqToHom_tensorRightIso3
    | with_reducible apply isEqToHom_whiskerTensorLeft
    | with_reducible apply isEqToHom_whiskerTensorRight
    | with_reducible exact isEqToHom_tensorInterchange _ _
    | with_reducible_and_instances exact isEqToHom_refl _
    | with_reducible_and_instances apply IsEqToHom.trans
    | with_reducible_and_instances apply IsEqToHom.whiskerLeftIso
    | with_reducible_and_instances apply IsEqToHom.whiskerRightIso

/-- The 2-cell `rightMate` of the pentagonator of the cartesian product on `Cat` has components
`eqToHom`. -/
theorem isEqToHom_rightMate (C D A B : Cat.{v, u}) :
    IsEqToHom (pentagonator.rightMate C D A B) := by
  unfold Pentagonator.rightMate
  repeat' first
    | with_reducible exact isEqToHom_id _
    | with_reducible exact isEqToHom_refl _
    | with_reducible exact isEqToHom_associator _ _ _
    | with_reducible exact isEqToHom_leftUnitor _
    | with_reducible exact isEqToHom_rightUnitor _
    | with_reducible apply IsEqToHom.comp
    | with_reducible apply IsEqToHom.whiskerLeft
    | with_reducible apply IsEqToHom.whiskerRight
    | with_reducible apply IsEqToHom.bicategoricalComp
    | with_reducible apply IsEqToHom.inv
    | with_reducible apply IsEqToHom.trans
    | with_reducible apply IsEqToHom.symm
    | with_reducible apply IsEqToHom.whiskerLeftIso
    | with_reducible apply IsEqToHom.whiskerRightIso
    | with_reducible apply isEqToHom_tensorHomIso
    | with_reducible exact isEqToHom_tensorIdIso _ _
    | with_reducible exact isEqToHom_tensorator _ _ _ _
    | with_reducible exact isEqToHom_assocNat _ _ _
    | with_reducible exact isEqToHom_assocInvNat _ _ _
    | with_reducible exact isEqToHom_assocUnitIso _ _ _
    | with_reducible exact isEqToHom_assocCounitIso _ _ _
    | with_reducible exact isEqToHom_pentagonator _ _ _ _
    | with_reducible exact isEqToHom_bNat _ _
    | with_reducible exact isEqToHom_hexR _ _ _
    | with_reducible exact isEqToHom_hexS _ _ _
    | with_reducible apply isEqToHom_tensorLeftIso3
    | with_reducible apply isEqToHom_tensorRightIso3
    | with_reducible apply isEqToHom_whiskerTensorLeft
    | with_reducible apply isEqToHom_whiskerTensorRight
    | with_reducible exact isEqToHom_tensorInterchange _ _
    | with_reducible_and_instances exact isEqToHom_refl _
    | with_reducible_and_instances apply IsEqToHom.trans
    | with_reducible_and_instances apply IsEqToHom.whiskerLeftIso
    | with_reducible_and_instances apply IsEqToHom.whiskerRightIso

/-! ### The axioms and the symmetric monoidal bicategory -/

/-- The hexagonators and the pentagonator of the cartesian product on `Cat` satisfy the axiom
`ShuffleThreeOne`. -/
theorem shuffleThreeOne : hexagonators.{v, u}.ShuffleThreeOne pentagonator := by
  intro A B C D
  unfold Hexagonators.shuffleThreeOneA Hexagonators.shuffleThreeOneB
  refine IsEqToHom.ext ?_ ?_ <;>
    repeat' first
      | with_reducible exact isEqToHom_id _
      | with_reducible exact isEqToHom_refl _
      | with_reducible exact isEqToHom_associator _ _ _
      | with_reducible exact isEqToHom_leftUnitor _
      | with_reducible exact isEqToHom_rightUnitor _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.whiskerLeft
      | with_reducible apply IsEqToHom.whiskerRight
      | with_reducible apply IsEqToHom.bicategoricalComp
      | with_reducible apply IsEqToHom.inv
      | with_reducible apply IsEqToHom.trans
      | with_reducible apply IsEqToHom.symm
      | with_reducible apply IsEqToHom.whiskerLeftIso
      | with_reducible apply IsEqToHom.whiskerRightIso
      | with_reducible apply isEqToHom_tensorHomIso
      | with_reducible exact isEqToHom_tensorIdIso _ _
      | with_reducible exact isEqToHom_tensorator _ _ _ _
      | with_reducible exact isEqToHom_assocNat _ _ _
      | with_reducible exact isEqToHom_assocInvNat _ _ _
      | with_reducible exact isEqToHom_assocUnitIso _ _ _
      | with_reducible exact isEqToHom_assocCounitIso _ _ _
      | with_reducible exact isEqToHom_pentagonator _ _ _ _
      | with_reducible exact isEqToHom_bNat _ _
      | with_reducible exact isEqToHom_hexR _ _ _
      | with_reducible exact isEqToHom_hexS _ _ _
      | with_reducible apply isEqToHom_tensorLeftIso3
      | with_reducible apply isEqToHom_tensorRightIso3
      | with_reducible apply isEqToHom_whiskerTensorLeft
      | with_reducible apply isEqToHom_whiskerTensorRight
      | with_reducible exact isEqToHom_tensorInterchange _ _
      | with_reducible exact isEqToHom_conjApp _ _ _ _
      | with_reducible exact isEqToHom_leftMate _ _ _ _
      | with_reducible exact isEqToHom_rightMate _ _ _ _
      | with_reducible_and_instances exact isEqToHom_refl _
      | with_reducible_and_instances apply IsEqToHom.trans
      | with_reducible_and_instances apply IsEqToHom.whiskerLeftIso
      | with_reducible_and_instances apply IsEqToHom.whiskerRightIso

/-- The hexagonators and the pentagonator of the cartesian product on `Cat` satisfy the axiom
`ShuffleTwoTwo`. -/
theorem shuffleTwoTwo : hexagonators.{v, u}.ShuffleTwoTwo pentagonator := by
  intro A B C D
  unfold Hexagonators.shuffleTwoTwoA Hexagonators.shuffleTwoTwoB
  refine IsEqToHom.ext ?_ ?_ <;>
    repeat' first
      | with_reducible exact isEqToHom_id _
      | with_reducible exact isEqToHom_refl _
      | with_reducible exact isEqToHom_associator _ _ _
      | with_reducible exact isEqToHom_leftUnitor _
      | with_reducible exact isEqToHom_rightUnitor _
      | with_reducible apply IsEqToHom.comp
      | with_reducible apply IsEqToHom.whiskerLeft
      | with_reducible apply IsEqToHom.whiskerRight
      | with_reducible apply IsEqToHom.bicategoricalComp
      | with_reducible apply IsEqToHom.inv
      | with_reducible apply IsEqToHom.trans
      | with_reducible apply IsEqToHom.symm
      | with_reducible apply IsEqToHom.whiskerLeftIso
      | with_reducible apply IsEqToHom.whiskerRightIso
      | with_reducible apply isEqToHom_tensorHomIso
      | with_reducible exact isEqToHom_tensorIdIso _ _
      | with_reducible exact isEqToHom_tensorator _ _ _ _
      | with_reducible exact isEqToHom_assocNat _ _ _
      | with_reducible exact isEqToHom_assocInvNat _ _ _
      | with_reducible exact isEqToHom_assocUnitIso _ _ _
      | with_reducible exact isEqToHom_assocCounitIso _ _ _
      | with_reducible exact isEqToHom_pentagonator _ _ _ _
      | with_reducible exact isEqToHom_bNat _ _
      | with_reducible exact isEqToHom_hexR _ _ _
      | with_reducible exact isEqToHom_hexS _ _ _
      | with_reducible apply isEqToHom_tensorLeftIso3
      | with_reducible apply isEqToHom_tensorRightIso3
      | with_reducible apply isEqToHom_whiskerTensorLeft
      | with_reducible apply isEqToHom_whiskerTensorRight
      | with_reducible exact isEqToHom_tensorInterchange _ _
      | with_reducible exact isEqToHom_conjApp _ _ _ _
      | with_reducible exact isEqToHom_leftMate _ _ _ _
      | with_reducible exact isEqToHom_rightMate _ _ _ _
      | with_reducible_and_instances exact isEqToHom_refl _
      | with_reducible_and_instances apply IsEqToHom.trans
      | with_reducible_and_instances apply IsEqToHom.whiskerLeftIso
      | with_reducible_and_instances apply IsEqToHom.whiskerRightIso

end CategoryTheory.CatCartesian
