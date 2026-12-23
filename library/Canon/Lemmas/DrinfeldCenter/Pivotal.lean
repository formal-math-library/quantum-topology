import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.Lemmas.Pivotal.BraidedMate
import Canon.Lemmas.TensorCat.PivotalOfDuals
import Canon.TensorCat.Pivotal

/-!
# The pivotal isomorphism and the half-braidings of the Drinfeld centre

Let `C` be a rigid monoidal category with a pivotal structure `j`.  The dual of an object
`(X, e)` of the Drinfeld centre is `Xᘁ` with the inverse half-braiding bent along the pairing
of `X`.  This file proves that `j X : X ≅ Xᘁᘁ` commutes with the half-braidings of `(X, e)` and
of its double dual, and that the forgetful functor of the centre sends mates, the comparison
`(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` and the comparison of double duals to those of `C`.  These are the facts
behind the pivotal structure of the centre.

The argument for the first statement: the half-braiding `e U : X ⊗ U ⟶ U ⊗ X` is a morphism
between tensor products, and `j` is natural and monoidal, so `e U` followed by `j U ⊗ j X` is
`j X ⊗ j U` followed by the double mate of `e U`.  The mate of `e U` for the tensor product
pairings is the half-braiding of the dual at `Uᘁ`, so its double mate is the half-braiding of
the double dual at `Uᘁᘁ`, and naturality of that half-braiding along `j U` removes `j U`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

open ExactPairing Pivotal

/-- The mate of a morphism `X ⊗ U ⟶ U ⊗ X` for the tensor product pairings is obtained by
bending it first along the pairing of `U` and then along the pairing of `X`. -/
theorem rightMate_tensor_eq_rotate_rotate (X X' U U' : C) [ExactPairing X X'] [ExactPairing U U']
    (m : X ⊗ U ⟶ U ⊗ X) :
    rightMate (X ⊗ U) (U' ⊗ X') (U ⊗ X) (X' ⊗ U') m = rotate X X' (rotate U U' m) := by
  dsimp only [rightMate, rotate]
  rw [tensor_coevaluation, tensor_evaluation]
  monoidal

/-- The inverse of a half-braiding at the dual `U'` of `U` is the half-braiding at `U` bent
along the pairing of `U` with `U'`. -/
theorem HalfBraiding.inv_eq_rotate {X : C} (b : HalfBraiding X) (U U' : C) [ExactPairing U U'] :
    (b.β U').inv = rotate U U' (b.β U).hom := by
  apply Iso.inv_ext
  exact lax_hom_inv_id (fun U => (b.β U).hom) (fun f => b.naturality f) b.monoidal
    b.β_tensorUnit_hom_eq U U'

/-- The mate of a half-braiding `X ⊗ U ⟶ U ⊗ X` for the tensor product pairings is the inverse
half-braiding at the dual of `U`, bent along the pairing of `X`. -/
theorem HalfBraiding.rightMate_tensor {X : C} (b : HalfBraiding X) (X' U U' : C)
    [ExactPairing X X'] [ExactPairing U U'] :
    rightMate (X ⊗ U) (U' ⊗ X') (U ⊗ X) (X' ⊗ U') (b.β U).hom = rotate X X' (b.β U').inv := by
  rw [rightMate_tensor_eq_rotate_rotate, b.inv_eq_rotate U U']

/-- If an isomorphism `e : X ≅ Y` intertwines two morphisms `X ⊗ U ⟶ U ⊗ X` and
`Y ⊗ U ⟶ U ⊗ Y`, then so does its inverse. -/
theorem Iso.inv_whiskerRight_comm_of_hom {X Y : C} (e : X ≅ Y) {U : C} {b : X ⊗ U ⟶ U ⊗ X}
    {b' : Y ⊗ U ⟶ U ⊗ Y} (h : e.hom ▷ U ≫ b' = b ≫ U ◁ e.hom) :
    e.inv ▷ U ≫ b = b' ≫ U ◁ e.inv := by
  rw [← cancel_epi (e.hom ▷ U), ← cancel_mono (U ◁ e.hom)]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id, h]

section Chosen

variable [RightRigidCategory C]

/-- The mate of a morphism for the chosen duals, as a mate for explicit pairings. -/
theorem rightAdjointMate_eq_rightMate {X Y : C} (f : X ⟶ Y) :
    rightAdjointMate f = rightMate X (Xᘁ : C) Y (Yᘁ : C) f :=
  rfl

/-- The comparison `(X ⊗ Y)ᘁ ⟶ Yᘁ ⊗ Xᘁ` is the mate of the identity of `X ⊗ Y` between the
chosen pairing and the tensor product pairing. -/
theorem rightDualTensorIso_hom_eq_rightMate (X Y : C) :
    (rightDualTensorIso X Y).hom =
      rightMate (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (𝟙 (X ⊗ Y)) :=
  rfl

/-- The comparison `Yᘁ ⊗ Xᘁ ⟶ (X ⊗ Y)ᘁ` is the mate of the identity of `X ⊗ Y` between the
tensor product pairing and the chosen pairing. -/
theorem rightDualTensorIso_inv_eq_rightMate (X Y : C) :
    (rightDualTensorIso X Y).inv =
      rightMate (X ⊗ Y) ((X ⊗ Y)ᘁ : C) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) (𝟙 (X ⊗ Y)) :=
  rfl

/-- The mate of a morphism between tensor products for the chosen duals corresponds, under
the comparisons `Yᘁ ⊗ Xᘁ ≅ (X ⊗ Y)ᘁ`, to its mate for the tensor product pairings: version with
the inverse comparisons. -/
theorem rightDualTensorIso_inv_comp_rightAdjointMate {A B E F : C} (f : A ⊗ B ⟶ E ⊗ F) :
    (rightDualTensorIso E F).inv ≫ rightAdjointMate f =
      rightMate (A ⊗ B) ((Bᘁ : C) ⊗ (Aᘁ : C)) (E ⊗ F) ((Fᘁ : C) ⊗ (Eᘁ : C)) f ≫
        (rightDualTensorIso A B).inv := by
  rw [rightDualTensorIso_inv_eq_rightMate, rightDualTensorIso_inv_eq_rightMate,
    rightAdjointMate_eq_rightMate, ← CenterInduction.rightMate_comp,
    ← CenterInduction.rightMate_comp, Category.comp_id, Category.id_comp]

/-- The mate of a morphism between tensor products for the chosen duals corresponds, under
the comparisons `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, to its mate for the tensor product pairings. -/
theorem rightAdjointMate_comp_rightDualTensorIso_hom {A B E F : C} (f : A ⊗ B ⟶ E ⊗ F) :
    rightAdjointMate f ≫ (rightDualTensorIso A B).hom =
      (rightDualTensorIso E F).hom ≫
        rightMate (A ⊗ B) ((Bᘁ : C) ⊗ (Aᘁ : C)) (E ⊗ F) ((Fᘁ : C) ⊗ (Eᘁ : C)) f := by
  rw [rightDualTensorIso_hom_eq_rightMate, rightDualTensorIso_hom_eq_rightMate,
    rightAdjointMate_eq_rightMate, ← CenterInduction.rightMate_comp,
    ← CenterInduction.rightMate_comp, Category.comp_id, Category.id_comp]

/-- The double mate of a morphism between tensor products for the chosen duals corresponds,
under the comparisons of double duals, to its double mate for the tensor product pairings. -/
theorem rightAdjointMate_rightAdjointMate_comp_doubleDualTensorHom {A B E F : C}
    (f : A ⊗ B ⟶ E ⊗ F) :
    rightAdjointMate (rightAdjointMate f) ≫ doubleDualTensorHom E F =
      doubleDualTensorHom A B ≫
        rightMate ((Fᘁ : C) ⊗ (Eᘁ : C)) (((Eᘁ : C)ᘁ : C) ⊗ ((Fᘁ : C)ᘁ : C))
          ((Bᘁ : C) ⊗ (Aᘁ : C)) (((Aᘁ : C)ᘁ : C) ⊗ ((Bᘁ : C)ᘁ : C))
          (rightMate (A ⊗ B) ((Bᘁ : C) ⊗ (Aᘁ : C)) (E ⊗ F) ((Fᘁ : C) ⊗ (Eᘁ : C)) f) := by
  dsimp only [doubleDualTensorHom]
  rw [← Category.assoc, ← comp_rightAdjointMate, rightDualTensorIso_inv_comp_rightAdjointMate,
    comp_rightAdjointMate, Category.assoc, Category.assoc,
    rightAdjointMate_comp_rightDualTensorIso_hom]

variable [PivotalCategoryB C]

/-- In a pivotal category, a morphism between tensor products followed by the tensor product
of two pivotal isomorphisms is the tensor product of two pivotal isomorphisms followed by its
double mate for the tensor product pairings. -/
theorem PivotalCategoryB.comp_tensorHom_pivotalIso {A B E F : C} (f : A ⊗ B ⟶ E ⊗ F) :
    f ≫ ((pivotalIso E).hom ⊗ₘ (pivotalIso F).hom) =
      ((pivotalIso A).hom ⊗ₘ (pivotalIso B).hom) ≫
        rightMate ((Fᘁ : C) ⊗ (Eᘁ : C)) (((Eᘁ : C)ᘁ : C) ⊗ ((Fᘁ : C)ᘁ : C))
          ((Bᘁ : C) ⊗ (Aᘁ : C)) (((Aᘁ : C)ᘁ : C) ⊗ ((Bᘁ : C)ᘁ : C))
          (rightMate (A ⊗ B) ((Bᘁ : C) ⊗ (Aᘁ : C)) (E ⊗ F) ((Fᘁ : C) ⊗ (Eᘁ : C)) f) := by
  rw [← pivotalIso_tensor, ← pivotalIso_tensor, ← Category.assoc, pivotalIso_naturality,
    Category.assoc, Category.assoc, rightAdjointMate_rightAdjointMate_comp_doubleDualTensorHom]

/-- Let `X` carry a half-braiding `b`, its dual a half-braiding `b'` whose components are the
inverse components of `b` bent along the pairing of `X`, and its double dual a half-braiding
`b''` obtained from `b'` in the same way.  Then the pivotal isomorphism `X ≅ Xᘁᘁ` commutes with
`b` and `b''`. -/
theorem HalfBraiding.pivotalIso_hom_comm {X : C} (b : HalfBraiding X)
    (b' : HalfBraiding (Xᘁ : C)) (b'' : HalfBraiding ((Xᘁ : C)ᘁ : C))
    (h' : ∀ U : C, (b'.β U).hom = rotate X (Xᘁ : C) (b.β U).inv)
    (h'' : ∀ U : C, (b''.β U).hom = rotate (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (b'.β U).inv) (U : C) :
    (PivotalCategoryB.pivotalIso X).hom ▷ U ≫ (b''.β U).hom =
      (b.β U).hom ≫ U ◁ (PivotalCategoryB.pivotalIso X).hom := by
  have h := PivotalCategoryB.comp_tensorHom_pivotalIso (b.β U).hom
  rw [b.rightMate_tensor (Xᘁ : C) U (Uᘁ : C), ← h' (Uᘁ : C),
    b'.rightMate_tensor ((Xᘁ : C)ᘁ : C) (Uᘁ : C) ((Uᘁ : C)ᘁ : C), ← h''] at h
  have n := b''.naturality (PivotalCategoryB.pivotalIso U).hom
  rw [← cancel_mono ((PivotalCategoryB.pivotalIso U).hom ▷ ((Xᘁ : C)ᘁ : C)), Category.assoc, ← n,
    ← Category.assoc, ← tensorHom_def, ← h, tensorHom_def', Category.assoc]

end Chosen

/-- The evaluation of the tensor product of two exact pairings, with every associator and
unitor shown. -/
theorem ExactPairing.tensor_evaluation_eq_comp {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) =
      (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫ Y₂ ◁ ε_ X₁ Y₁ ▷ X₂ ≫
        Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  rw [tensor_evaluation]; monoidal

end CategoryTheory

namespace TensorCat

namespace DrinfeldCenter

open ExactPairing Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The half-braiding of the dual of an object of the centre at the unit object is the canonical
isomorphism. -/
theorem halfBraiding_rightDual_hom_unit (X : DrinfeldCenter C) :
    (halfBraiding (Xᘁ : DrinfeldCenter C) (𝟙_ C)).hom =
      (ρ_ (((forget C).obj X)ᘁ : C)).hom ≫ (λ_ (((forget C).obj X)ᘁ : C)).inv :=
  HalfBraiding.rotate_inv_unit (X := (forget C).obj X) (Sigma.snd X) (((forget C).obj X)ᘁ : C)

/-- The inverse of the half-braiding of the left dual of an object `X` of the centre is the
half-braiding of `X` bent to the left along the pairing of the left dual of the underlying
object with that object. -/
theorem halfBraiding_leftDual_inv_eq_rotateLeft (X : DrinfeldCenter C) (U : C) :
    (halfBraiding (ᘁX : DrinfeldCenter C) U).inv =
      (rotateLeft ((forget C).obj X) (ᘁ((forget C).obj X) : C) (halfBraiding X U).hom :
        U ⊗ (ᘁ((forget C).obj X) : C) ⟶ (ᘁ((forget C).obj X) : C) ⊗ U) :=
  (rotateLeft_eq ((forget C).obj X) (ᘁ((forget C).obj X) : C) (halfBraiding X U).hom).symm

/-- The forgetful functor of the centre sends the mate of a morphism to the mate of the
underlying morphism. -/
theorem forget_map_rightAdjointMate {X Y : DrinfeldCenter C} (f : X ⟶ Y) :
    (forget C).map (fᘁ) = ((forget C).map f)ᘁ := by
  simp only [rightAdjointMate, Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
    forget_map_associator_inv, forget_map_rightUnitor_inv, forget_map_leftUnitor_hom]
  rfl

/-- The forgetful functor of the centre sends the evaluation of the tensor product pairing of
two objects of the centre to the evaluation of the tensor product pairing in `C`. -/
theorem forget_map_tensor_evaluation (X Y : DrinfeldCenter C) :
    (forget C).map (ε_ (X ⊗ Y) ((Yᘁ : DrinfeldCenter C) ⊗ (Xᘁ : DrinfeldCenter C))) =
      ε_ ((forget C).obj X ⊗ (forget C).obj Y) (((forget C).obj Y)ᘁ ⊗ ((forget C).obj X)ᘁ) := by
  rw [tensor_evaluation_eq_comp, tensor_evaluation_eq_comp]
  simp only [Functor.map_comp, forget_map_whiskerLeft, forget_map_whiskerRight,
    forget_map_associator_hom, forget_map_associator_inv, forget_map_leftUnitor_hom]
  rfl

/-- The forgetful functor of the centre sends the comparison `(X ⊗ Y)ᘁ ⟶ Yᘁ ⊗ Xᘁ` to that of
`C`. -/
theorem forget_map_rightDualTensorIso_hom (X Y : DrinfeldCenter C) :
    (forget C).map (rightDualTensorIso X Y).hom =
      (rightDualTensorIso ((forget C).obj X) ((forget C).obj Y)).hom := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq
    (B := (forget C).obj X ⊗ (forget C).obj Y)
    (B' := ((forget C).obj Y)ᘁ ⊗ ((forget C).obj X)ᘁ)
  have hZ := congrArg (forget C).map (PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation
    (X := X ⊗ Y) HasRightDual.exact
    (ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := (Xᘁ : DrinfeldCenter C))
      (Y₂ := (Yᘁ : DrinfeldCenter C))))
  have hC := PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation
    (X := (forget C).obj X ⊗ (forget C).obj Y) HasRightDual.exact
    (ExactPairing.tensor (X₁ := (forget C).obj X) (X₂ := (forget C).obj Y)
      (Y₁ := ((forget C).obj X)ᘁ) (Y₂ := ((forget C).obj Y)ᘁ))
  rw [Functor.map_comp, forget_map_whiskerRight] at hZ
  erw [forget_map_tensor_evaluation] at hZ
  exact hZ.trans hC.symm

/-- The forgetful functor of the centre sends the comparison `Yᘁ ⊗ Xᘁ ⟶ (X ⊗ Y)ᘁ` to that of
`C`. -/
theorem forget_map_rightDualTensorIso_inv (X Y : DrinfeldCenter C) :
    (forget C).map (rightDualTensorIso X Y).inv =
      (rightDualTensorIso ((forget C).obj X) ((forget C).obj Y)).inv := by
  have h := congrArg (forget C).map (rightDualTensorIso X Y).hom_inv_id
  rw [Functor.map_comp, CategoryTheory.Functor.map_id, forget_map_rightDualTensorIso_hom] at h
  exact Iso.inv_ext' h

/-- The forgetful functor of the centre sends the comparison of double duals
`(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` to that of `C`. -/
theorem forget_map_doubleDualTensorHom (X Y : DrinfeldCenter C) :
    (forget C).map (doubleDualTensorHom X Y) =
      doubleDualTensorHom ((forget C).obj X) ((forget C).obj Y) := by
  dsimp only [doubleDualTensorHom]
  rw [Functor.map_comp, forget_map_rightAdjointMate, forget_map_rightDualTensorIso_inv,
    forget_map_rightDualTensorIso_hom]
  rfl

variable [PivotalCategoryB C]

/-- The pivotal isomorphism of the underlying object commutes with the half-braidings of an
object of the centre and of its double dual. -/
theorem pivotalIso_hom_comm (X : DrinfeldCenter C) (U : C) :
    (PivotalCategoryB.pivotalIso ((forget C).obj X)).hom ▷ U ≫
        (halfBraiding ((Xᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) U).hom =
      (halfBraiding X U).hom ≫ U ◁ (PivotalCategoryB.pivotalIso ((forget C).obj X)).hom :=
  HalfBraiding.pivotalIso_hom_comm (X := (forget C).obj X) (Sigma.snd X)
    (Sigma.snd (Xᘁ : DrinfeldCenter C)) (Sigma.snd ((Xᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C))
    (fun _ => rfl) (fun _ => rfl) U

/-- The inverse pivotal isomorphism of the underlying object commutes with the half-braidings
of the double dual of an object of the centre and of the object. -/
theorem pivotalIso_inv_comm (X : DrinfeldCenter C) (U : C) :
    (PivotalCategoryB.pivotalIso ((forget C).obj X)).inv ▷ U ≫ (halfBraiding X U).hom =
      (halfBraiding ((Xᘁ : DrinfeldCenter C)ᘁ : DrinfeldCenter C) U).hom ≫
        U ◁ (PivotalCategoryB.pivotalIso ((forget C).obj X)).inv :=
  Iso.inv_whiskerRight_comm_of_hom _ (pivotalIso_hom_comm X U)

end DrinfeldCenter

end TensorCat
