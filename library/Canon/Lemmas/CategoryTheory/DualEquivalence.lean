/-
Left duals give an equivalence of the opposite of a rigid category with the category.
-/
import Canon.Lemmas.CategoryTheory.DoubleDualIso
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# The equivalence given by left duals

In a rigid monoidal category `X ↦ ᘁX` is an equivalence from the opposite category to the
category, with inverse `X ↦ Xᘁ` (`CategoryTheory.leftDualEquivalence`): the isomorphisms
`(ᘁX)ᘁ ≅ X` and `ᘁ(Xᘁ) ≅ X` are natural. It turns tensoring on the right with `Z` into
tensoring on the left with `ᘁZ` (`CategoryTheory.tensorRightOpLeftDualIso`).
-/

universe v u

namespace CategoryTheory

open MonoidalCategory Opposite ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left dual of the right dual of an object is the object: both are left duals of its
right dual. -/
def rightLeftDualIso (X : C) [HasRightDual X] [HasLeftDual (Xᘁ)] : (ᘁ(Xᘁ) : C) ≅ X :=
  leftDualIso (HasLeftDual.exact (Y := Xᘁ)) (HasRightDual.exact (X := X))

/-- The isomorphism `ᘁ(Xᘁ) ≅ X` is natural in `X`. -/
theorem rightLeftDualIso_hom_naturality {X Y : C} [HasRightDual X] [HasRightDual Y]
    [HasLeftDual (Xᘁ)] [HasLeftDual (Yᘁ)] (f : X ⟶ Y) :
    (ᘁ(fᘁ)) ≫ (rightLeftDualIso Y).hom = (rightLeftDualIso X).hom ≫ f :=
  ((areMates_leftAdjointMate (fᘁ)).comp (areMates_leftDualIso_hom _ _)).ext
    ((areMates_leftDualIso_hom _ _).comp (areMates_rightAdjointMate f))
    (by rw [Category.id_comp, Category.comp_id])

variable [RigidCategory C]

variable (C) in
/-- `X ↦ ᘁX`, as a functor from the opposite of a rigid category to the category. -/
@[simps]
def opLeftDual : Cᵒᵖ ⥤ C where
  obj X := ᘁX.unop
  map f := ᘁf.unop
  map_id _ := leftAdjointMate_id
  map_comp _ _ := comp_leftAdjointMate

variable (C) in
/-- `X ↦ Xᘁ`, as a functor from a rigid category to its opposite. -/
@[simps]
def opRightDual : C ⥤ Cᵒᵖ where
  obj X := op (Xᘁ)
  map f := (fᘁ).op
  map_id _ := congrArg Quiver.Hom.op rightAdjointMate_id
  map_comp _ _ := congrArg Quiver.Hom.op comp_rightAdjointMate

variable (C) in
/-- `X ↦ ᘁX` as an equivalence from the opposite of a rigid category to the category, with
inverse `X ↦ Xᘁ`. -/
def leftDualEquivalence : Cᵒᵖ ≌ C :=
  Equivalence.mk (opLeftDual C) (opRightDual C)
    (NatIso.ofComponents (fun X => (@doubleDualIso _ _ _ X.unop _ (RightRigidCategory.rightDual _)).op) fun f =>
      Quiver.Hom.unop_inj (@doubleDualIso_hom_naturality _ _ _ _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual _) f.unop).symm)
    (NatIso.ofComponents (fun X => @rightLeftDualIso _ _ _ X _ (LeftRigidCategory.leftDual _))
      fun f => @rightLeftDualIso_hom_naturality _ _ _ _ _ _ _ (LeftRigidCategory.leftDual _)
        (LeftRigidCategory.leftDual _) f)

/-- Left duals turn tensoring on the right with `Z` into tensoring on the left with `ᘁZ`. -/
def tensorRightOpLeftDualIso (Z : C) :
    (tensorRight Z).op ⋙ opLeftDual C ≅ opLeftDual C ⋙ tensorLeft (ᘁZ : C) :=
  NatIso.ofComponents (fun X => leftDualTensorIso X.unop Z) fun f =>
    (leftDualTensorIso_hom_natural_left f.unop Z).symm

instance : (opLeftDual C).IsEquivalence :=
  inferInstanceAs (leftDualEquivalence C).functor.IsEquivalence

instance : (opRightDual C).IsEquivalence :=
  inferInstanceAs (leftDualEquivalence C).inverse.IsEquivalence

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

instance : (opLeftDual C).Additive where
  map_add {X Y f g} := by
    change (ᘁ(f.unop + g.unop)) = (ᘁf.unop) + (ᘁg.unop)
    simp [leftAdjointMate]

instance : (opRightDual C).Additive where
  map_add {X Y f g} := Quiver.Hom.unop_inj (by
    change (f + g)ᘁ = fᘁ + gᘁ
    simp [rightAdjointMate])

end Linear

end CategoryTheory
