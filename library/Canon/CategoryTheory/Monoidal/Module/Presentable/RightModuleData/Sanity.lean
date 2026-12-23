import Canon.CategoryTheory.Monoidal.Module.Presentable.RightModuleData
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

universe w v u v₁ v₂ u₁ u₂

namespace CategoryTheory.PrRightModuleDataSanity

open MonoidalCategory MonoidalCategory.MonoidalRightAction Pr

/-- The source-direction associator of a monoidal category acting on itself is the associator
`α_ x y z : (x ⊗ y) ⊗ z ≅ x ⊗ (y ⊗ z)` itself, not its inverse (Mathlib's self-action has
`αᵣ x y z = (α_ x y z).symm`).
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
theorem rightModuleData_selfAction_assoc (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (x y z : C) :
    ((rightModuleData_equiv_monoidalRightAction C C).symm inferInstance).assoc x y z = α_ x y z :=
  rfl

/-- The unit constraint of a monoidal category acting on itself is the right unitor.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
theorem rightModuleData_selfAction_unit (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (x : C) : ((rightModuleData_equiv_monoidalRightAction C C).symm inferInstance).unit x = ρ_ x :=
  rfl

/-- The printed case: a tensor category `A` of `Pr k` acting on itself; the source-direction
associator is `α_`.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
theorem rightModuleData_selfAction_assoc_pr {k : Type w} [CommRing k] (A : Pr.{w, v, u} k)
    [MonoidalCategory A] [IsTensorCategory k A] (x y z : A) :
    ((rightModuleData_equiv_monoidalRightAction A A).symm inferInstance).assoc x y z = α_ x y z :=
  rfl

/-- The Mathlib associativity constraint of the action given by right module data `D` is the
inverse of `D.assoc`, and its unit constraint is `D.unit`.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
theorem toMonoidalRightAction_actionAssocIso {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
    {M : Type u₂} [Category.{v₂} M] (D : RightModuleData A M) (m : M) (a b : A) :
    (rightModuleData_equiv_monoidalRightAction A M D).actionAssocIso m a b = (D.assoc m a b).symm ∧
      (rightModuleData_equiv_monoidalRightAction A M D).actionUnitIso m = D.unit m :=
  ⟨rfl, rfl⟩

/-- Round trip on the source side: right module data to a Mathlib action and back.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
theorem ofMonoidalRightAction_toMonoidalRightAction {A : Type u₁} [Category.{v₁} A]
    [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M] (D : RightModuleData A M) :
    RightModuleData.ofMonoidalRightAction D.toMonoidalRightAction = D :=
  (rightModuleData_equiv_monoidalRightAction A M).left_inv D

/-- Round trip on the Mathlib side: a Mathlib right action to right module data and back.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
theorem toMonoidalRightAction_ofMonoidalRightAction {A : Type u₁} [Category.{v₁} A]
    [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M] (R : MonoidalRightAction A M) :
    (RightModuleData.ofMonoidalRightAction R).toMonoidalRightAction = R :=
  (rightModuleData_equiv_monoidalRightAction A M).right_inv R

/-- Every right module data comes from a Mathlib right action (the unit triangle is needed:
without it the right unitor of `ModuleCat ℚ` twisted by `-1` would be a counterexample).
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
theorem exists_monoidalRightAction {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
    {M : Type u₂} [Category.{v₂} M] (D : RightModuleData A M) :
    ∃ R : MonoidalRightAction A M, RightModuleData.ofMonoidalRightAction R = D :=
  ⟨_, (rightModuleData_equiv_monoidalRightAction A M).left_inv D⟩

/-- The same at `ModuleCat ℚ` acting on itself: every right module data on it comes from a Mathlib
right action.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
theorem exists_monoidalRightAction_moduleCat
    (D : RightModuleData (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)) :
    ∃ R : MonoidalRightAction (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ),
      RightModuleData.ofMonoidalRightAction R = D :=
  ⟨D.toMonoidalRightAction, (rightModuleData_equiv_monoidalRightAction _ _).left_inv D⟩

end CategoryTheory.PrRightModuleDataSanity

