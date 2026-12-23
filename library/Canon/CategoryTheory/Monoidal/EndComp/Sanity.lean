import Canon.CategoryTheory.Monoidal.EndComp
import Canon.CategoryTheory.Monoidal.TensorCategory.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Order.Monotone.Basic

/-!
# Tests for `CategoryTheory.endofunctorCompMonoidalCategory`

* The data: `F ⊗ G` is `X ↦ F (G X)`, the unit is the identity functor, the tensor product of
  two natural transformations is their horizontal composition, and the associativity and unit
  constraints have identity components.
* Comparison with Mathlib: it is `CategoryTheory.endofunctorMonoidalCategory` with the two
  factors of every tensor product exchanged. So it is the monoidal opposite of Mathlib's.
* Example: on the ordered set `ℕ`, seen as a category, the endofunctors `n ↦ n + 1` and
  `n ↦ 2 n` have the tensor products `n ↦ 2 n + 1` and `n ↦ 2 (n + 1)`, which differ: the
  tensor product is not commutative, and the order of the factors matters.
* The additive, the left exact, the right exact and the exact endofunctors of a preadditive
  category with finite limits and colimits (an abelian category, for one) each contain the unit
  and are closed under the tensor product, so each of these full subcategories is monoidal.
-/

namespace CategoryTheory

namespace EndComp

open MonoidalCategory Limits

universe v u

section Data

variable {C : Type u} [Category.{v} C]

attribute [local instance] endofunctorCompMonoidalCategory

/-- The tensor product of `F` and `G` sends an object `X` to `F (G X)`. -/
theorem tensorObj_obj (F G : C ⥤ C) (X : C) : (F ⊗ G).obj X = F.obj (G.obj X) :=
  rfl

/-- The tensor product of `F` and `G` sends a morphism `f` to `F (G f)`. -/
theorem tensorObj_map (F G : C ⥤ C) {X Y : C} (f : X ⟶ Y) :
    (F ⊗ G).map f = F.map (G.map f) :=
  rfl

/-- The unit object is the identity functor. -/
theorem tensorUnit_eq : 𝟙_ (C ⥤ C) = 𝟭 C :=
  rfl

/-- The tensor product of `α : F ⟶ F'` and `β : G ⟶ G'` is the horizontal composition: its
component at `X` is `α` at `G X` followed by `F'` applied to `β` at `X`. -/
theorem tensorHom_app {F F' G G' : C ⥤ C} (α : F ⟶ F') (β : G ⟶ G') (X : C) :
    (α ⊗ₘ β).app X = α.app (G.obj X) ≫ F'.map (β.app X) :=
  rfl

/-- The same component is `F` applied to `β` at `X` followed by `α` at `G' X`. -/
theorem tensorHom_app' {F F' G G' : C ⥤ C} (α : F ⟶ F') (β : G ⟶ G') (X : C) :
    (α ⊗ₘ β).app X = F.map (β.app X) ≫ α.app (G'.obj X) := by
  rw [tensorHom_app, α.naturality]

/-- The tensor product of `F` with a natural transformation `β` is `F` applied to `β`. -/
theorem whiskerLeft_app (F : C ⥤ C) {G G' : C ⥤ C} (β : G ⟶ G') (X : C) :
    (F ◁ β).app X = F.map (β.app X) :=
  rfl

/-- The tensor product of a natural transformation `α` with `G` is `α` at the values of `G`. -/
theorem whiskerRight_app {F F' : C ⥤ C} (α : F ⟶ F') (G : C ⥤ C) (X : C) :
    (α ▷ G).app X = α.app (G.obj X) :=
  rfl

/-- The associativity constraint `(F ∘ G) ∘ H ⟶ F ∘ (G ∘ H)` has identity components. -/
theorem associator_hom_app (F G H : C ⥤ C) (X : C) :
    (α_ F G H).hom.app X = 𝟙 (F.obj (G.obj (H.obj X))) :=
  rfl

/-- The left unit constraint `id ∘ F ⟶ F` has identity components. -/
theorem leftUnitor_hom_app (F : C ⥤ C) (X : C) : (λ_ F).hom.app X = 𝟙 (F.obj X) :=
  rfl

/-- The right unit constraint `F ∘ id ⟶ F` has identity components. -/
theorem rightUnitor_hom_app (F : C ⥤ C) (X : C) : (ρ_ F).hom.app X = 𝟙 (F.obj X) :=
  rfl

end Data

/-! ### Comparison with Mathlib's monoidal structure on endofunctors -/

section Mathlib

variable (C : Type u) [Category.{v} C]

/-- The tensor product of `F` and `G` is the tensor product of `G` and `F` in Mathlib's monoidal
structure on endofunctors, where the first factor is applied first. -/
theorem tensorObj_eq (F G : C ⥤ C) :
    (endofunctorCompMonoidalCategory C).tensorObj F G =
      (endofunctorMonoidalCategory C).tensorObj G F :=
  rfl

/-- The two structures have the same unit object. -/
theorem tensorUnit_eq_endofunctorMonoidalCategory :
    (endofunctorCompMonoidalCategory C).tensorUnit = (endofunctorMonoidalCategory C).tensorUnit :=
  rfl

/-- The tensor product of `α` and `β` is the tensor product of `β` and `α` in Mathlib's
structure. -/
theorem tensorHom_eq {F F' G G' : C ⥤ C} (α : F ⟶ F') (β : G ⟶ G') :
    (endofunctorCompMonoidalCategory C).tensorHom α β =
      (endofunctorMonoidalCategory C).tensorHom β α :=
  rfl

/-- The associativity constraint is the inverse of Mathlib's for the three functors in the
opposite order. -/
theorem associator_eq (F G H : C ⥤ C) :
    (endofunctorCompMonoidalCategory C).associator F G H =
      ((endofunctorMonoidalCategory C).associator H G F).symm :=
  rfl

/-- The left unit constraint is Mathlib's right unit constraint, and conversely. -/
theorem leftUnitor_eq (F : C ⥤ C) :
    (endofunctorCompMonoidalCategory C).leftUnitor F =
        (endofunctorMonoidalCategory C).rightUnitor F ∧
      (endofunctorCompMonoidalCategory C).rightUnitor F =
        (endofunctorMonoidalCategory C).leftUnitor F :=
  ⟨rfl, rfl⟩

/-- The monoidal category `Endofunctors C`, the monoidal opposite of the endofunctors with
Mathlib's structure, has the same tensor product, unit, and tensor product of morphisms. -/
theorem unmop_endofunctorCategory (X Y : Endofunctors C) {X' Y' : Endofunctors C}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (X ⊗ Y).unmop = (endofunctorCompMonoidalCategory C).tensorObj X.unmop Y.unmop ∧
      (𝟙_ (Endofunctors C)).unmop = (endofunctorCompMonoidalCategory C).tensorUnit ∧
      (f ⊗ₘ g).unmop = (endofunctorCompMonoidalCategory C).tensorHom f.unmop g.unmop :=
  ⟨rfl, rfl, rfl⟩

end Mathlib

/-! ### Endofunctors of the ordered set of natural numbers -/

section Nat

/-- The endofunctor `n ↦ n + 1` of the ordered set `ℕ`. -/
def succ : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun n : ℕ => n + 1) fun _ _ h => Nat.succ_le_succ h

/-- The endofunctor `n ↦ 2 n` of the ordered set `ℕ`. -/
def double : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun n : ℕ => 2 * n) fun _ _ h => Nat.mul_le_mul_left 2 h

/-- The tensor product of `n ↦ n + 1` and `n ↦ 2 n` is `n ↦ 2 n + 1`: it sends `3` to `7`. -/
theorem tensorObj_succ_double_obj :
    ((endofunctorCompMonoidalCategory ℕ).tensorObj succ double).obj 3 = 7 :=
  rfl

/-- The tensor product of `n ↦ 2 n` and `n ↦ n + 1` is `n ↦ 2 (n + 1)`: it sends `3` to `8`. -/
theorem tensorObj_double_succ_obj :
    ((endofunctorCompMonoidalCategory ℕ).tensorObj double succ).obj 3 = 8 :=
  rfl

/-- The tensor product is not commutative. -/
theorem tensorObj_succ_double_ne :
    (endofunctorCompMonoidalCategory ℕ).tensorObj succ double ≠
      (endofunctorCompMonoidalCategory ℕ).tensorObj double succ := by
  intro h
  have h' := congrArg (fun F : ℕ ⥤ ℕ => F.obj 3) h
  exact absurd h' (by decide)

end Nat

/-! ### Additive and exact endofunctors -/

section Exact

variable (C : Type u) [Category.{v} C]

attribute [local instance] endofunctorCompMonoidalCategory

/-- The additive endofunctors of a preadditive category contain the unit and are closed under
the tensor product. -/
theorem isMonoidal_additive [Preadditive C] :
    ObjectProperty.IsMonoidal (fun F : C ⥤ C => F.Additive) where
  prop_unit := (inferInstance : (𝟭 C).Additive)
  prop_tensor F G hF hG := by
    have := hF
    have := hG
    exact (inferInstance : (G ⋙ F).Additive)

/-- The left exact endofunctors, those which preserve finite limits, contain the unit and are
closed under the tensor product. -/
theorem isMonoidal_preservesFiniteLimits :
    ObjectProperty.IsMonoidal (fun F : C ⥤ C => PreservesFiniteLimits F) where
  prop_unit := (inferInstance : PreservesFiniteLimits (𝟭 C))
  prop_tensor F G hF hG := by
    have hF' : PreservesFiniteLimits F := hF
    have hG' : PreservesFiniteLimits G := hG
    exact comp_preservesFiniteLimits G F

/-- The right exact endofunctors, those which preserve finite colimits, contain the unit and are
closed under the tensor product. -/
theorem isMonoidal_preservesFiniteColimits :
    ObjectProperty.IsMonoidal (fun F : C ⥤ C => PreservesFiniteColimits F) where
  prop_unit := (inferInstance : PreservesFiniteColimits (𝟭 C))
  prop_tensor F G hF hG := by
    have hF' : PreservesFiniteColimits F := hF
    have hG' : PreservesFiniteColimits G := hG
    exact comp_preservesFiniteColimits G F

/-- The exact endofunctors, those which preserve finite limits and finite colimits, contain the
unit and are closed under the tensor product. -/
theorem isMonoidal_exact :
    ObjectProperty.IsMonoidal
      (fun F : C ⥤ C => PreservesFiniteLimits F ∧ PreservesFiniteColimits F) where
  prop_unit :=
    ⟨(inferInstance : PreservesFiniteLimits (𝟭 C)), (inferInstance : PreservesFiniteColimits (𝟭 C))⟩
  prop_tensor F G hF hG := by
    have hF₁ : PreservesFiniteLimits F := hF.1
    have hF₂ : PreservesFiniteColimits F := hF.2
    have hG₁ : PreservesFiniteLimits G := hG.1
    have hG₂ : PreservesFiniteColimits G := hG.2
    exact ⟨comp_preservesFiniteLimits G F, comp_preservesFiniteColimits G F⟩

end Exact

end EndComp

end CategoryTheory
