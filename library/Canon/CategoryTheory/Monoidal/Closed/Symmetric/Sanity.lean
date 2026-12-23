import Canon.CategoryTheory.Monoidal.Closed.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for `CategoryTheory.ClosedSymmetricMonoidalCategory`

* The internal hom is a functor `F : Cᵒᵖ × C → C`, and there are bijections
  `Hom(X ⊗ Y, Z) ≅ Hom(X, F(Y, Z))` natural in each of the three variables.
* Consequences: `F(𝟙, X) ≅ X`, and the product with a fixed object preserves colimits.
* Examples: sets with the cartesian product, where `F(Y, Z)` is the set of maps `Y → Z` and the
  bijection is currying; modules over a commutative ring with the tensor product, where `F(M, N)`
  is the module of linear maps.
* A symmetric monoidal category that is not closed: the natural numbers under addition as a
  discrete monoidal category.
-/

namespace CategoryTheory

universe v u

open MonoidalCategory MonoidalClosed Opposite

/-! ### The internal hom and the adjunction in three variables -/

section Adjunction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [ClosedSymmetricMonoidalCategory C]

/-- The internal hom functor `F : Cᵒᵖ × C → C` of a closed symmetric monoidal category, in
curried form. -/
def ClosedSymmetricMonoidalCategory.internalHom : Cᵒᵖ ⥤ C ⥤ C :=
  MonoidalClosed.internalHom

/-- Property. The value `F(Y, Z)` of the internal hom functor is the value at `Z` of the right
adjoint of the product with `Y`. -/
theorem ClosedSymmetricMonoidalCategory.internalHom_obj (Y Z : C) :
    (ClosedSymmetricMonoidalCategory.internalHom.obj (op Y)).obj Z = (ihom Y).obj Z :=
  rfl

/-- The bijection `Hom(X ⊗ Y, Z) ≅ Hom(X, F(Y, Z))` of a closed symmetric monoidal category. -/
def ClosedSymmetricMonoidalCategory.homEquiv (X Y Z : C) :
    (X ⊗ Y ⟶ Z) ≃ (X ⟶ (ihom Y).obj Z) where
  toFun f := curry ((β_ Y X).hom ≫ f)
  invFun g := (β_ X Y).hom ≫ uncurry g
  left_inv f := by
    change (β_ X Y).hom ≫ uncurry (curry ((β_ Y X).hom ≫ f)) = f
    rw [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  right_inv g := by
    change curry ((β_ Y X).hom ≫ (β_ X Y).hom ≫ uncurry g) = g
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry]

/-- Property. The bijection `Hom(X ⊗ Y, Z) ≅ Hom(X, F(Y, Z))` is natural in `X`. -/
theorem ClosedSymmetricMonoidalCategory.homEquiv_naturality_left {X X' : C} (f : X' ⟶ X)
    (Y Z : C) (g : X ⊗ Y ⟶ Z) :
    ClosedSymmetricMonoidalCategory.homEquiv X' Y Z (f ▷ Y ≫ g) =
      f ≫ ClosedSymmetricMonoidalCategory.homEquiv X Y Z g := by
  change curry ((β_ Y X').hom ≫ f ▷ Y ≫ g) = f ≫ curry ((β_ Y X).hom ≫ g)
  rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]

/-- Property. The bijection `Hom(X ⊗ Y, Z) ≅ Hom(X, F(Y, Z))` is natural in `Z`. -/
theorem ClosedSymmetricMonoidalCategory.homEquiv_naturality_right (X Y : C) {Z Z' : C}
    (g : X ⊗ Y ⟶ Z) (h : Z ⟶ Z') :
    ClosedSymmetricMonoidalCategory.homEquiv X Y Z' (g ≫ h) =
      ClosedSymmetricMonoidalCategory.homEquiv X Y Z g ≫
        (ClosedSymmetricMonoidalCategory.internalHom.obj (op Y)).map h := by
  change curry ((β_ Y X).hom ≫ g ≫ h) = curry ((β_ Y X).hom ≫ g) ≫ (ihom Y).map h
  rw [← curry_natural_right, Category.assoc]

/-- Property. The bijection `Hom(X ⊗ Y, Z) ≅ Hom(X, F(Y, Z))` is natural in `Y`, on which the
internal hom depends contravariantly. -/
theorem ClosedSymmetricMonoidalCategory.homEquiv_naturality_middle (X : C) {Y Y' : C}
    (k : Y' ⟶ Y) (Z : C) (g : X ⊗ Y ⟶ Z) :
    ClosedSymmetricMonoidalCategory.homEquiv X Y' Z (X ◁ k ≫ g) =
      ClosedSymmetricMonoidalCategory.homEquiv X Y Z g ≫
        (ClosedSymmetricMonoidalCategory.internalHom.map k.op).app Z := by
  change curry ((β_ Y' X).hom ≫ X ◁ k ≫ g) = curry ((β_ Y X).hom ≫ g) ≫ (pre k).app Z
  rw [curry_pre_app, BraidedCategory.braiding_naturality_left_assoc]

/-- Property. The internal hom out of the unit object is the identity: `F(𝟙, X) ≅ X`. -/
def ClosedSymmetricMonoidalCategory.unitIso (X : C) :
    (ClosedSymmetricMonoidalCategory.internalHom.obj (op (𝟙_ C))).obj X ≅ X :=
  MonoidalClosed.unitIsoSelf X

end Adjunction

/-- Property. In a closed symmetric monoidal category the product with a fixed object, being a
left adjoint, preserves colimits. -/
theorem ClosedSymmetricMonoidalCategory.preservesColimits_tensorLeft (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [ClosedSymmetricMonoidalCategory C] (Y : C) :
    Nonempty (Limits.PreservesColimits (tensorLeft Y)) :=
  ⟨inferInstance⟩

/-! ### Examples -/

section Examples

/-- Example. Sets with the cartesian product form a closed symmetric monoidal category. -/
abbrev ClosedSymmetricMonoidalCategory.types : ClosedSymmetricMonoidalCategory (Type u) :=
  inferInstance

/-- Value. On sets the internal hom `F(Y, Z)` is the set of maps from `Y` to `Z`. -/
theorem ClosedSymmetricMonoidalCategory.types_internalHom_obj (Y Z : Type u) :
    (ClosedSymmetricMonoidalCategory.internalHom.obj (op Y)).obj Z = (Y ⟶ Z) :=
  rfl

/-- Value. On sets the bijection `Hom(X × Y, Z) ≅ Hom(X, F(Y, Z))` is currying: it sends `f` to
`x ↦ (y ↦ f (x, y))`. -/
theorem ClosedSymmetricMonoidalCategory.types_homEquiv_apply (X Y Z : Type u)
    (f : X ⊗ Y ⟶ Z) (x : X) (y : Y) :
    ConcreteCategory.hom
        (ConcreteCategory.hom (ClosedSymmetricMonoidalCategory.homEquiv X Y Z f) x) y =
      f (x, y) :=
  rfl

/-- Example. Modules over a commutative ring with the tensor product form a closed symmetric
monoidal category. -/
abbrev ClosedSymmetricMonoidalCategory.moduleCat (R : Type u) [CommRing R] :
    ClosedSymmetricMonoidalCategory (ModuleCat.{u} R) :=
  inferInstance

/-- Value. On modules the internal hom `F(M, N)` is the module of linear maps from `M` to
`N`. -/
theorem ClosedSymmetricMonoidalCategory.moduleCat_internalHom_obj (R : Type u) [CommRing R]
    (M N : ModuleCat.{u} R) :
    (ClosedSymmetricMonoidalCategory.internalHom.obj (op M)).obj N = ModuleCat.of R (M ⟶ N) :=
  rfl

/-- Value. On modules the bijection `Hom(M ⊗ N, P) ≅ Hom(M, F(N, P))` sends `f` to the map
`m ↦ (n ↦ f (m ⊗ n))`. -/
theorem ClosedSymmetricMonoidalCategory.moduleCat_homEquiv_apply (R : Type u) [CommRing R]
    (M N P : ModuleCat.{u} R) (f : M ⊗ N ⟶ P) (m : M) (n : N) :
    ModuleCat.Hom.hom
        (ModuleCat.Hom.hom (ClosedSymmetricMonoidalCategory.homEquiv M N P f) m) n =
      f (m ⊗ₜ[R] n) := by
  change ModuleCat.Hom.hom (ModuleCat.Hom.hom (curry ((β_ N M).hom ≫ f)) m) n = _
  rw [ModuleCat.monoidalClosed_curry]
  change f ((β_ N M).hom (n ⊗ₜ[R] m)) = _
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply]

end Examples

/-! ### A symmetric monoidal category that is not closed -/

section NonExamples

/-- The symmetric monoidal structure of the discrete monoidal category of a commutative
monoid. -/
abbrev discreteSymmetric (M : Type u) [CommMonoid M] : SymmetricCategory (Discrete M) :=
  { (inferInstance : BraidedCategory (Discrete M)) with
    symmetry := fun _ _ => Subsingleton.elim _ _ }

/-- Non-example. The natural numbers under addition, as a discrete symmetric monoidal category,
are not closed: an internal hom `F(1, 0)` would come with a morphism `1 + F(1, 0) ⟶ 0`, that is,
with an equality `1 + n = 0` of natural numbers. -/
theorem ClosedSymmetricMonoidalCategory.isEmpty_discrete_nat :
    IsEmpty (@ClosedSymmetricMonoidalCategory (Discrete (Multiplicative ℕ)) _ _
      (discreteSymmetric (Multiplicative ℕ))) := by
  refine ⟨fun c => ?_⟩
  have h := Discrete.eq_of_hom
    (uncurry (𝟙 ((ihom (Discrete.mk (Multiplicative.ofAdd 1))).obj
      (Discrete.mk (Multiplicative.ofAdd 0)))))
  have h' := congrArg Multiplicative.toAdd h
  change 1 + _ = 0 at h'
  omega

end NonExamples

end CategoryTheory
