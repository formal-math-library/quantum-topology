import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A one-object monoidal category of rational scalars, with a Frobenius object

The category `ScalarFrobenius.Obj` has one object `pt`, its endomorphisms are the rational numbers,
and both composition and the tensor product of morphisms are multiplication; all structure
isomorphisms are `1`. Its object carries the Frobenius structure `η = 1/2`, `μ = 2`, `Δ = 3`,
`ε = 1/3`, in which unit, product, coproduct and counit are four different scalars. It is a
model in which composites of a monoidal category with a Frobenius object are computed by
arithmetic.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace ScalarFrobenius

/-- The type of objects: a single point. -/
inductive Obj : Type
  | pt

/-- The category with one object whose endomorphisms are `ℚ` under multiplication. -/
instance : Category Obj where
  Hom _ _ := ℚ
  id _ := (1 : ℚ)
  comp f g := (f * g : ℚ)
  id_comp f := one_mul (f : ℚ)
  comp_id f := mul_one (f : ℚ)
  assoc f g h := mul_assoc (f : ℚ) g h

/-- A rational number as a morphism between any two objects. -/
def hom (X Y : Obj) (q : ℚ) : X ⟶ Y := q

/-- The rational number of a morphism. -/
def val {X Y : Obj} (f : X ⟶ Y) : ℚ := f

/-- The rational number of the morphism `hom X Y q` is `q`. -/
@[simp] theorem val_hom (X Y : Obj) (q : ℚ) : val (hom X Y q) = q := rfl

/-- A morphism from `X` to `Y` is `hom X Y` of its rational number. -/
@[simp] theorem hom_val {X Y : Obj} (f : X ⟶ Y) : hom X Y (val f) = f := rfl

/-- The rational number of an identity morphism is `1`. -/
@[simp] theorem val_id (X : Obj) : val (𝟙 X) = 1 := rfl

/-- The rational number of a composite is the product of the rational numbers of the factors. -/
@[simp] theorem val_comp {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) : val (f ≫ g) = val f * val g := rfl

/-- A morphism is determined by its rational number. -/
theorem val_injective {X Y : Obj} : Function.Injective (val : (X ⟶ Y) → ℚ) := fun _ _ h => h

/-- The monoidal structure: the tensor product of morphisms is multiplication and all structure
isomorphisms are `1`. -/
instance : MonoidalCategory Obj where
  tensorObj _ _ := .pt
  whiskerLeft _ _ _ f := hom _ _ (val f)
  whiskerRight f _ := hom _ _ (val f)
  tensorUnit := .pt
  associator _ _ _ := ⟨hom _ _ 1, hom _ _ 1, one_mul (1 : ℚ), one_mul (1 : ℚ)⟩
  leftUnitor _ := ⟨hom _ _ 1, hom _ _ 1, one_mul (1 : ℚ), one_mul (1 : ℚ)⟩
  rightUnitor _ := ⟨hom _ _ 1, hom _ _ 1, one_mul (1 : ℚ), one_mul (1 : ℚ)⟩
  id_tensorHom_id _ _ := one_mul (1 : ℚ)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    show (val f₁ * val f₂) * (val g₁ * val g₂) = (val f₁ * val g₁) * (val f₂ * val g₂)
    ring
  associator_naturality f₁ f₂ f₃ := by
    show (val f₁ * val f₂) * val f₃ * 1 = 1 * (val f₁ * (val f₂ * val f₃))
    ring
  leftUnitor_naturality f := by
    show val f * 1 = 1 * val f
    ring
  rightUnitor_naturality f := by
    show val f * 1 = 1 * val f
    ring
  pentagon _ _ _ _ := by
    show (1 : ℚ) * (1 * 1) = 1 * 1
    norm_num
  triangle _ _ := by
    show (1 : ℚ) * 1 = 1
    norm_num

/-- Whiskering a morphism on the left with an object does not change its rational number. -/
@[simp] theorem val_whiskerLeft (X : Obj) {Y Z : Obj} (f : Y ⟶ Z) : val (X ◁ f) = val f := rfl

/-- Whiskering a morphism on the right with an object does not change its rational number. -/
@[simp] theorem val_whiskerRight {X Y : Obj} (f : X ⟶ Y) (Z : Obj) : val (f ▷ Z) = val f := rfl

/-- The rational number of the tensor product of two morphisms is the product of their rational
numbers. -/
@[simp] theorem val_tensorHom {W X Y Z : Obj} (f : W ⟶ X) (g : Y ⟶ Z) :
    val (f ⊗ₘ g) = val f * val g := rfl

/-- The associator has the rational number `1`. -/
@[simp] theorem val_associator_hom (X Y Z : Obj) : val (α_ X Y Z).hom = 1 := rfl

/-- The inverse of the associator has the rational number `1`. -/
@[simp] theorem val_associator_inv (X Y Z : Obj) : val (α_ X Y Z).inv = 1 := rfl

/-- The left unitor has the rational number `1`. -/
@[simp] theorem val_leftUnitor_hom (X : Obj) : val (λ_ X).hom = 1 := rfl

/-- The inverse of the left unitor has the rational number `1`. -/
@[simp] theorem val_leftUnitor_inv (X : Obj) : val (λ_ X).inv = 1 := rfl

/-- The right unitor has the rational number `1`. -/
@[simp] theorem val_rightUnitor_hom (X : Obj) : val (ρ_ X).hom = 1 := rfl

/-- The inverse of the right unitor has the rational number `1`. -/
@[simp] theorem val_rightUnitor_inv (X : Obj) : val (ρ_ X).inv = 1 := rfl

/-- The Frobenius structure `η = 1/2`, `μ = 2`, `Δ = 3`, `ε = 1/3` on the object. -/
instance frobeniusObj : FrobeniusObj Obj.pt where
  one := hom _ _ (1 / 2)
  mul := hom _ _ 2
  counit := hom _ _ (1 / 3)
  comul := hom _ _ 3
  one_mul := by
    show (1 / 2 : ℚ) * 2 = 1
    norm_num
  mul_one := by
    show (1 / 2 : ℚ) * 2 = 1
    norm_num
  mul_assoc := by
    show (2 : ℚ) * 2 = 1 * (2 * 2)
    norm_num
  counit_comul := by
    show (3 : ℚ) * (1 / 3) = 1
    norm_num
  comul_counit := by
    show (3 : ℚ) * (1 / 3) = 1
    norm_num
  comul_assoc := by
    show (3 : ℚ) * 3 = 3 * (3 * 1)
    norm_num
  mul_comul := by
    show (2 : ℚ) * 3 = 3 * (1 * 2)
    norm_num
  mul_comul' := by
    show (2 : ℚ) * 3 = 3 * (1 * 2)
    norm_num

/-- The unit of the Frobenius object `pt` is the rational number `1 / 2`. -/
@[simp] theorem val_one : val η[Obj.pt] = 1 / 2 := rfl

/-- The product of the Frobenius object `pt` is the rational number `2`. -/
@[simp] theorem val_mul : val μ[Obj.pt] = 2 := rfl

/-- The counit of the Frobenius object `pt` is the rational number `1 / 3`. -/
@[simp] theorem val_counit : val ε[Obj.pt] = 1 / 3 := rfl

/-- The coproduct of the Frobenius object `pt` is the rational number `3`. -/
@[simp] theorem val_comul : val Δ[Obj.pt] = 3 := rfl

end ScalarFrobenius
