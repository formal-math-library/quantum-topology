import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Lines with a shifted tensor product

A braided monoidal category all of whose objects are isomorphic: the objects are the integers,
every space of morphisms is `ℂ` with multiplication as composition, the tensor product of the
objects `m` and `n` is `m + n + 1`, the unit object is `0`, and all structure isomorphisms have
scalar `1`. The tensor product of the unit with itself is the object `1`, not the unit, so a
family of automorphisms of the objects can be multiplicative for the tensor product without being
the identity on the unit; such a family is not natural.
-/

noncomputable section

namespace CategoryTheory

/-- An object of the category of shifted lines: a line with an integer label. -/
structure ShiftedLine where
  /-- The label of the line. -/
  label : ℤ

namespace ShiftedLine

open MonoidalCategory

/-- The category of shifted lines: every space of morphisms is `ℂ`, and composition is
multiplication. -/
instance category : Category ShiftedLine where
  Hom _ _ := ℂ
  id _ := (1 : ℂ)
  comp f g := (f * g : ℂ)
  id_comp f := one_mul (f : ℂ)
  comp_id f := mul_one (f : ℂ)
  assoc f g h := mul_assoc (f : ℂ) g h

/-- The scalar of a morphism. -/
def val {X Y : ShiftedLine} (f : X ⟶ Y) : ℂ := f

/-- The morphism with a given scalar. -/
def ofVal {X Y : ShiftedLine} (z : ℂ) : X ⟶ Y := z

/-- Two morphisms of shifted lines with the same scalar are equal. -/
theorem hom_ext {X Y : ShiftedLine} {f g : X ⟶ Y} (h : val f = val g) : f = g := h

/-- The scalar of the morphism `ofVal z` is `z`. -/
@[simp] theorem val_ofVal {X Y : ShiftedLine} (z : ℂ) : val (ofVal z : X ⟶ Y) = z := rfl
/-- The scalar of an identity morphism is `1`. -/
@[simp] theorem val_id (X : ShiftedLine) : val (𝟙 X) = 1 := rfl
/-- The scalar of a composite is the product of the scalars of the factors. -/
@[simp] theorem val_comp {X Y Z : ShiftedLine} (f : X ⟶ Y) (g : Y ⟶ Z) :
    val (f ≫ g) = val f * val g := rfl

/-- The isomorphism with scalar `z ≠ 0` between any two lines. -/
def isoOfVal {X Y : ShiftedLine} (z : ℂ) (hz : z ≠ 0) : X ≅ Y :=
  ⟨ofVal z, ofVal z⁻¹, hom_ext (mul_inv_cancel₀ hz), hom_ext (inv_mul_cancel₀ hz)⟩

/-- The tensor product of shifted lines: labels `m` and `n` give the label `m + n + 1`, the unit has
label `0`, scalars of morphisms are multiplied, and the structure isomorphisms have scalar `1`. -/
instance monoidalStruct : MonoidalCategoryStruct ShiftedLine where
  tensorObj X Y := ⟨X.label + Y.label + 1⟩
  whiskerLeft _ _ _ f := ofVal (val f)
  whiskerRight f _ := ofVal (val f)
  tensorHom f g := ofVal (val f * val g)
  tensorUnit := ⟨0⟩
  associator _ _ _ := isoOfVal 1 one_ne_zero
  leftUnitor _ := isoOfVal 1 one_ne_zero
  rightUnitor _ := isoOfVal 1 one_ne_zero

/-- The label of a tensor product of shifted lines is the sum of the labels plus one. -/
@[simp] theorem tensorObj_label (X Y : ShiftedLine) : (X ⊗ Y).label = X.label + Y.label + 1 := rfl
/-- The unit object of the shifted lines has label `0`. -/
@[simp] theorem tensorUnit_label : (𝟙_ ShiftedLine).label = 0 := rfl
/-- Whiskering a morphism on the left with a line does not change its scalar. -/
@[simp] theorem val_whiskerLeft (X : ShiftedLine) {Y Z : ShiftedLine} (f : Y ⟶ Z) :
    val (X ◁ f) = val f := rfl
/-- Whiskering a morphism on the right with a line does not change its scalar. -/
@[simp] theorem val_whiskerRight {X Y : ShiftedLine} (f : X ⟶ Y) (Z : ShiftedLine) :
    val (f ▷ Z) = val f := rfl
/-- The scalar of the tensor product of two morphisms is the product of their scalars. -/
@[simp] theorem val_tensorHom {X₁ Y₁ X₂ Y₂ : ShiftedLine} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    val (f ⊗ₘ g) = val f * val g := rfl
/-- The associator of shifted lines has scalar `1`. -/
@[simp] theorem val_associator_hom (X Y Z : ShiftedLine) : val (α_ X Y Z).hom = 1 := rfl
/-- The inverse of the associator of shifted lines has scalar `1`. -/
@[simp] theorem val_associator_inv (X Y Z : ShiftedLine) : val (α_ X Y Z).inv = 1 := inv_one
/-- The left unitor of a shifted line has scalar `1`. -/
@[simp] theorem val_leftUnitor_hom (X : ShiftedLine) : val (λ_ X).hom = 1 := rfl
/-- The inverse of the left unitor of a shifted line has scalar `1`. -/
@[simp] theorem val_leftUnitor_inv (X : ShiftedLine) : val (λ_ X).inv = 1 := inv_one
/-- The right unitor of a shifted line has scalar `1`. -/
@[simp] theorem val_rightUnitor_hom (X : ShiftedLine) : val (ρ_ X).hom = 1 := rfl
/-- The inverse of the right unitor of a shifted line has scalar `1`. -/
@[simp] theorem val_rightUnitor_inv (X : ShiftedLine) : val (ρ_ X).inv = 1 := inv_one

/-- The shifted lines form a monoidal category. -/
instance monoidal : MonoidalCategory ShiftedLine where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_left_comm, mul_assoc])
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- The braiding with scalar `1`. -/
instance braided : BraidedCategory ShiftedLine where
  braiding _ _ := isoOfVal 1 one_ne_zero
  braiding_naturality_right _ _ _ _ := hom_ext (by simp [isoOfVal])
  braiding_naturality_left _ _ := hom_ext (by simp [isoOfVal])
  hexagon_forward _ _ _ := hom_ext (by simp [isoOfVal])
  hexagon_reverse _ _ _ := hom_ext (by simp [isoOfVal])

/-- The braiding of two shifted lines has scalar `1`. -/
@[simp] theorem val_braiding_hom (X Y : ShiftedLine) : val (β_ X Y).hom = 1 := rfl

end ShiftedLine

end CategoryTheory

end
