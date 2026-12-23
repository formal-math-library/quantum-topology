import Canon.CategoryTheory.Bicategory.Monoidal.EndUnitBraided
import Canon.Lemmas.Bicategory.ActionDeloopPivotal
import Canon.Lemmas.DouglasReutter.WordsRibbon

/-!
# A linear pivotal 2-category with two objects

The two signs as objects, one 1-endomorphism of each, no 1-morphism between different objects, and
the rational numbers as 2-morphisms: the 2-category of vector spaces graded by the group of order
two, with identity folds and cusps.  The category of 1-endomorphisms of its unit object has one
object and the rational numbers as morphisms.

## Main definitions

* `DouglasReutter.TwoObjects.twoData`: the data of the 2-category.
* `DouglasReutter.TwoObjects.twoBraided`: the braided category of 1-endomorphisms of the unit.
-/

namespace DouglasReutter.TwoObjects

open CategoryTheory Bicategory SemistrictMonoidal ActionDeloop MonoidalOpposite

/-- Two objects, one 1-endomorphism of each, the rational numbers as 2-morphisms. -/
abbrev twoData : TensorData (Multiplicative (ZMod 2)) PUnit ℚ := trivialData _ _ _

/-- The objects: the two signs. -/
abbrev TwoObj : Type := Obj (Multiplicative (ZMod 2)) PUnit ℚ

/-- Parallel 1-morphisms have the same element. -/
theorem cell_exists {x y : TwoObj} (f g : x ⟶ y) : Hom.elt f = Hom.elt g := Subsingleton.elim _ _

/-- The 2-morphisms between two 1-morphisms are the rational numbers. -/
def eltEquiv {x y : TwoObj} (f g : x ⟶ y) : (f ⟶ g) ≃ ℚ where
  toFun := Hom₂.elt
  invFun r := cell r (cell_exists f g)
  left_inv _ := elt_injective rfl
  right_inv _ := rfl

/-- The 2-morphisms form groups. -/
noncomputable instance homAddCommGroup {x y : TwoObj} (f g : x ⟶ y) : AddCommGroup (f ⟶ g) :=
  (eltEquiv f g).addCommGroup

/-- Composition of 2-morphisms is bilinear. -/
noncomputable instance homPreadditive (x y : TwoObj) : Preadditive (x ⟶ y) where
  homGroup := homAddCommGroup
  add_comp _ _ _ _ _ _ := elt_injective (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := elt_injective (mul_add _ _ _)

/-- The 2-morphisms form vector spaces. -/
noncomputable instance homModule {x y : TwoObj} (f g : x ⟶ y) : Module ℚ (f ⟶ g) :=
  (eltEquiv f g).module ℚ

/-- Composition of 2-morphisms is linear. -/
noncomputable instance homLinear (x y : TwoObj) : Linear ℚ (x ⟶ y) where
  homModule := homModule
  smul_comp _ _ _ _ _ _ := elt_injective (mul_assoc _ _ _)
  comp_smul _ _ _ _ _ _ := elt_injective (mul_left_comm _ _ _)

/-- The 1-endomorphisms of the unit object. -/
abbrev TwoEnd : Type := EndMonoidal (monoidal twoData).toGrayMonoid.tensorUnit

/-- The category of 1-endomorphisms of the unit is preadditive. -/
noncomputable instance : Preadditive TwoEnd := inferInstanceAs (Preadditive (_ ⟶ _ : Type))
/-- The category of 1-endomorphisms of the unit is linear. -/
noncomputable instance : Linear ℚ TwoEnd := homLinear _ _

/-- The braided category of 1-endomorphisms of the unit object. -/
abbrev twoBraided : BraidedCategory TwoEnd :=
  @reverseBraiding _ _ _ (monoidal twoData).toGrayMonoid.endUnitInterchangeBraided

end DouglasReutter.TwoObjects
