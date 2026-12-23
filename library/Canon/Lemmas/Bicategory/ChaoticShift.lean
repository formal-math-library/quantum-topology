/-
A symmetric monoidal bicategory whose identity 1-cells are not strictly neutral: the chaotic
bicategory of the natural numbers under a shifted sum.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.Bicategory.ChaoticSymmetric

/-!
# A symmetric monoidal bicategory whose identity 1-cells are not neutral

The chaotic bicategory of a type with a product and an element `1` has the elements as 1-cells,
composed by the product, and one 2-cell between any two 1-cells; no law of the product is used.
For the natural numbers with the product `x ⋆ y = x + y + 1` and the element `0` the composite
of two identity 1-cells is the 1-cell `1`, which is not an identity 1-cell. A test in this
bicategory sees whether a pasting carries an identity 1-cell too many.

* `ChaoticSymmetric.ShiftNat`: the natural numbers with `x ⋆ y = x + y + 1` and the element `0`.
* `ChaoticSymmetric.shiftSym`: its chaotic bicategory as a symmetric monoidal bicategory.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.ChaoticSymmetric

/-- The natural numbers with the product `x ⋆ y = x + y + 1` and the element `0` in the place of
a unit, which is not neutral: `0 ⋆ 0 = 1`. -/
structure ShiftNat where
  /-- The underlying natural number. -/
  as : ℕ

namespace ShiftNat

instance : Mul ShiftNat := ⟨fun x y => ⟨x.as + y.as + 1⟩⟩

instance : One ShiftNat := ⟨⟨0⟩⟩

/-- The product is the sum shifted by one. -/
theorem mul_as (x y : ShiftNat) : (x * y).as = x.as + y.as + 1 :=
  rfl

/-- The chosen element is `0`. -/
theorem one_as : (1 : ShiftNat).as = 0 :=
  rfl

end ShiftNat

/-- The chaotic bicategory of `ShiftNat` as a symmetric monoidal bicategory: one object, the
natural numbers as 1-cells, composed by `x ⋆ y = x + y + 1`, and one 2-cell between any two
1-cells. The tensor product of two 1-cells is the first of them, and the components of the
associator, the unitors and the braiding are the 1-cell `0`. -/
def shiftSym : SymMonBicat.{0, 0, 0} where
  carrier := MonoidalSingleObj (ChaoticMonoid ShiftNat)
  monoidal :=
    { toTensorAssociator := assoc (fun x _ => x) 1
      pentagonator := pentagonator _ _
      associahedron := associahedron _ _
      tensorUnit := unit _ _
      twoUnitors := twoUnitors _ _
      unitPrism₂ := fun _ _ _ => twoCell_eq _ _
      unitPrism₃ := fun _ _ _ => twoCell_eq _ _ }
  sylleptic := (sm _ _ 1).toSyllepticMonoidalBicategory
  isSymmetric := (sm _ _ 1).symmetric

/-- The composite of two identity 1-cells of `shiftSym` is the 1-cell `1`, and an identity
1-cell is the 1-cell `0`. -/
theorem shiftSym_id_comp_id (X : shiftSym.carrier) :
    (elt (𝟙 X ≫ 𝟙 X)).as = 1 ∧ (elt (𝟙 X)).as = 0 :=
  ⟨rfl, rfl⟩

end CategoryTheory.Bicategory.ChaoticSymmetric
