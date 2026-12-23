/-
A symmetric monoidal bicategory with one object and many isomorphic 1-cells: the chaotic
bicategory of the natural numbers under multiplication.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.Bicategory.ChaoticSymmetric

/-!
# The chaotic bicategory of the natural numbers under multiplication

The chaotic bicategory of a type with a product and an element `1` has the elements as 1-cells,
composed by the product, and one 2-cell between any two 1-cells. For the natural numbers under
multiplication any two 1-cells are isomorphic and no two of them are equal, and the composites
and tensor products of the structure 1-cells are the 1-cell `1`. A test in this bicategory sees
whether a 1-cell is reached on the nose or only up to an invertible 2-cell.

* `ChaoticSymmetric.natSym`: this bicategory as a symmetric monoidal bicategory.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.ChaoticSymmetric

/-- The chaotic bicategory of the natural numbers under multiplication as a symmetric monoidal
bicategory: one object, the natural numbers as 1-cells, composed and tensored by the product,
and one 2-cell between any two 1-cells; the structure 1-cells are the 1-cell `1`. -/
abbrev natSym : SymMonBicat.{0, 0, 0} where
  carrier := MonoidalSingleObj (ChaoticMonoid ℕ)
  monoidal :=
    { toTensorAssociator := assoc (fun x y => x * y) 1
      pentagonator := pentagonator _ _
      associahedron := associahedron _ _
      tensorUnit := unit _ _
      twoUnitors := twoUnitors _ _
      unitPrism₂ := fun _ _ _ => twoCell_eq _ _
      unitPrism₃ := fun _ _ _ => twoCell_eq _ _ }
  sylleptic := (sm _ _ 1).toSyllepticMonoidalBicategory
  isSymmetric := (sm _ _ 1).symmetric

end CategoryTheory.Bicategory.ChaoticSymmetric
