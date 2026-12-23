/-
A symmetric monoidal bicategory whose structure 1-cells are different letters.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.Bicategory.ChaoticHomData

/-!
# A symmetric monoidal bicategory whose structure 1-cells are letters

In the chaotic bicategory of the free monoid on `ChaoticSymmetric.Letter` the tensor product
concatenates words, the associator, the left unitor, the right unitor and the symmetry have the
components `a`, `l`, `r`, `chi`, and there is one 2-cell between any two words.  So the structure
2-cells can be told apart by their source and their target.

* `ChaoticSymmetric.lettersSymMonBicat`: this symmetric monoidal bicategory.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ChaoticSymmetric

/-- The symmetric monoidal bicategory of words in letters, with concatenation as tensor product
and the letters `a`, `l`, `r`, `chi` as components of the associator, of the left unitor, of the
inverse right unitor and of the symmetry. -/
def lettersSymMonBicat : SymMonBicat.{0, 0, 0} where
  carrier := MonoidalSingleObj (ChaoticMonoid (FreeMonoid Letter))
  monoidal :=
    { toTensorAssociator := assoc (fun u v => u * v) (FreeMonoid.of Letter.a)
      pentagonator := pentagonator _ _
      associahedron := associahedron _ _
      tensorUnit := unitOf _ _ (FreeMonoid.of Letter.l) (FreeMonoid.of Letter.r)
      twoUnitors := ⟨fun _ _ => twoCellIso _ _, fun _ _ => twoCell_eq _ _,
        fun _ _ => twoCellIso _ _, fun _ _ => twoCell_eq _ _, fun _ _ => twoCellIso _ _,
        fun _ _ => twoCell_eq _ _⟩
      unitPrism₂ := fun _ _ _ => twoCell_eq _ _
      unitPrism₃ := fun _ _ _ => twoCell_eq _ _ }
  sylleptic :=
    { braiding := braiding _ _ (FreeMonoid.of Letter.chi)
      hexagonators := hexagonators _ _ _
      shuffleOneThree := fun _ _ _ _ => twoCell_eq _ _
      shuffleThreeOne := fun _ _ _ _ => twoCell_eq _ _
      shuffleTwoTwo := fun _ _ _ _ => twoCell_eq _ _
      breenPolytope := fun _ _ _ => twoCell_eq _ _
      syllepsis := syllepsis _ _ _
      compatR := fun _ _ _ => twoCell_eq _ _
      compatS := fun _ _ _ => twoCell_eq _ _ }
  isSymmetric := fun _ _ => twoCell_eq _ _

end CategoryTheory.Bicategory.ChaoticSymmetric
