/-
A symmetric monoidal bicategory in which the inverses of the structure 1-cells are different
letters.
-/
import Canon.Lemmas.Bicategory.ChaoticLetters

/-!
# A symmetric monoidal bicategory whose inverse structure 1-cells are letters

The mirror image of `ChaoticSymmetric.lettersSymMonBicat`: again the 1-cells are the words in
letters, the tensor product concatenates them and there is one 2-cell between any two words, but
now the letters `a`, `l`, `r`, `chi` are the components of the other halves of the adjoint
equivalences, and the components that were letters are empty words.

* `ChaoticSymmetric.inverseLettersSymMonBicat`: this symmetric monoidal bicategory.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ChaoticSymmetric

/-- The symmetric monoidal bicategory of words in letters, with concatenation as tensor product
and the letters `a`, `l`, `r`, `chi` as components of the inverse associator, of the inverse left
unitor, of the right unitor and of the inverse symmetry. -/
def inverseLettersSymMonBicat : SymMonBicat.{0, 0, 0} where
  carrier := MonoidalSingleObj (ChaoticMonoid (FreeMonoid Letter))
  monoidal :=
    { toTensorAssociator := ⟨tensor fun u v => u * v,
        equiv _ _ (fun _ => cell 1) fun _ => cell (FreeMonoid.of Letter.a)⟩
      pentagonator := ⟨fun _ _ _ _ => twoCellIso _ _, fun _ _ _ _ => twoCell_eq _ _⟩
      associahedron := fun _ _ _ _ _ => twoCell_eq _ _
      tensorUnit := ⟨MonoidalSingleObj.star _,
        equiv _ _ (fun _ => cell 1) fun _ => cell (FreeMonoid.of Letter.l),
        equiv _ _ (fun _ => cell (FreeMonoid.of Letter.r)) fun _ => cell 1⟩
      twoUnitors := ⟨fun _ _ => twoCellIso _ _, fun _ _ => twoCell_eq _ _,
        fun _ _ => twoCellIso _ _, fun _ _ => twoCell_eq _ _, fun _ _ => twoCellIso _ _,
        fun _ _ => twoCell_eq _ _⟩
      unitPrism₂ := fun _ _ _ => twoCell_eq _ _
      unitPrism₃ := fun _ _ _ => twoCell_eq _ _ }
  sylleptic :=
    { braiding := equiv _ _ (fun _ => cell 1) fun _ => cell (FreeMonoid.of Letter.chi)
      hexagonators := ⟨fun _ _ _ => twoCellIso _ _, fun _ _ _ => twoCell_eq _ _,
        fun _ _ _ => twoCellIso _ _, fun _ _ _ => twoCell_eq _ _⟩
      shuffleOneThree := fun _ _ _ _ => twoCell_eq _ _
      shuffleThreeOne := fun _ _ _ _ => twoCell_eq _ _
      shuffleTwoTwo := fun _ _ _ _ => twoCell_eq _ _
      breenPolytope := fun _ _ _ => twoCell_eq _ _
      syllepsis := ⟨fun _ _ => twoCellIso _ _, fun _ _ => twoCell_eq _ _⟩
      compatR := fun _ _ _ => twoCell_eq _ _
      compatS := fun _ _ _ => twoCell_eq _ _ }
  isSymmetric := fun _ _ => twoCell_eq _ _

end CategoryTheory.Bicategory.ChaoticSymmetric
