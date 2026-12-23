/-
Symmetric monoidal bicategories with arbitrary structure 1-cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.Bicategory.ChaoticSymmetric

/-!
# Symmetric monoidal bicategories with arbitrary structure 1-cells

In the chaotic bicategory of a monoid all laws of a symmetric monoidal bicategory hold, whatever
the tensor product of 1-cells and the eight structure 1-cells are: the associator, the two unitors
and the braiding with their adjoint inverses.  So maps that preserve all of them but one can be
written down.

## Main definitions

* `ChaoticSymmetric.StructureCell`: the names of the eight structure 1-cells.
* `ChaoticSymmetric.symMonBicat t c`: the symmetric monoidal bicategory with tensor product `t` of
  1-cells and with structure 1-cells `c`.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.ChaoticSymmetric

/-- The structure 1-cells of a symmetric monoidal bicategory. -/
inductive StructureCell
  /-- The associator. -/
  | a
  /-- The inverse associator. -/
  | a'
  /-- The left unitor. -/
  | l
  /-- The inverse left unitor. -/
  | l'
  /-- The right unitor. -/
  | r
  /-- The inverse right unitor. -/
  | r'
  /-- The braiding. -/
  | b
  /-- The inverse braiding. -/
  | b'
  deriving DecidableEq

variable {M : Type} [Mul M] [One M]

/-- The symmetric monoidal bicategory with one object, whose 1-cells are the elements of `M` with
one 2-cell between any two, with tensor product `t` of 1-cells and with structure 1-cells `c`. -/
def symMonBicat (t : M → M → M) (c : StructureCell → M) : SymMonBicat.{0, 0, 0} where
  carrier := MonoidalSingleObj (ChaoticMonoid M)
  monoidal :=
    { tensor := tensor t
      associator := equiv _ _ (fun _ => cell (c .a)) fun _ => cell (c .a')
      pentagonator := ⟨fun _ _ _ _ => twoCellIso _ _, fun _ _ _ _ => twoCell_eq _ _⟩
      associahedron := fun _ _ _ _ _ => twoCell_eq _ _
      tensorUnit := ⟨MonoidalSingleObj.star _,
        equiv _ _ (fun _ => cell (c .l)) fun _ => cell (c .l'),
        equiv _ _ (fun _ => cell (c .r)) fun _ => cell (c .r')⟩
      twoUnitors := ⟨fun _ _ => twoCellIso _ _, fun _ _ => twoCell_eq _ _,
        fun _ _ => twoCellIso _ _, fun _ _ => twoCell_eq _ _, fun _ _ => twoCellIso _ _,
        fun _ _ => twoCell_eq _ _⟩
      unitPrism₂ := fun _ _ _ => twoCell_eq _ _
      unitPrism₃ := fun _ _ _ => twoCell_eq _ _ }
  sylleptic :=
    { braiding := equiv _ _ (fun _ => cell (c .b)) fun _ => cell (c .b')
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
