import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The additive closure of a preadditive category

`CategoryTheory.AdditiveClosure C` is the category `Mat(C)` of formal direct sums of objects of a
preadditive category `C`, with matrices of morphisms of `C` as morphisms. It is Mathlib's `Mat_ C`,
under the name that the sources use; `CategoryTheory.AdditiveClosure.directSum` is the formal
direct sum of a finite sequence of objects.
-/

universe v u

namespace CategoryTheory

/-- The additive closure `Mat(C)` of a preadditive category `C`: its objects are the finite
families of objects of `C`, read as formal direct sums, and a morphism is a matrix of morphisms of
`C` between the summands; matrices are added entrywise and composed by the rule of matrix
multiplication, with the composition of `C` for the products.

See more: bar-natan-tangles-cobordisms p.10
See more: bar-natan-tangles-cobordisms p.11
Convention: Mathlib's `Mat_ C`, in which the summands are indexed by any finite type (the sum `⊕_{j=1}^m O_j` is indexed by `Fin m`) and the entry `f j i` of `f : M ⟶ N` goes from the summand `j` of the source `M` to the summand `i` of the target `N`, which is the transpose of the layout `F_ij : O_j → O'_i`. -/
abbrev AdditiveClosure (C : Type u) [Category.{v} C] [Preadditive C] : Type (max 1 u) :=
  Mat_ C

/-- The formal direct sum `⊕_{j=1}^m O_j` of a finite sequence of objects, as an object of the
additive closure; the empty sequence gives the empty sum. -/
def AdditiveClosure.directSum {C : Type u} [Category.{v} C] [Preadditive C] {m : ℕ}
    (O : Fin m → C) : AdditiveClosure C :=
  Mat_.mk (Fin m) O

end CategoryTheory
