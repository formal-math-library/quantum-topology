/-
The cartesian symmetric monoidal bicategory of categories.
-/
import Canon.Lemmas.Bicategory.CatShuffleAxioms
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat

/-!
# The cartesian symmetric monoidal bicategory of categories

The data and the axioms for the exchange of the factors of a product of categories assemble to
the symmetric monoidal bicategory `Cat`.

## Main definitions

* `CategoryTheory.CatCartesian.symMonBicat`: the cartesian symmetric monoidal bicategory `Cat`.
-/

universe v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.CatCartesian

/-- The cartesian symmetric monoidal bicategory of categories: the product of categories, the
terminal category, and the exchange of the factors as the symmetry. -/
@[reducible]
def symMonBicat : SymMonBicat.{max v u, max v u, max (v + 1) (u + 1)} where
  carrier := Cat.{v, u}
  monoidal := monoidalBicategory
  sylleptic :=
    { braiding := braiding
      hexagonators := hexagonators
      shuffleOneThree := shuffleOneThree
      shuffleThreeOne := shuffleThreeOne
      shuffleTwoTwo := shuffleTwoTwo
      breenPolytope := breenPolytope
      syllepsis := syllepsis
      compatR := compatR
      compatS := compatS }
  isSymmetric := symmetric

end CategoryTheory.CatCartesian
