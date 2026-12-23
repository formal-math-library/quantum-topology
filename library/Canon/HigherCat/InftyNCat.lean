import Canon.Lemmas.HigherCat.TensorComplete
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The homotopy category of (∞,n)-categories

An (∞,n)-category is a complete n-fold Segal space.  The maps of n-uple simplicial spaces
between complete n-fold Segal spaces are the strict functors; a functor of (∞,n)-categories is
more general, and two functors are identified when they are isomorphic.  The isomorphism
classes of functors are the morphisms of the homotopy category: the category obtained from the
complete n-fold Segal spaces and their strict functors by inverting the levelwise weak homotopy
equivalences.

## Main definitions

* `HigherCat.InftyNCat n`: the category of complete n-fold Segal spaces.
* `HigherCat.levelwiseWeakEquivalences n`: its levelwise weak homotopy equivalences.
-/

universe u

open CategoryTheory Opposite

namespace HigherCat

variable (n : ℕ)

/-- The category of (∞,n)-categories and their strict functors: the complete n-fold Segal
spaces, with all maps of n-uple simplicial spaces between them.

See more: calaque-scheimbauer-infinity-n-cobordisms p.14
Convention: the values are homotopical: the levels are Kan complexes and no Reedy fibrancy is asked. -/
abbrev InftyNCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsCompleteNFoldSegal.{u} (n := n))

/-- The n-uple simplicial space that underlies an (∞,n)-category. -/
abbrev InftyNCat.space {n : ℕ} (E : InftyNCat.{u} n) : NUpleSimplicialSpace.{u} n :=
  E.obj

/-- The levelwise weak homotopy equivalences between complete n-fold Segal spaces: the maps all
of whose levels are weak homotopy equivalences of simplicial sets.  The localisation of
`InftyNCat n` at this class is the homotopy category of (∞,n)-categories, whose morphisms are
the isomorphism classes of functors.

See more: calaque-scheimbauer-infinity-n-cobordisms p.15
See more: calaque-scheimbauer-infinity-n-cobordisms p.8
Convention: between complete n-fold Segal spaces these are the equivalences of (∞,n)-categories. -/
def levelwiseWeakEquivalences : MorphismProperty (InftyNCat.{u} n) :=
  fun _ _ f => ∀ k : Fin n → SimplexCategory, IsWeakEquivalence (f.hom.app (op k))

end HigherCat
