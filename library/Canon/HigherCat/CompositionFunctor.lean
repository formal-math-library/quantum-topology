import Canon.HigherCat.HomSpace
import Canon.HigherCat.NFold
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Localization.Construction

/-!
# Composition functors of a complete (n+1)-fold Segal space

For three objects `x`, `y`, `z` of a complete (n+1)-fold Segal space `X`, the two short edges of
a composition witness give the Segal map from the n-uple simplicial space of composition
witnesses over `(x, y, z)` to the product of the spaces of arrows from `x` to `y` and from `y`
to `z`. It is a weak homotopy equivalence in every level, so it is invertible in the homotopy
category of n-uple simplicial spaces, in which the levelwise weak homotopy equivalences are
inverted. The composition functor is the morphism of this homotopy category from the product to
the space of arrows from `x` to `z` that is the inverse of the Segal map followed by the long
edge of a composition witness.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.levelwiseWeakEquivalences n`: the maps of n-uple simplicial
  spaces that are weak homotopy equivalences in every level.
* `HigherCat.NUpleSimplicialSpace.compEdges X x y z`: the Segal map on composition witnesses.
* `HigherCat.NUpleSimplicialSpace.IsCompositionFunctor X x y z c`: `X` is a complete (n+1)-fold
  Segal space and the morphism `c` of the homotopy category is its composition functor at
  `(x, y, z)`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

/-- The levelwise weak homotopy equivalences of n-uple simplicial spaces: the maps all of whose
levels are weak homotopy equivalences of simplicial sets. The localisation of the n-uple
simplicial spaces at this class is their homotopy category. -/
def levelwiseWeakEquivalences (n : ℕ) : MorphismProperty (NUpleSimplicialSpace.{u} n) :=
  fun _ _ f => ∀ k : (Fin n → SimplexCategory)ᵒᵖ, IsWeakEquivalence (f.app k)

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The Segal map on composition witnesses over three objects `x`, `y`, `z`: it sends a
composition witness to the pair of its first arrow, from `x` to `y`, and its second arrow, from
`y` to `z`. -/
noncomputable def compEdges (x y z : X.Obj) :
    X.compSpace x y z ⟶ X.homSpace x y ⊗ X.homSpace y z :=
  lift (X.compFirst x y z) (X.compSecond x y z)

/-- The composition functor of a complete (n+1)-fold Segal space `X` at three objects `x`,
`y`, `z`, as a property of a morphism `c` of the homotopy category of n-uple simplicial spaces,
the localisation at the levelwise weak homotopy equivalences, from the product of the spaces of
arrows from `x` to `y` and from `y` to `z` to the space of arrows from `x` to `z`: `X` is a
complete (n+1)-fold Segal space, and the class of the Segal map `X.compEdges x y z` followed by
`c` is the class of the map sending a composition witness to its composite arrow, the face `d₁`
of a triangle. The Segal map of a complete (n+1)-fold Segal space is a levelwise weak homotopy
equivalence, so its class is invertible, and `c` is the inverse of that class followed by the
class of the face `d₁`.

See more: standard textbooks
Convention: the source's `n ≥ 1` is `n + 1`; false unless `X` is a complete (n+1)-fold Segal space; a functor is a morphism of the homotopy category of n-uple simplicial spaces (levelwise weak equivalences inverted), where the Segal map has one inverse; fibres are homotopy fibres (`homSpace`, `compSpace`). -/
def IsCompositionFunctor (x y z : X.Obj)
    (c : (levelwiseWeakEquivalences n).Q.obj (X.homSpace x y ⊗ X.homSpace y z) ⟶
      (levelwiseWeakEquivalences n).Q.obj (X.homSpace x z)) : Prop :=
  IsCompleteNFoldSegal X ∧
    (levelwiseWeakEquivalences n).Q.map (X.compEdges x y z) ≫ c =
      (levelwiseWeakEquivalences n).Q.map (X.compComposite x y z)

end NUpleSimplicialSpace

end HigherCat
