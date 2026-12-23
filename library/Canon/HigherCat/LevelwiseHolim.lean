import Canon.HigherCat.NUple
import Canon.Lemmas.HigherCat.CoherentNat
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Homotopy limits of diagrams of n-uple simplicial spaces

The homotopy limit of a small diagram of n-uple simplicial spaces is taken level by level, by
the cobar construction: at a multi-index it is the simplicial set of homotopy coherent natural
transformations from the point to the diagram of the levels at that multi-index.  When all
levels are Kan complexes this is the derived limit.

## Main definitions

* `HigherCat.levelwiseHolim X`: the homotopy limit of `X`.
* `HigherCat.levelwiseHolim.π X j`: its projection to `X j`.

The map into the homotopy limit given by a strict cone is in `Canon.HigherCat.LevelwiseHolim.Cone`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {n : ℕ} {J : Type} [SmallCategory J]

/-- The cobar construction `C(∗, J, X)` of a diagram `X` of n-uple simplicial spaces: its level
at a multi-index `K` is the simplicial set of homotopy coherent natural transformations from the
constant diagram at the point to `j ↦ (X j)_K`, and a morphism of multi-indices acts by
postcomposition.  It is the model of the homotopy limit for diagrams whose levels are Kan
complexes.  A vertex
of a level is thus a point of each `(X j)_K`, a path in `(X j')_K` for each `j ⟶ j'` and coherent
higher homotopies for the chains.

Original citation: Riehl (2014), Categorical homotopy theory, p.65.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definitions 19.5 and 19.6; Cordier, Porter, Homotopy coherent category theory, Definition 1.1
Original citation: Riehl (2014), Categorical homotopy theory, p.109.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 10.2, Lemma 19.7; Lurie, Kerodon
Convention: taken level by level, as in M = sSet with the point as weight; used as the homotopy limit, which it computes for diagrams whose levels are all Kan complexes. -/
def levelwiseHolim (X : J ⥤ NUpleSimplicialSpace.{u} n) : NUpleSimplicialSpace.{u} n where
  obj K := coherentNat (𝟙_ (J ⥤ SSet.{u})) (X ⋙ (evaluation _ _).obj K)
  map f := coherentNat.postcomp _ (Functor.whiskerLeft X ((evaluation _ _).map f))
  map_id K := by
    rw [CategoryTheory.Functor.map_id, Functor.whiskerLeft_id', coherentNat.postcomp_id]
  map_comp f g := by
    rw [Functor.map_comp, Functor.whiskerLeft_comp, coherentNat.postcomp_comp]

/-- The projection of the homotopy limit to the value at `j`: evaluation at `j`. -/
def levelwiseHolim.π (X : J ⥤ NUpleSimplicialSpace.{u} n) (j : J) :
    levelwiseHolim X ⟶ X.obj j where
  app K := coherentNat.evalAt (F := 𝟙_ (J ⥤ SSet.{u})) j PUnit.unit
  naturality _ _ f := coherentNat.postcomp_evalAt _ _ _

end HigherCat
