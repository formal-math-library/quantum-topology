import Canon.Bordism.Higher.Framed
import Canon.HigherCat.Core
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.SSet.RealizationVertex

/-!
# The classifying space of a higher category

An `n`-uple simplicial space is, with its internal direction, an `(n + 1)`-fold simplicial set.
Its classifying space, the space obtained by inverting every morphism of every dimension, is the
realisation of the diagonal of that multisimplicial set. Objects give vertices of the diagonal,
and so points of the realisation.

## Main definitions

* `CobordismGeneral.classifyingDiagonal X`: the diagonal simplicial set.
* `CobordismGeneral.classifyingPoint X x`: the point of its realisation given by an object `x`.
* `CobordismGeneral.emptyFramedObject n`: the empty manifold as an object of the framed bordisms.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace CobordismGeneral

open HigherCat HigherBord

/-- The diagonal of the multisimplicial set underlying an `n`-uple simplicial space `X`: its
`m`-simplices are the `m`-simplices of the level `(m, …, m)` of `X`, and an operator acts in all
`n + 1` directions at once. Its realisation is the geometric realisation `|X|`, in which all the
morphisms of `X` are inverted.

See more: lurie-classification-tft-cobordism-hypothesis p.49
Convention: |X| is formed from the diagonal simplicial set, naturally weakly equivalent to the coequaliser of products of simplices; it is defined for every n-uple simplicial space. -/
def classifyingDiagonal {n : ℕ} (X : NUpleSimplicialSpace.{u} n) : SSet.{u} :=
  Functor.diag SimplexCategoryᵒᵖ ⋙
    Functor.uncurry.obj ((Functor.pi' fun _ : Fin n => 𝟭 SimplexCategory).op ⋙ X)

/-- The point of the geometric realisation `|X|` given by an object `x` of `X`, that is the image
of `x` under the structure map to `|X|` of the level `(0, …, 0)` times the product of `0`-simplices
(Notation 2.5.3): an object is a vertex of the diagonal. For the framed bordisms and `x` the empty
manifold it is the canonical base point of their realisation (Example 2.5.6).

See more: lurie-classification-tft-cobordism-hypothesis p.49
Convention: for any object x of any n-uple simplicial space it is the structure map of |X| on the level (0, …, 0), |X| formed from the diagonal; the base point ∗ of the bordisms is its value at the empty object, here of the framed bordisms. -/
noncomputable def classifyingPoint {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (x : X.Obj) :
    SSet.toTop.obj (classifyingDiagonal X) :=
  SSet.toTopVertex (classifyingDiagonal X) x

/-- The empty manifold as an object of the `n`-framed bordisms: the base point of their
geometric realisation and the unit of disjoint union.

See more: lurie-classification-tft-cobordism-hypothesis p.49
See more: calaque-scheimbauer-infinity-n-cobordisms p.52
Convention: the empty submanifold carries the interval from 0 to 1 in every direction, as does the point. -/
noncomputable def emptyFramedObject (n : ℕ) :
    NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ)) :=
  PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n

end CobordismGeneral
