import Canon.AlgebraicTopology.Quasicategory.Fundamental
import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.AlgebraicTopology.KTheory.Waldhausen.Theory
import Canon.CategoryTheory.InfinityTwo.Functor
import Canon.AlgebraicTopology.Quasicategory.Slice
import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant

/-!
# The free inversion of a simplicial set

For a simplicial set `K` the colimit, over the simplices of `K`, of the nerves of the codiscrete
categories on their vertices receives a map from `K`.  The file defines this map, the colimit with
every edge marked, and the class of the Joyal fibrations of simplicial sets.
-/

universe v u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

namespace SSet

/-- The map from a simplicial set `K` to `codiscreteRealization K`, the colimit of the simplicial
sets `codiscreteSimplex` over the simplices of `K`. An `n`-simplex `x` goes to the image, under the
leg of the colimit at `x`, of the simplex with the vertices `0, …, n` in this order. -/
noncomputable def toFreeInversion (K : SSet.{u}) : K ⟶ codiscreteRealization K where
  app n := TypeCat.ofHom fun x ↦ (colimit.ι (CategoryOfElements.πOp K ⋙ codiscreteSimplex.{u})
    (op (K.elementsMk n x))).app n (yonedaEquiv (codiscreteSimplexι.app n.unop))
  naturality n n' g := by
    ext x
    have hw := colimit.w (CategoryOfElements.πOp K ⋙ codiscreteSimplex.{u})
      (CategoryOfElements.homMk (K.elementsMk n x) (K.elementsMk n' (K.map g x)) g rfl).op
    change (colimit.ι (CategoryOfElements.πOp K ⋙ codiscreteSimplex.{u})
      (op (K.elementsMk n' (K.map g x)))).app n' _ =
        (colimit (CategoryOfElements.πOp K ⋙ codiscreteSimplex.{u})).map g
          ((colimit.ι (CategoryOfElements.πOp K ⋙ codiscreteSimplex.{u})
            (op (K.elementsMk n x))).app n _)
    rw [← hw, NatTrans.comp_app, types_comp_apply, ← NatTrans.naturality_apply]
    congr 1

/-- The simplicial set `codiscreteRealization K` with every edge marked. -/
noncomputable def Marked.freeInversion (K : SSet.{u}) : Marked.{u} :=
  Marked.sharp (codiscreteRealization K)

/-- The maps of simplicial sets with the right lifting property against the monomorphisms that are
categorical equivalences. -/
def joyalFibrations : MorphismProperty SSet.{u} :=
  (MorphismProperty.monomorphisms SSet.{u} ⊓ fun _ _ f ↦ IsWeakCategoricalEquivalence f).rlp

end SSet
