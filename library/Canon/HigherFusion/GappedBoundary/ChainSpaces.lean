/-
Spaces of chains of endomorphisms and of grids of endomorphisms of an identity.
-/
import Canon.HigherCat.HomSpace
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-!
# Spaces of chains and grids of endomorphisms

In a multiple simplicial space composition in the first direction is recorded by chains. For an
object `y` the chains of composable endomorphisms of `y` form spaces, one for every length; the
same construction at the chains of identities of an object `x` gives the grids of endomorphisms of
the identity of `x`.

## Main definitions

* `HigherFusion.endChainSpace Y y a`: the chains of `a` composable endomorphisms of `y`.
* `HigherFusion.idChain Y y a`: the chain of `a` identities of `y`.
* `HigherFusion.gridSpace X x a b`: the grids of `a` by `b` endomorphisms of the identity of `x`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

section Chains

variable {n : ℕ} (Y : NUpleSimplicialSpace.{u} (n + 1))

/-- The vertices of the `a`-simplices in the first direction of a multiple simplicial space. -/
def chainVertices (a : SimplexCategory) :
    Y.curry.obj (op a) ⟶ ∏ᶜ fun _ : Fin (a.len + 1) => Y.curry.obj (op ⦋0⦌) :=
  Pi.lift fun i => Y.curry.map (SimplexCategory.const ⦋0⦌ a i).op

/-- The chains of `a` composable endomorphisms of the object `y`: the levelwise homotopy fibre of
the map from the `a`-simplices in the first direction to their vertices, over the constant family
at `y`. For `a = 1` this is the space of arrows from `y` to `y`; composition of endomorphisms is
read off these spaces through the Segal condition in the first index.

See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: the fibre over the family at `y` of all `a + 1` vertices, in the path-space model `hoPullback`, as for the spaces of arrows; outside fold Segal spaces the same formula is a default value. -/
def endChainSpace (y : Y.Obj) (a : SimplexCategory) : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (chainVertices Y a) (Pi.lift fun _ => Y.objPoint y)

/-- The chain of identities of the object `y`. -/
def idChain (y : Y.Obj) (a : SimplexCategory) : (endChainSpace Y y a).Obj :=
  SSet.yonedaEquiv (hoPullback.lift
    (a := (Y.objPoint y).app (op (zeroIndex n)) ≫
      (Y.curry.map (SimplexCategory.const a ⦋0⦌ 0).op).app (op (zeroIndex n)))
    (b := 𝟙 Δ[0]) (by
      have h : Y.objPoint y ≫ Y.curry.map (SimplexCategory.const a ⦋0⦌ 0).op ≫
          chainVertices Y a = Pi.lift fun _ => Y.objPoint y := by
        refine Pi.hom_ext _ _ fun i => ?_
        have hi : SimplexCategory.const ⦋0⦌ a i ≫ SimplexCategory.const a ⦋0⦌ 0 = 𝟙 _ :=
          Subsingleton.elim _ _
        simp [chainVertices, ← Functor.map_comp, ← op_comp, hi]
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun t => t.app (op (zeroIndex n))) h).trans (Category.id_comp _).symm)))

end Chains

section Grids

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 3)) (x : X.Obj)

/-- The grids of `a` by `b` endomorphisms of the identity of `x`: chains of length `b` of
endomorphisms of the chain of `a` identities of `x`. The first index runs along `x`, the second
along its identity. For `a = b = 1` these are the objects of the twofold looping of `X` at `x`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.18
See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: grids of any size, the source's iterated looping being the size one by one; the base of the second looping is the chain of identities, the source's trivial morphism. -/
def gridSpace (a b : SimplexCategory) : NUpleSimplicialSpace.{u} (n + 1) :=
  endChainSpace (endChainSpace X x a) (idChain X x a) b

end Grids

end HigherFusion
