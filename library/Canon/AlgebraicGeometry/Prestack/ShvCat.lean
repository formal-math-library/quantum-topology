import Canon.DerivedGeometry.SimplicialQCoh
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.PrLAlgebra
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Sheaves of categories on a prestack

A sheaf of categories on a prestack `Y` gives every affine scheme over `Y` a presentable
infinity-category on which the modules over its functions act, and every map of such schemes an
equivalence of one of these categories with the base change of the other.

## Main definitions

* `ComplementaryLemmas.ModuleFunctor k`: the modules over simplicial algebras, as a functor to the
  commutative algebras among presentable infinity-categories.
* `ComplementaryLemmas.ShvCat Q Y`: the infinity-category of sheaves of categories on `Y`, the part over
  one point of the symmetric monoidal infinity-category `ComplementaryLemmas.shvCatTensor Q Y`.
* `ComplementaryLemmas.shvCatPullback Q f`: pullback along a map `f` of prestacks.
* `ComplementaryLemmas.ShvCat.family L`: the categories of a sheaf of categories `L` at the points of `Y`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas

/-- A commutative algebra among the presentable infinity-categories is a symmetric monoidal
infinity-category, and so a commutative monoid among infinity-categories.  For a family of algebras
this is the diagram that has at a member `A` and the set with `n` points the `n`-th power of `A`,
with the tensor products of `A` as transition functors.

See more: lurie-ha p.293 ; lurie-ha p.710
Convention: composition with the Cartesian structure of 2.4.2.5, which takes algebras to monoids, on the presentable infinity-categories as in 4.8.1.9; here for a whole family of algebras at once. -/
def algebraFamilyDiagram {K : SSet.{u + 1}}
    (g : SSet.uliftFunctor.{u + 2, u + 1}.obj K ⟶
      commutativeAlgebras PrLTensor.proj.{u, u + 1}) :
    SSet.uliftFunctor.{u + 2, u + 1}.obj (K ⊗ NFin.{u + 1}) ⟶ CatInfty.{u + 1} :=
  lift (SSet.uliftFunctor.map (fst K NFin) ≫ g)
      (SSet.uliftFunctor.map (snd K NFin) ≫ NFin.ofULift) ≫
    algebraEval PrLTensor.proj ≫ PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The functor that takes a simplicial commutative `k`-algebra `A` to the infinity-category of all
`A`-modules with its tensor product, and a map of algebras to base change along it, with values in
the commutative algebras among presentable infinity-categories.  It exists, and it is fixed up to
equivalence by the family of symmetric monoidal infinity-categories that it classifies: see
`ComplementaryLemmas.nonempty_moduleFunctor`.

See more: lurie-dag-x p.54 ; gaitsgory-recent-progress-bourbaki p.18
Convention: over any commutative ring k; the algebras are simplicial commutative ones, which present the affine derived schemes of the second source, where the first has E-infinity algebras over a field. -/
structure ModuleFunctor (k : Type u) [CommRing k] where
  /-- The functor. -/
  functor : SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve (SimplicialObject (CommAlgCat.{u} k))) ⟶
    commutativeAlgebras PrLTensor.proj.{u, u + 1}
  /-- It classifies the family of modules over simplicial algebras. -/
  classifies : ∃ e, IsClassifyingEquivalence (algebraFamilyDiagram functor)
    (simplicialModuleFamilyProj k) e

variable {k : Type u} [CommRing k] (Q : ModuleFunctor k)

/-- The total space of the symmetric monoidal infinity-category of sheaves of categories on `Y`:
over a pointed finite set, the families of tuples of module categories at the simplicial points of
`Y` that send every map of points to a coCartesian edge, that is, to an equivalence with the base
change.  The tensor product is formed at each point.

See more: gaitsgory-sheaves-of-categories p.10
Convention: the limit over the affines over Y is taken as the coCartesian sections over the points of Y presented by simplicial algebras. -/
def shvCatTensor (Y : Prestack k) :
    ((ihom (SSet.uliftFunctor.{u + 2, u + 1}.obj (simplicialPointsOf Y))).obj
      (commutativeModules PrLTensor.proj.{u, u + 1}) ⊗ NFin.{u + 2}).Subcomplex :=
  coCartesianSections (commutativeModules.proj PrLTensor.proj.{u, u + 1})
    ((SSet.uliftFunctor.{u + 2, u + 1}.map (simplicialPointsOf.algebra Y) ≫ Q.functor) ▷
      NFin.{u + 2})

/-- The map to pointed finite sets that makes `shvCatTensor Q Y` a symmetric monoidal
infinity-category.

See more: gaitsgory-sheaves-of-categories p.10 -/
abbrev shvCatProj (Y : Prestack k) : (shvCatTensor Q Y : SSet.{u + 2}) ⟶ NFin.{u + 2} :=
  coCartesianSectionsProj (commutativeModules.proj PrLTensor.proj.{u, u + 1})
    ((SSet.uliftFunctor.{u + 2, u + 1}.map (simplicialPointsOf.algebra Y) ≫ Q.functor) ▷
      NFin.{u + 2})

/-- The infinity-category of *sheaves of categories* on a prestack `Y`.  Such a sheaf gives every
point of `Y` over an algebra `A` a presentable infinity-category with an action of the `A`-modules,
and every map of points an equivalence with the base change, with all coherences.  Two sheaves are
equivalent if an invertible edge joins them.

See more: gaitsgory-sheaves-of-categories p.10
Convention: the DG categories of the source are presentable infinity-categories with an action of modules, which makes them stable. -/
abbrev ShvCat (Y : Prestack k) : (shvCatTensor Q Y : SSet.{u + 2}).Subcomplex :=
  underlying (shvCatProj Q Y)

/-- Pullback of sheaves of categories along a map of prestacks, on the symmetric monoidal
infinity-categories: restriction of the families of categories along the map of points. -/
def shvCatRestrict {X Y : Prestack k} (f : X ⟶ Y) :
    (shvCatTensor Q Y : SSet.{u + 2}) ⟶ shvCatTensor Q X :=
  coCartesianSectionsRestrict _ _ (SSet.uliftFunctor.{u + 2, u + 1}.map (simplicialPointsMap f)) ≫
    Subcomplex.homOfLE (le_of_eq (by
      rw [shvCatTensor, ← comp_whiskerRight, ← Category.assoc, ← Functor.map_comp,
        simplicialPointsMap_algebra]))

/-- Pullback lies over pointed finite sets. -/
theorem shvCatRestrict_proj {X Y : Prestack k} (f : X ⟶ Y) :
    shvCatRestrict Q f ≫ shvCatProj Q X = shvCatProj Q Y :=
  coCartesianSectionsRestrict_proj _ _ _

/-- The pullback `f^*` of sheaves of categories along a map `f` of prestacks: the value of `f^* L`
at a point of the source is that of `L` at its image.

See more: gaitsgory-sheaves-of-categories p.18 -/
def shvCatPullback {X Y : Prestack k} (f : X ⟶ Y) :
    (ShvCat Q Y : SSet.{u + 2}) ⟶ ShvCat Q X :=
  underlyingMap (shvCatRestrict Q f) (shvCatRestrict_proj Q f)

variable {Q} in
/-- The family of the categories of a sheaf of categories `L` on `Y`: at a point of `Y` over an
algebra `A`, a presentable infinity-category with an action of the `A`-modules.

See more: gaitsgory-sheaves-of-categories p.10 -/
def ShvCat.family {Y : Prestack k} (L : (ShvCat Q Y : SSet.{u + 2}) _⦋0⦌) :
    SSet.uliftFunctor.{u + 2, u + 1}.obj (simplicialPointsOf Y) ⟶
      commutativeModules PrLTensor.proj.{u, u + 1} :=
  (homVertexEquiv _ _).symm L.1.1.1

end ComplementaryLemmas

end
