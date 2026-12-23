import Canon.HigherCat.HoCat
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.Discrete
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# 0-truncated objects of a homotopy theory

An object `X` of a homotopy theory `D` is 0-truncated when the mapping space from every object
of `D` to `X` is homotopically discrete: each of its path components is weakly contractible.
The 0-truncated objects span a full subcategory `τ≤0 D`, which is an ordinary category, the
part of `D` whose homotopy theory is trivial.

A homotopy theory is taken here as a Segal space: a simplicial space whose levels are Kan
complexes and which satisfies the Segal condition. Its objects are the points of the space of
objects, the mapping space from `A` to `X` is the space of arrows from `A` to `X`, the homotopy
fibre over `(A, X)` of the source and target map, and its homotopy category has the path
components of the mapping spaces as morphisms.

## Main definitions

* `HigherCat.IsHomotopicallyDiscrete K`: the simplicial set `K` is homotopically discrete.
* `HigherCat.IsZeroTruncated D X`: the object `X` of the Segal space `D` is 0-truncated.
* `HigherCat.zeroTruncation D`: the category `τ≤0 D` of the 0-truncated objects of `D`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- A simplicial set `K` is homotopically discrete when each of its path components is weakly
contractible: the map from `K` to the discrete simplicial set on its set of path components
that sends every vertex to its path component is a weak homotopy equivalence.

See more: standard textbooks
Convention: a space is taken as a simplicial set; that each path component is weakly contractible is stated as one condition on the map to the set of path components, which is a weak homotopy equivalence exactly when each of its fibres, the path components, is weakly contractible. -/
def IsHomotopicallyDiscrete (K : SSet.{u}) : Prop :=
  IsWeakEquivalence (discreteHomEquiv.symm (id : SSet.π₀ K → SSet.π₀ K))

/-- An object `X` of a Segal space `D`, regarded as a homotopy theory, is 0-truncated when for
every object `A` of `D` the mapping space from `A` to `X`, the space of arrows from `A` to `X`,
is homotopically discrete: each of its path components is weakly contractible.

See more: schommer-pries-dualizability-low-dimensional p.56
Convention: a homotopy theory is taken as a Segal space, the source's ∞-category; its levels are Kan complexes, so that the homotopy fibre over `(A, X)` of the source and target map of the arrows is the derived mapping space; in a simplicial space that is not a Segal space no object is 0-truncated. -/
def IsZeroTruncated (D : NUpleSimplicialSpace.{u} 1) (X : D.Obj) : Prop :=
  IsNFoldSegal D ∧
    ∀ A : D.Obj, IsHomotopicallyDiscrete ((D.homSpace A X).obj (op (zeroIndex 0)))

/-- The objects of the homotopy category of a simplicial space `D` that are the classes of
0-truncated objects of `D`. -/
def zeroTruncatedObjects (D : NUpleSimplicialSpace.{u} 1) : ObjectProperty (hoCat D) :=
  fun x => ∃ X : D.Obj, hoCat.mk X = x ∧ IsZeroTruncated D X

/-- The category `τ≤0 D` of the 0-truncated objects of a Segal space `D`, regarded as a
homotopy theory: the full subcategory of the homotopy category of `D` on the classes of the
objects of `D` that are 0-truncated. It is an ordinary category. Between 0-truncated objects the
mapping spaces of `D` are homotopically discrete, so that they are described by their sets of
path components, and these are the morphisms of the homotopy category of `D`.

See more: schommer-pries-dualizability-low-dimensional p.56
Convention: the full subcategory of `D` on the 0-truncated objects is given as the ordinary category that the source says it is: the full subcategory of the homotopy category of `D` on these objects; it is empty when the simplicial space `D` is not a Segal space, as no object is then 0-truncated. -/
abbrev zeroTruncation (D : NUpleSimplicialSpace.{u} 1) : Type u :=
  (zeroTruncatedObjects D).FullSubcategory

end HigherCat
