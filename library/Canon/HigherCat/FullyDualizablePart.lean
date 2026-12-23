import Canon.CobordismLurie.ComponentInclusion
import Canon.HigherCat.FullyDualizableCategory

/-!
# The fully dualizable part of a symmetric monoidal 3-category

A symmetric monoidal 3-category has duals when its objects have duals and its 1-morphisms and
2-morphisms have left and right adjoints. In general only a part of it is like this. A
symmetric monoidal sub-3-category is called fully dualizable when, taken by itself, it has
duals, and the fully dualizable part is the largest sub-3-category of this kind. The
3-category has duals exactly when its fully dualizable part is all of it.

Here a symmetric monoidal 3-category is a symmetric monoidal complete 3-fold Segal space, a
functor `A` from Segal's category `Γ` to 3-uple simplicial spaces, and a symmetric monoidal
sub-3-category of `A` is a map `ι : D ⟶ A` of such functors whose source is again a symmetric
monoidal 3-category and which includes every level of `D` as a union of path components of the
level of `A`. So a sub-3-category is given by classes of cells of `A`, cells being taken up to
equivalence, and `ι` identifies no two cells of `D` that differ and no two equivalences between
them. These unions are preserved by all the maps of `A`: the sources, the targets and the
identities of the morphisms of `D`, the unit object and the tensor products and composites formed
in `D` are those of `A`.

## Main definitions

* `HigherCat.IsFullyDualizablePart ι`: the sub-3-category `ι : D ⟶ A` is the fully dualizable
  part of `A`. It is stated with `HigherCat.IsFullyDualizablePart.HasDuals D`, the symmetric
  monoidal 3-category `D` has duals, and `HigherCat.IsFullyDualizablePart.IsSubcategory ι`,
  the sub-3-category `ι` of `A` is fully dualizable.
-/

universe u

open CategoryTheory

namespace HigherCat

/-- A functor `D` from Segal's category `Γ` to 3-uple simplicial spaces *has duals* when it is
a fully dualizable symmetric monoidal 3-category: a symmetric monoidal complete 3-fold Segal
space in which every object has a left and a right dual and every 1-morphism and every
2-morphism has a left and a right adjoint. Nothing is asked of the 3-morphisms. -/
def IsFullyDualizablePart.HasDuals (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3) : Prop :=
  IsFullyDualizableCategory D

/-- A map `ι : D ⟶ A` of functors from Segal's category `Γ` to 3-uple simplicial spaces is a
*fully dualizable sub-3-category* of `A` when it includes every level of `D` as a union of path
components of the level of `A` and its source `D` has duals. A sub-3-category then holds, with a
cell, all cells of `A` equivalent to it and all the equivalences between them. The duals of the
objects of `D`, the adjoints of its 1-morphisms and 2-morphisms, and the units and counits that
exhibit them are found in `D`, not only in `A`. -/
def IsFullyDualizablePart.IsSubcategory {A D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    (ι : D ⟶ A) : Prop :=
  (∀ m K, CobordismLurie.IsPathComponentInclusion ((ι.app m).app K)) ∧
    IsFullyDualizablePart.HasDuals D

/-- The map `ι : D ⟶ A` of functors from Segal's category `Γ` to 3-uple simplicial spaces is
the *fully dualizable part* of the symmetric monoidal 3-category `A`: the largest fully
dualizable symmetric monoidal sub-3-category of `A`.  For `A` small it exists
(`HigherFusion.exists_isFullyDualizablePart`), and all symmetric monoidal functors to `A` from
3-categories with duals, inclusions or not, factor through it
(`HigherFusion.exists_comp_eq_of_isFullyDualizablePart`).  This universal property determines it
(`HigherFusion.isFullyDualizablePart_iff`).  Its objects are exactly the 3-dualizable objects of `A`
(`Checks.DualizableObjects.isKDualizableObject_iff_of_isFullyDualizablePart`).

Convention: a predicate on maps of functors from `Γ` to 3-uple simplicial spaces, false unless `A` is a symmetric monoidal complete 3-fold Segal space; a sub-3-category is such a space whose levels `ι` includes as unions of path components, so it is closed under equivalences, as the largest one is; the largest is the one through which the others factor; no part is constructed.

* `A` is a symmetric monoidal complete 3-fold Segal space.
* `ι` is a fully dualizable sub-3-category of `A` (`IsFullyDualizablePart.IsSubcategory`): every
  level of `D` is a union of path components of that of `A`, and in `D` every object has a dual and
  every 1-morphism and every 2-morphism has a left and a right adjoint
  (`IsFullyDualizablePart.HasDuals`).
* `ι` is the largest one: every fully dualizable sub-3-category `ι' : D' ⟶ A` of `A` factors
  through `ι`, by a map `κ : D' ⟶ D` with `κ ≫ ι = ι'`.

See more: standard textbooks
See more: dsps-dualizable-tensor-categories p.90
See more: freed-teleman-gapped-boundary-3d p.3 -/
def IsFullyDualizablePart {A D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} (ι : D ⟶ A) : Prop :=
  IsSymmetricMonoidalComplete A ∧ IsFullyDualizablePart.IsSubcategory ι ∧
    ∀ (D' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3) (ι' : D' ⟶ A),
      IsFullyDualizablePart.IsSubcategory ι' → ∃ κ : D' ⟶ D, κ ≫ ι = ι'

end HigherCat
