/-
Functors to groups are group objects among the functors to sets.
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Functors to groups as group objects

A functor `F : J ⥤ GrpCat` is a group object in the category of functors from `J` to sets, and the
maps of such functors are homomorphisms of group objects.

## Main definitions

* `ComplementaryLemmas.FunctorSheaves.toSets`: the functor of sets of a functor of groups.
-/

universe w v₁ u₁

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace ComplementaryLemmas.FunctorSheaves

variable {J : Type u₁} [Category.{v₁} J]

/-- The functor of sets of a functor of groups. -/
abbrev toSets (F : J ⥤ GrpCat.{w}) : J ⥤ Type w :=
  F ⋙ forget GrpCat

/-- A functor of groups is a group object among the functors of sets. -/
instance (F : J ⥤ GrpCat.{w}) : GrpObj (toSets F) where
  one := { app j := TypeCat.ofHom fun _ => (1 : F.obj j) }
  mul := { app j := TypeCat.ofHom fun p => (p.1 * p.2 : F.obj j) }
  inv := { app j := TypeCat.ofHom fun p => (p⁻¹ : F.obj j) }
  one_mul := NatTrans.ext <| funext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    one_mul (M := F.obj j) x.2
  mul_one := NatTrans.ext <| funext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    mul_one (M := F.obj j) x.1
  mul_assoc := NatTrans.ext <| funext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    mul_assoc (G := F.obj j) x.1.1 x.1.2 x.2
  left_inv := NatTrans.ext <| funext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    inv_mul_cancel (G := F.obj j) x
  right_inv := NatTrans.ext <| funext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    mul_inv_cancel (G := F.obj j) x

/-- A map of functors of groups is a homomorphism of group objects. -/
instance {F F' : J ⥤ GrpCat.{w}} (α : F ⟶ F') :
    IsMonHom (Functor.whiskerRight α (forget GrpCat)) where
  one_hom := NatTrans.ext <| funext fun j => ConcreteCategory.hom_ext _ _ fun _ =>
    map_one (α.app j).hom
  mul_hom := NatTrans.ext <| funext fun j => ConcreteCategory.hom_ext _ _ fun x =>
    map_mul (α.app j).hom x.1 x.2

end ComplementaryLemmas.FunctorSheaves
