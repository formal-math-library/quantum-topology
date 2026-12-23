import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Canon.CategoryTheory.Bicategory.CoherentPullback
import Canon.CategoryTheory.Sites.Descent.Equivariant
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Equivariant sheaves of a sheaf formalism

If the inverse images of a sheaf formalism `F` on `C` are coherent, then `X ↦ D(X)` is a pseudofunctor,
and the equivariant sheaves for a group object `K` acting on `Y` are the equivariant objects of this
pseudofunctor: sheaves on `Y` with a chosen lifting of the action, and the morphisms that respect it.

## Main definitions

* `ComplementaryLemmas.ShriekSheafFormalism.IsCoherent F`: the inverse images of `F` are coherent.
* `ComplementaryLemmas.ShriekSheafFormalism.EquivariantSheaf F K P`: the category of `K`-equivariant
  sheaves whose underlying sheaf has the property `P`.
-/

universe w v u

open CategoryTheory

namespace ComplementaryLemmas.ShriekSheafFormalism

/-- The inverse images of a sheaf formalism are coherent. -/
class IsCoherent {C : Type u} [Category.{v} C] (F : ShriekSheafFormalism.{w} C) : Prop where
  coherentPullback : CoherentPullback F.pull F.pullId F.pullComp

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C) [IsCoherent F]

/-- The category of `K`-equivariant sheaves on `Y` whose underlying sheaf has the property `P`, for
a group object `K` acting on `Y`: a sheaf on `Y` with a chosen lifting of the action of `K`,
compatible with the multiplication of `K`, and the morphisms of sheaves that respect it. For `P` the
perverse sheaves or D-modules in `D(Y)` these are the perverse sheaves or D-modules on the quotient
`K\Y`. -/
abbrev EquivariantSheaf (K : C) [GrpObj K] {Y : C} [ModObj K Y] (P : ObjectProperty (F.D Y)) :
    Type _ :=
  ObjectProperty.FullSubcategory
    fun M : (IsCoherent.coherentPullback (F := F)).pseudofunctor.EquivariantObject K Y => P M.obj

variable {F}

/-- The inverse image along `Y ⟶ K\Y`: the underlying sheaf of an equivariant sheaf. -/
def EquivariantSheaf.forget (K : C) [GrpObj K] {Y : C} [ModObj K Y] (P : ObjectProperty (F.D Y)) :
    EquivariantSheaf F K P ⥤ F.D Y where
  obj M := M.obj.obj
  map f := f.hom.hom

instance (K : C) [GrpObj K] {Y : C} [ModObj K Y] (P : ObjectProperty (F.D Y)) :
    (EquivariantSheaf.forget K P).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (Pseudofunctor.EquivariantObject.Hom.ext h)

end ComplementaryLemmas.ShriekSheafFormalism
