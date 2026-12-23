/-
The action of the isomorphism classes of a categorical group on the automorphisms of the unit.
-/
import Canon.Lemmas.CategoricalGroup.Obstruction
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The module of a categorical group

* `CategoryTheory.IsCategoricalGroup.groupSkeleton`: the group of isomorphism classes.
* `CategoryTheory.IsCategoricalGroup.unitAutModule C`: the automorphisms of the unit object with
  the action of the classes by conjugation.
-/

universe u

namespace CategoryTheory.IsCategoricalGroup

open MonoidalCategory

variable (C : Type u) [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]

/-- The isomorphism classes of objects of a categorical group form a group. -/
@[reducible] noncomputable def groupSkeleton : Group (Skeleton C) :=
  groupOfIsUnit IsCategoricalGroup.isUnit_skeleton

attribute [local instance] commGroupAutUnit groupSkeleton

/-- The module `π₁` over `π₀`: the automorphisms of the unit object, on which the class of an
object acts by conjugation with it, as a representation over the integers.

Convention: conjugation by `X` sends `a` to the element whose left action on `X` is the right action of `a`, that is `X ⊗ a ⊗ X⁻¹`.

See more: gjs-cyclic-extensions-fusion p.5 -/
noncomputable def unitAutModule : Rep.{u} (ULift.{u} ℤ) (Skeleton C) :=
  Rep.of
    { toFun := fun x =>
        { toFun := fun a => Additive.ofMul (conjHom x a.toMul)
          map_add' := fun a b => congrArg Additive.ofMul (map_mul (conjHom x) a.toMul b.toMul)
          map_smul' := fun r a => congrArg Additive.ofMul (map_zpow (conjHom x) a.toMul r.down) }
      map_one' := LinearMap.ext fun a => by simp
      map_mul' := fun x y => LinearMap.ext fun a => by simp [MulAut.mul_apply] }

end CategoryTheory.IsCategoricalGroup
