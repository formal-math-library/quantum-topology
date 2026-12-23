/-
The prestack of action groupoids of a group scheme acting on a scheme.
-/
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The prestack of action groupoids

For a group scheme `G` over `S` acting on an `S`-scheme `X`, the points of `X` over a varying
`S`-scheme `T` are the objects of categories whose morphisms `x ⟶ y` are the points `g` of `G`
with `g • x = y`.

## Main definitions

* `AlgebraicGeometry.ActionPoint`: the objects over `T`.
* `AlgebraicGeometry.actionPrestack`: the categories, as a pseudofunctor on `S`-schemes.
-/

universe w u

open CategoryTheory Bicategory Opposite CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry

/-- The `T`-points of `X`, as the objects of the action groupoid of `G` on `X` over `T`. -/
structure ActionPoint {S : Scheme.{u}} (G X T : Over S) : Type max u w where
  /-- The point. -/
  point : ULift.{w} (T ⟶ X)

/-- The point `x : T ⟶ X` as an object of the action groupoid. -/
abbrev ActionPoint.of {S : Scheme.{u}} {G X T : Over S} (x : T ⟶ X) : ActionPoint.{w} G X T :=
  ⟨⟨x⟩⟩

variable {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X]

/-- The action groupoid over `T`: a morphism `x ⟶ y` is a `T`-point `g` of `G` with `g • x = y`. -/
instance (T : Over S) : Category.{u} (ActionPoint.{w} G X T) where
  Hom x y := {g : T ⟶ G // g • x.point.down = y.point.down}
  id x := ⟨1, one_smul _ _⟩
  comp g h := ⟨h.1 * g.1, by rw [mul_smul, g.2, h.2]⟩
  id_comp g := Subtype.ext (mul_one g.1)
  comp_id g := Subtype.ext (one_mul g.1)
  assoc g h k := Subtype.ext (mul_assoc k.1 h.1 g.1).symm

variable {G X} in
theorem ActionPoint.hom_heq {T : Over S} {x y x' y' : ActionPoint.{w} G X T} (hx : x = x')
    (hy : y = y') {g : x ⟶ y} {g' : x' ⟶ y'} (h : g.1 = g'.1) : HEq g g' := by
  subst hx hy
  exact heq_of_eq (Subtype.ext h)

/-- Restriction of points of the action groupoid along `f : T' ⟶ T`. -/
def actionRestrict {T T' : Over S} (f : T' ⟶ T) :
    ActionPoint.{w} G X T ⥤ ActionPoint.{w} G X T' where
  obj x := .of (f ≫ x.point.down)
  map g := ⟨f ≫ g.1, (ModObj.comp_smul f _ _).symm.trans (congrArg (f ≫ ·) g.2)⟩
  map_id _ := Subtype.ext (MonObj.comp_one f)
  map_comp _ _ := Subtype.ext (MonObj.comp_mul f _ _)

/-- The action groupoids of `G` on the points of `X`, as a functor on `S`-schemes. -/
def actionGroupoidFunctor : (Over S)ᵒᵖ ⥤ Cat.{u, max u w} where
  obj T := Cat.of (ActionPoint.{w} G X T.unop)
  map f := (actionRestrict G X f.unop).toCatHom
  map_id T := by
    ext1
    exact Functor.hext (fun x => congrArg ActionPoint.of (Category.id_comp x.point.down))
      fun x y g => ActionPoint.hom_heq (congrArg ActionPoint.of (Category.id_comp x.point.down))
        (congrArg ActionPoint.of (Category.id_comp y.point.down)) (Category.id_comp g.1)
  map_comp {T T' T''} f g := by
    ext1
    exact Functor.hext (fun x => congrArg ActionPoint.of (Category.assoc _ _ _))
      fun x y a => ActionPoint.hom_heq (congrArg ActionPoint.of (Category.assoc _ _ _))
        (congrArg ActionPoint.of (Category.assoc _ _ _)) (Category.assoc _ _ _)

/-- The prestack of action groupoids `|G ×_S X ⇉ X|`. -/
abbrev actionPrestack : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, max u w} :=
  (actionGroupoidFunctor.{w} G X).toPseudofunctor'

end AlgebraicGeometry
