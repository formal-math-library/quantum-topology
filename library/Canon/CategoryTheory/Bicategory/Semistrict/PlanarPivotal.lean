import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.CategoryTheory.Bicategory.Semistrict.Basic

/-!
# Monoidal planar pivotal 2-categories

A planar pivotal structure on a semistrict monoidal 2-category is monoidal when tensoring with
an object takes the chosen adjoint, unit and counit of a 1-morphism to those of its tensor
product with the object.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal.PlanarPivotal M`: a monoidal planar pivotal
  structure on a semistrict monoidal 2-category `M`.
-/

namespace CategoryTheory.Bicategory.SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- A *monoidal planar pivotal 2-category*: a semistrict monoidal 2-category `M` with a planar
pivotal structure on its underlying 2-category, which chooses for each 1-morphism `f` a right
adjoint `f* = dual f` with a unit and a counit, such that for every object `A` and every
1-morphism `f` the chosen adjoint of `A ⊠ f` is `A ⊠ f*` and that of `f ⊠ A` is `f* ⊠ A`, and
the chosen unit and counit of `A ⊠ f` and of `f ⊠ A` are those of `f` tensored with `A`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.49 -/
structure PlanarPivotal (M : SemistrictMonoidal B) extends Bicategory.PlanarPivotal B where
  dual_tensorLeft (A : B) {X Y : B} (f : X ⟶ Y) :
    dual ((M.tensorLeft A).obj f) = (M.tensorLeft A).obj (dual f)
  dual_tensorRight (A : B) {X Y : B} (f : X ⟶ Y) :
    dual ((M.tensorRight A).obj f) = (M.tensorRight A).obj (dual f)
  unit_tensorLeft (A : B) {X Y : B} (f : X ⟶ Y) :
    (adj ((M.tensorLeft A).obj f)).unit ≫ eqToHom (congrArg (_ ≫ ·) (dual_tensorLeft A f)) =
      eqToHom (M.tensorLeft_id A X).symm ≫ (M.tensorLeft A).map (adj f).unit ≫
        eqToHom (M.tensorLeft_comp A f (dual f))
  counit_tensorLeft (A : B) {X Y : B} (f : X ⟶ Y) :
    eqToHom (congrArg (· ≫ _) (dual_tensorLeft A f)).symm ≫
        (adj ((M.tensorLeft A).obj f)).counit =
      eqToHom (M.tensorLeft_comp A (dual f) f).symm ≫ (M.tensorLeft A).map (adj f).counit ≫
        eqToHom (M.tensorLeft_id A Y)
  unit_tensorRight (A : B) {X Y : B} (f : X ⟶ Y) :
    (adj ((M.tensorRight A).obj f)).unit ≫ eqToHom (congrArg (_ ≫ ·) (dual_tensorRight A f)) =
      eqToHom (M.tensorRight_id A X).symm ≫ (M.tensorRight A).map (adj f).unit ≫
        eqToHom (M.tensorRight_comp A f (dual f))
  counit_tensorRight (A : B) {X Y : B} (f : X ⟶ Y) :
    eqToHom (congrArg (· ≫ _) (dual_tensorRight A f)).symm ≫
        (adj ((M.tensorRight A).obj f)).counit =
      eqToHom (M.tensorRight_comp A (dual f) f).symm ≫ (M.tensorRight A).map (adj f).counit ≫
        eqToHom (M.tensorRight_id A Y)

end CategoryTheory.Bicategory.SemistrictMonoidal
