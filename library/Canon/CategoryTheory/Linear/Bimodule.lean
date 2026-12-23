/-
Bimodules over a linear category.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Bimodules over a linear category

A bimodule over a `k`-linear category `C` is a functor `C ⥤ Cᵒᵖ ⥤ ModuleCat k` linear in both
variables; for a category with one object it is a bimodule over the endomorphism algebra.  The
category itself is the bimodule `linearYoneda k C`.

## Main definition

* `CategoryTheory.Linear.IsBimodule k M`: the functor `M` is linear in both variables.
-/

universe u v w w'

namespace CategoryTheory.Linear

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The functor `M` is a **bimodule** over the linear category `C`: it is `k`-linear in each of
its two variables.  Its module `M(x, y)` is `(M.obj y).obj (op x)`, acted on from the left by the
morphisms out of `y` and from the right by those into `x`.

See more: morrison-walker-blob-complex p.27
Convention: the C-C-bimodules of the source, with one module for each pair of objects of C; a functor, so the identities act as the identity. -/
class IsBimodule (M : C ⥤ Cᵒᵖ ⥤ ModuleCat.{w'} k) : Prop where
  map_add {X Y Y' : C} (f g : Y ⟶ Y') :
    (M.map (f + g)).app (.op X) = (M.map f).app (.op X) + (M.map g).app (.op X)
  map_smul {X Y Y' : C} (r : k) (f : Y ⟶ Y') :
    (M.map (r • f)).app (.op X) = r • (M.map f).app (.op X)
  map_op_add {X X' Y : C} (f g : X ⟶ X') :
    (M.obj Y).map (f + g).op = (M.obj Y).map f.op + (M.obj Y).map g.op
  map_op_smul {X X' Y : C} (r : k) (f : X ⟶ X') :
    (M.obj Y).map (r • f).op = r • (M.obj Y).map f.op

/-- `C` is a bimodule over itself. -/
instance : IsBimodule k (linearYoneda k C) where
  map_add f g := ModuleCat.hom_ext (LinearMap.ext fun h => Preadditive.comp_add _ _ _ h f g)
  map_smul r f := ModuleCat.hom_ext (LinearMap.ext fun h => Linear.comp_smul _ _ _ h r f)
  map_op_add f g := ModuleCat.hom_ext (LinearMap.ext fun h => Preadditive.add_comp _ _ _ f g h)
  map_op_smul r f := ModuleCat.hom_ext (LinearMap.ext fun h => Linear.smul_comp _ _ _ r f h)

end CategoryTheory.Linear
