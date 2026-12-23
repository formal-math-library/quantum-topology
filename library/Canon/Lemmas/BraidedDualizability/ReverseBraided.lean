/-
Braided functors between braiding reverses.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided functors and reversed braidings

* `BraidedDualizability.μ_map_braiding_inv`: the tensorator of a braided functor carries inverse
  braidings to inverse braidings.
* `BraidedDualizability.braidedOfReverse`: a braided functor is braided for the reversed braidings.
-/

universe v v' u u'

namespace BraidedDualizability

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [bC : BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [bD : BraidedCategory D]

/-- The tensorator of a braided functor carries inverse braidings to inverse braidings. -/
theorem μ_map_braiding_inv (F : C ⥤ D) [F.Braided] (x y : C) :
    μ F x y ≫ F.map (β_ y x).inv = (β_ (F.obj y) (F.obj x)).inv ≫ μ F y x := by
  rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← Functor.map_comp, Iso.hom_inv_id,
    Functor.map_id, Category.comp_id]

/-- A braided functor is braided for the reversed braidings. -/
@[instance_reducible]
def braidedOfReverse (F : C ⥤ D) [F.Braided] :
    @Functor.Braided C _ _ (reverseBraiding C) D _ _ (reverseBraiding D) F :=
  letI : BraidedCategory C := reverseBraiding C
  letI : BraidedCategory D := reverseBraiding D
  { braided := fun x y => @μ_map_braiding_inv C _ _ bC D _ _ bD F _ x y }

end BraidedDualizability
