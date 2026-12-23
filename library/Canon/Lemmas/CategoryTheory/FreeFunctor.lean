/-
Functors between categories of formal linear combinations of morphisms.
-/
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Functors on formal linear combinations

## Main definition

* `CategoryTheory.Free.mapFunctor R F : Free R C ⥤ Free R D`: the functor `F : C ⥤ D`, extended to
  formal `R`-linear combinations of morphisms.
-/

noncomputable section

namespace CategoryTheory.Free

universe v u u'

variable (R : Type*) [CommRing R] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
  (F : C ⥤ D)

/-- A functor, extended to formal linear combinations of morphisms. -/
def mapFunctor : Free R C ⥤ Free R D where
  obj X := F.obj X
  map {X Y} f := Finsupp.mapDomain (fun g : Quiver.Hom (V := C) X Y => F.map g) f
  map_id X := Finsupp.mapDomain_single.trans (congrArg (Finsupp.single · 1) (F.map_id X))
  map_comp {X Y Z} f g := by
    have key {X Y Z : C} (f : (X ⟶ Y) →₀ R) (g : (Y ⟶ Z) →₀ R) :
        Finsupp.mapDomain F.map (f.sum fun a s => g.sum fun b t => .single (a ≫ b) (s * t)) =
          (f.mapDomain F.map).sum fun a s => (g.mapDomain F.map).sum fun b t =>
            .single (a ≫ b) (s * t) := by
      rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      refine (map_finsuppSum (Finsupp.mapDomain.addMonoidHom F.map) _ _).trans
        (Finsupp.sum_congr fun a _ => ?_)
      rw [Finsupp.sum_mapDomain_index (by simp) (by simp [mul_add])]
      refine (map_finsuppSum (Finsupp.mapDomain.addMonoidHom F.map) _ _).trans
        (Finsupp.sum_congr fun b _ => ?_)
      exact Finsupp.mapDomain_single.trans (by rw [F.map_comp])
    exact key f g

instance : (mapFunctor R F).Additive where
  map_add := Finsupp.mapDomain_add

instance : (mapFunctor R F).mapMat_.Additive where
  map_add {_ _ _ _} := by
    ext i j
    exact (mapFunctor R F).map_add

theorem mapFunctor_map_embedding {X Y : C} (f : X ⟶ Y) :
    (mapFunctor R F).map ((embedding R C).map f) = (embedding R D).map (F.map f) :=
  Finsupp.mapDomain_single

end CategoryTheory.Free

end
