/-
The braiding of a representable linear presheaf with itself, when the Yoneda embedding is a
braided monoidal functor.
-/
import Canon.CategoryTheory.Linear.FreeCocompletion
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of representable presheaves

Let `A` be a small `k`-linear braided monoidal category whose linear presheaves carry a braided
monoidal structure for which the Yoneda embedding is a braided monoidal functor. If the braiding
of an object `X` with itself is a scalar `c`, then so is the braiding of the presheaf represented
by `X` with itself, and a scalar is determined by its action on a representable presheaf as far
as it is by its action on the object.

## Main results

* `CategoryTheory.Linear.yonedaModule_map_smul`: the Yoneda embedding commutes with multiples of
  morphisms.
* `CategoryTheory.Linear.braiding_yonedaModule_obj_eq_smul`: the braiding of a representable
  presheaf with itself is the scalar of the braiding of the object.
* `CategoryTheory.Linear.smul_id_eq_of_smul_id_yonedaModule_obj_eq`: two scalars that act alike
  on a representable presheaf act alike on the object.
-/

universe w

namespace CategoryTheory.Linear

open Opposite MonoidalCategory

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]

/-- The Yoneda embedding into the linear presheaves commutes with multiples of morphisms. -/
theorem yonedaModule_map_smul (c : k) {X Y : A} (f : X ⟶ Y) :
    (yonedaModule k A).map (c • f) = c • (yonedaModule k A).map f := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun g : a.unop ⟶ X => ?_)
  exact Linear.comp_smul _ _ _ g c f

/-- Two scalars that act alike on the presheaf represented by `X` act alike on `X`. -/
theorem smul_id_eq_of_smul_id_yonedaModule_obj_eq {X : A} {c d : k}
    (h : c • 𝟙 ((yonedaModule k A).obj X) = d • 𝟙 ((yonedaModule k A).obj X)) :
    c • 𝟙 X = d • 𝟙 X :=
  congrArg (fun φ : (yonedaModule k A).obj X ⟶ (yonedaModule k A).obj X =>
    (φ.hom.app (op X)).hom (𝟙 X)) h

variable [MonoidalCategory A] [BraidedCategory A] [MonoidalCategory (LeftModule k A)]
  [BraidedCategory (LeftModule k A)] [(yonedaModule k A).Braided]

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- When the Yoneda embedding is a braided monoidal functor and the braiding of an object `X`
with itself is the scalar `c`, the braiding of the presheaf represented by `X` with itself is the
scalar `c`. -/
theorem braiding_yonedaModule_obj_eq_smul {X : A} {c : k} (h : (β_ X X).hom = c • 𝟙 (X ⊗ X)) :
    (β_ ((yonedaModule k A).obj X) ((yonedaModule k A).obj X)).hom =
      c • 𝟙 ((yonedaModule k A).obj X ⊗ (yonedaModule k A).obj X) := by
  have hb := Functor.LaxBraided.braided (F := yonedaModule k A) X X
  rw [h, yonedaModule_map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul,
    Category.comp_id] at hb
  calc (β_ ((yonedaModule k A).obj X) ((yonedaModule k A).obj X)).hom
      = ((β_ ((yonedaModule k A).obj X) ((yonedaModule k A).obj X)).hom ≫
          μ (yonedaModule k A) X X) ≫ δ (yonedaModule k A) X X := by
        rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    _ = c • 𝟙 _ := by
        rw [← hb, Linear.smul_comp, Functor.Monoidal.μ_δ]

end CategoryTheory.Linear
