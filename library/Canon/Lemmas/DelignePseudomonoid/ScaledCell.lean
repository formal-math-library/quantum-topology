/-
Scalar multiples of invertible 2-cells of linear categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal

/-!
# Scalar multiples of invertible 2-cells

* `CategoryTheory.FinSemisimpleLinCat.scaleCell`: the multiple of an invertible 2-cell of
  `LinCat^ss_k` by an invertible scalar.
-/

universe w v u

open CategoryTheory

namespace CategoryTheory.FinSemisimpleLinCat

variable {k : Type w} [Field k] {C D : FinSemisimpleLinCat.{w, v, u} k} {F G : C ⟶ D}

/-- The multiple `a • e` of an invertible 2-cell by an invertible scalar. -/
def scaleCell (a : kˣ) (e : F ≅ G) : F ≅ G where
  hom := (a : k) • e.hom
  inv := ((a⁻¹ : kˣ) : k) • e.inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, one_smul, e.hom_inv_id]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.inv_mul, one_smul, e.inv_hom_id]

/-- The components of `a • e` are the multiples of those of `e`. -/
theorem appIso_scaleCell_hom (a : kˣ) (e : F ≅ G) (x : C) :
    (appIso (scaleCell a e) x).hom = (a : k) • (appIso e x).hom :=
  rfl

/-- The inverse components of `a • e` are the multiples of those of `e` by `a⁻¹`. -/
theorem appIso_scaleCell_inv (a : kˣ) (e : F ≅ G) (x : C) :
    (appIso (scaleCell a e) x).inv = ((a⁻¹ : kˣ) : k) • (appIso e x).inv :=
  rfl

end CategoryTheory.FinSemisimpleLinCat
