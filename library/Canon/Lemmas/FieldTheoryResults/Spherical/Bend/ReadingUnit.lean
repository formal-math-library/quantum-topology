/-
Unit presentations in a reading of finite tensor categories.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.MonoidalZigzag
import Canon.Lemmas.FieldTheoryResults.Spherical.Bend.UnitExternal

/-!
# Unit presentations read in a monoidal category

In a monoidal reading a left unit presentation of `X` as `Vect ⊠ X` is the left unit constraint,
seen by any bimodule category between `X` and vector spaces.

* `FieldTheoryResults.Spherical.prod_comp_one_of_isLeftUnit`: followed by a bimodule category to `Vect`.
* `FieldTheoryResults.Spherical.one_comp_prod_of_isLeftUnit`: preceded by one from `Vect`.
-/

namespace FieldTheoryResults.Spherical

open CategoryTheory MonoidalCategory TensorCat

open FusionFieldTheory.Dualizable

open TensorCat.FinTensorCat (vect)

universe w v u

variable {k : Type w} [Field k] {W : Type u} [Category.{v} W] [MonoidalCategory W]
  (R : MonoidalReading k W) {X : FinTensorCat.{w, w, w + 1} k}
  {U : FinTensorCat.Product (vect k) X X}

include R in
/-- A left unit presentation followed by a bimodule category to vector spaces is the unit
constraint followed by it. -/
theorem prod_comp_one_of_isLeftUnit (hU : U.IsLeftUnit) (Ψ : FinBimodCat k X (vect k)) :
    (R.prod U).hom ≫ R.one Ψ = R.unit.inv ▷ R.pt X ≫ (λ_ _).hom ≫ R.one Ψ := by
  obtain ⟨Q, ⟨e⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular (vect k)) Ψ U R.unitProduct
  rw [R.one_eq_iff.2 (nonempty_equivalence_of_externalProduct_unit hU
    (isLeftUnit_vect R.unitProduct) e), ← R.whiskerLeft_one e, R.whiskerLeft_unitProduct,
    ← R.one_eq_iff.2 (nonempty_equivalence_of_externalProduct_unit hU
      (isLeftUnit_vect R.unitProduct) e)]

include R in
/-- A bimodule category from vector spaces followed by the inverse of a left unit presentation
and the unit constraint is itself. -/
theorem one_comp_prod_of_isLeftUnit (hU : U.IsLeftUnit) (M : FinBimodCat k (vect k) X) :
    R.one M ≫ (R.prod U).inv ≫ R.unit.inv ▷ R.pt X ≫ (λ_ _).hom = R.one M := by
  obtain ⟨Q, ⟨e⟩⟩ :=
    FinBimodCat.exists_externalProduct (FinBimodCat.regular (vect k)) M R.unitProduct U
  have hQ := R.one_eq_iff.2 (nonempty_equivalence_of_externalProduct_unit
    (isLeftUnit_vect R.unitProduct) hU e)
  rw [← cancel_epi (R.prod R.unitProduct).hom]
  calc _ = (R.prod R.unitProduct).hom ≫ R.one Q ≫ (R.prod U).inv ≫
        R.unit.inv ▷ R.pt X ≫ (λ_ _).hom := by rw [hQ]
    _ = R.pt (vect k) ◁ R.one M ≫ R.unit.inv ▷ R.pt X ≫ (λ_ _).hom := by
        rw [← reassoc_of% (R.whiskerLeft_one e), Iso.hom_inv_id_assoc]
    _ = _ := by
        rw [R.prod_unitProduct', whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

end FieldTheoryResults.Spherical
