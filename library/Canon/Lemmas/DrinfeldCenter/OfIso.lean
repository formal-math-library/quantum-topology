import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Half-braidings along isomorphisms

## Main definitions

* `CategoryTheory.HalfBraiding.ofIso`, `CategoryTheory.Center.isoOfIso`: a half-braiding carried
  along an isomorphism of the underlying object, and the isomorphism of the Drinfeld centre
  that it gives.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braiding of an object carried along an isomorphism of the object. -/
def HalfBraiding.ofIso {X W : C} (b : HalfBraiding X) (f : X ≅ W) : HalfBraiding W where
  β U := whiskerRightIso f.symm U ≪≫ b.β U ≪≫ whiskerLeftIso U f
  monoidal U U' := by
    have h : (U ◁ f.hom) ▷ U' ≫ (α_ U W U').hom ≫ U ◁ f.inv ▷ U' = (α_ U X U').hom := by
      rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← comp_whiskerRight, f.hom_inv_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.comp_id]
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom,
      HalfBraiding.monoidal, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [← h]
    simp only [Category.assoc]
    rw [associator_inv_naturality_left_assoc, associator_inv_naturality_right]
  naturality {U U'} g := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom,
      Category.assoc]
    rw [whisker_exchange_assoc, b.naturality_assoc, ← whisker_exchange]

/-- An object of the Drinfeld centre is isomorphic to the object over an isomorphic object of
the category with the half-braiding carried along the isomorphism. -/
noncomputable def Center.isoOfIso (y : Center C) {W : C} (f : y.1 ≅ W) :
    y ≅ ⟨W, y.2.ofIso f⟩ :=
  haveI : IsIso f.hom := inferInstance
  Center.isoMk (Y := ⟨W, y.2.ofIso f⟩) ⟨f.hom, fun U => by simp [HalfBraiding.ofIso]⟩

end CategoryTheory
