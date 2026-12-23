import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Associator
import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Bifunctors
import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Vertical

/-!
# Khovanov's 2-category of geometric bimodules

The tensor product is associative and unital, so the geometric bimodules are the 1-cells of a
bicategory.
-/

open CategoryTheory Khovanov

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {k m n : ℕ}

/-- The arc ring is a geometric bimodule. -/
theorem isGeometric_unitBimodule (n : ℕ) : (unitBimodule n).IsGeometric :=
  isGeometric_of_iso (unitIso n).symm (isGeometric_flat _)

/-- **The bicategory of geometric bimodules**, composed by the tensor product. -/
abbrev bicategory : Bicategory.{0, 1} FlatTangle.TwoCategory.Obj where
  Hom n m := Khovanov.GeometricBimodule m.as n.as
  id n := ⟨unitBimodule n.as, isGeometric_unitBimodule n.as⟩
  comp f g := ((geometricFunctor _ _ _).obj g).obj f
  homCategory _ _ := inferInstance
  whiskerLeft f _ _ θ := ((geometricFunctor _ _ _).map θ).app f
  whiskerRight η h := ((geometricFunctor _ _ _).obj h).map η
  associator f g h := ObjectProperty.isoMk _ (assocIso h.obj g.obj f.obj).symm
  leftUnitor f := ObjectProperty.isoMk _ (rightUnitIso f.obj)
  rightUnitor f := ObjectProperty.isoMk _ (leftUnitIso f.obj)
  whiskerLeft_id _ _ := ObjectProperty.hom_ext _ (tensor_hom_ext fun _ _ => rfl)
  whiskerLeft_comp _ _ _ _ _ _ := ObjectProperty.hom_ext _ (tensor_hom_ext fun _ _ => rfl)
  id_whiskerLeft η := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact ObjectProperty.hom_ext _ (tensor_hom_ext fun v x => η.hom.2.2.1 v x |>.symm)
  comp_whiskerLeft _ _ _ _ _ := ObjectProperty.hom_ext _ (tensor_hom_ext₃' fun _ _ _ => rfl)
  id_whiskerRight _ _ := ObjectProperty.hom_ext _ (tensor_hom_ext fun _ _ => rfl)
  comp_whiskerRight _ _ _ := ObjectProperty.hom_ext _ (tensor_hom_ext fun _ _ => rfl)
  whiskerRight_id η := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact ObjectProperty.hom_ext _ (tensor_hom_ext fun x v => η.hom.2.1 x v |>.symm)
  whiskerRight_comp _ _ _ := ObjectProperty.hom_ext _ (tensor_hom_ext₃ fun _ _ _ => rfl)
  whisker_assoc _ _ _ _ _ := ObjectProperty.hom_ext _ (tensor_hom_ext₃' fun _ _ _ => rfl)
  whisker_exchange _ _ := ObjectProperty.hom_ext _ (tensor_hom_ext fun _ _ => rfl)
  pentagon _ _ _ _ := ObjectProperty.hom_ext _ (tensor_hom_ext₄' fun _ _ _ _ => rfl)
  triangle f g := ObjectProperty.hom_ext _ (tensor_hom_ext₃' fun v x w => tmul_act v x w)

/-- **Khovanov's 2-category `GB`.** -/
def geometricBimoduleBicategory : GeometricBimoduleBicategory where
  tensor := tensorBifunctors
  bicategory := bicategory
  homEquiv _ _ := CategoryTheory.Equivalence.refl
  obj_bijective _ _ := Function.bijective_id
  comp _ _ := rfl
  whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  id_isDiagramSum n :=
    ⟨verticalTangle n.as, _, rfl, isDiagramSum_of_iso (unitIso n.as).symm (isDiagramSum_flat _)⟩

end ComplementaryLemmas.GeometricBimodule
