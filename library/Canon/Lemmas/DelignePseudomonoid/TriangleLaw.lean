/-
The triangle equation for the cells of a braided category.
-/
import Canon.Lemmas.DelignePseudomonoid.Calculus

/-!
# The triangle equation

The cells of a braided monoidal category satisfy the triangle equation of a pseudomonoid in
`LinCat^ss_k`: at a pure tensor it is the triangle equation of the category.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  (K : V.BraidedCells A)

/-- The triangle equation of the category, for the isomorphisms on objects of its cells. -/
theorem BraidedCells.triangle_obj (x w : A) :
    K.assocIso x (K.e.functor.obj V.unitObj) w ≪≫
        K.m.functor.mapIso (V.pureIso (Iso.refl x) (K.leftUnitIso w)) =
      K.m.functor.mapIso (V.pureIso (K.rightUnitIso x) (Iso.refl w)) := by
  rw [assocIso, leftUnitIso, rightUnitIso]
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, pureIso, Iso.refl_hom,
    Category.assoc]
  change K.mulMap (K.μ x _).inv (𝟙 w) ≫ (K.μ _ w).inv ≫
      (MonoidalCategoryStruct.associator x _ w).hom ≫ (K.μ x _).hom ≫
      K.mulMap (𝟙 x) (K.μ _ w).hom ≫
      K.mulMap (𝟙 x) (K.mulMap K.ν.inv (𝟙 w) ≫ (K.μ _ w).inv ≫
        (MonoidalCategoryStruct.leftUnitor w).hom) =
    K.mulMap (K.mulMap (𝟙 x) K.ν.inv ≫ (K.μ x _).inv ≫
      (MonoidalCategoryStruct.rightUnitor x).hom) (𝟙 w)
  rw [map_pureHom_comp, Category.id_comp, ← reassoc_of% K.μ_natural, Iso.hom_inv_id_assoc]
  have μn : ∀ {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y'),
      K.mulMap f g ≫ (K.μ x' y').inv =
        (K.μ x y).inv ≫ MonoidalCategoryStruct.tensorHom f g := fun f g => by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, K.μ_natural]
  rw [MonoidalCategory.tensorHom_id, ← K.μ_natural, reassoc_of% μn, reassoc_of% μn,
    ← cancel_mono (K.μ x w).inv, μn]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  rw [← MonoidalCategory.associator_naturality_middle_assoc,
    MonoidalCategory.triangle]

/-- The cells of a braided category satisfy the triangle equation. -/
theorem BraidedCells.triangleLaw :
    Pseudomonoid.TriangleLaw V.monoidal.twoUnitors K.m K.e K.α K.l K.r := by
  unfold Pseudomonoid.TriangleLaw
  refine (V.box.generates_pure_of V.generates_pure_unit generatesSummands_id).natTrans_ext ?_
  rintro ⟨⟨x, ⟨⟩⟩, w⟩
  dsimp only
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
    Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, app_comp,
    app_whiskerLeft, app_whiskerRight, app_associator_hom, app_id,
    categoryStruct_comp_functor, Functor.comp_obj,
    Functor.comp_map, Category.id_comp, Functor.map_id,
    Category.assoc]
  simp only [app_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom]
  refine congrArg Iso.hom ?_
  simp only [appIso_symm, appIso_associator]
  rw [appIso_of_iso K.α (V.box.mapPure (V.monoidal.tensorHom (𝟙 A) K.e) (𝟙 A)
      (V.box.pure x V.unitObj) w ≪≫ V.pureIso (V.box.mapPure (𝟙 A) K.e x V.unitObj) (Iso.refl w)),
    appIso_assocNat_pure, appIso_middleApp_pure,
    appIso_of_iso (V.monoidal.tensorCompLeft A (V.monoidal.tensorHom K.e (𝟙 A)) K.m)
      (V.assocPure x V.unitObj w),
    appIso_of_iso (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) K.l) (V.assocPure x V.unitObj w)]
  simp only [appIso_tensorCompLeft_pure, appIso_tensorCompRight_pure, appIso_tensorHomIso_pure,
    K.appIso_assoc, K.appIso_leftUnit, K.appIso_rightUnit, appIso_refl,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl]
  simp only [categoryStruct_id_functor, Functor.id_obj,
    mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.symm_self_id_assoc, Iso.refl_trans, Iso.trans_refl]
  congr 2
  have h : K.m.functor.mapIso (V.pureIso (V.rightPure x).symm (K.leftUnitIso w)) =
      K.m.functor.mapIso (V.pureIso (Iso.refl _) (K.leftUnitIso w)) ≪≫
        K.m.functor.mapIso (V.pureIso (V.rightPure x).symm (Iso.refl _)) := by
    rw [mapIso_pureIso_trans, Iso.refl_trans, Iso.trans_refl]
  rw [h]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc (K.assocIso _ _ _), K.triangle_obj]
  simp only [mapIso_pureIso_trans_assoc, Iso.trans_refl]

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
