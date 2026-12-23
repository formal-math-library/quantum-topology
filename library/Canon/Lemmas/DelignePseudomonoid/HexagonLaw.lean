/-
The first hexagon equation for the cells of a braided category.
-/
import Canon.Lemmas.DelignePseudomonoid.Calculus

/-!
# The first hexagon equation

The cells of a braided monoidal category satisfy the first hexagon equation of a braided
pseudomonoid in `LinCat^ss_k`: at a pure tensor it is the first hexagon equation of the category.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  (K : V.BraidedCells A)

/-- The first hexagon equation of the category, for the isomorphisms on objects of its cells. -/
theorem BraidedCells.hexagon_obj (x y z : A) :
    K.assocIso x y z ≪≫ K.braidIso x (K.mul y z) ≪≫
        K.assocIso y z x =
      K.m.functor.mapIso (V.pureIso (K.braidIso x y) (Iso.refl z)) ≪≫
        K.assocIso y x z ≪≫
          K.m.functor.mapIso (V.pureIso (Iso.refl y) (K.braidIso x z)) := by
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  change (K.assocIso x y z).hom ≫ (K.braidIso x (K.mul y z)).hom ≫
      (K.assocIso y z x).hom =
    K.mulMap (K.braidIso x y).hom (𝟙 z) ≫ (K.assocIso y x z).hom ≫
      K.mulMap (𝟙 y) (K.braidIso x z).hom
  simp only [K.mulMap_eq, K.assocIso_hom, BraidedCells.braidIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Iso.hom_inv_id_assoc, MonoidalCategory.hom_inv_whiskerRight_assoc,
    MonoidalCategory.whiskerLeft_hom_inv_assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc,
    MonoidalCategory.hom_inv_whiskerRight_assoc, BraidedCategory.hexagon_forward_assoc]

/-- The cells of a braided category satisfy the first hexagon equation. -/
theorem BraidedCells.hexagonLaw :
    BalancedPseudomonoid.HexagonLaw V.symmetric.hexagonators K.m K.α K.c := by
  unfold BalancedPseudomonoid.HexagonLaw
  refine V.box.generates_pure₃.natTrans_ext ?_
  rintro ⟨⟨x, y⟩, z⟩
  dsimp only
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
    Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, app_comp,
    app_whiskerLeft, app_whiskerRight, app_associator_hom, app_id,
    categoryStruct_comp_functor, Functor.comp_obj,
    Functor.comp_map, Category.comp_id, Category.id_comp, Functor.map_id,
    Category.assoc]
  simp only [app_hom_eq, app_inv_eq, ← Functor.mapIso_hom, ← Iso.trans_hom]
  refine congrArg Iso.hom ?_
  simp only [appIso_symm, appIso_associator]
  let ea := V.assocPure x y z
  let eb := V.box.mapPure (V.symmetric.braiding.bApp A A) (𝟙 A) (V.box.pure x y) z ≪≫
    V.pureIso (V.braidPure x y) (Iso.refl z)
  rw [appIso_of_iso K.c ((V.monoidal.tensorHom (𝟙 A) K.m).functor.mapIso ea ≪≫
      V.box.mapPure (𝟙 A) K.m x (V.box.pure y z)),
    appIso_of_iso (V.symmetric.braiding.bNat (𝟙 A) K.m) ea,
    appIso_of_iso K.α ((V.symmetric.braiding.bApp A (V.monoidal.tensorObj A A)).functor.mapIso ea ≪≫
      V.braidPure x (V.box.pure y z)),
    appIso_of_iso K.α eb,
    appIso_of_iso (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) K.c)
      ((V.monoidal.assocApp A A A).functor.mapIso eb ≪≫ V.assocPure y x z),
    appIso_of_iso (V.monoidal.tensorCompLeft A (V.symmetric.braiding.bApp A A) K.m)
      ((V.monoidal.assocApp A A A).functor.mapIso eb ≪≫ V.assocPure y x z)]
  simp only [appIso_bNat_pure, appIso_hexR_pure, appIso_tensorHomIso_pure,
    appIso_tensorCompLeft_pure, appIso_tensorCompRight_pure,
    K.appIso_assoc, K.appIso_braid, appIso_refl, ea, eb,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl]
  simp only [categoryStruct_id_functor, Functor.id_obj,
    Functor.comp_obj, mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.trans_refl]
  congr 1
  rw [← Iso.trans_assoc (K.braidIso x _), ← Iso.trans_assoc (K.assocIso x y z),
    K.hexagon_obj]
  simp only [Iso.trans_assoc]

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
