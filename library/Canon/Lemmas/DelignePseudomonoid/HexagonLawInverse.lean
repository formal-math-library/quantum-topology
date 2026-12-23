/-
The second hexagon equation for the cells of a braided category.
-/
import Canon.Lemmas.DelignePseudomonoid.Calculus

/-!
# The second hexagon equation

The cells of a braided monoidal category satisfy the second hexagon equation of a braided
pseudomonoid in `LinCat^ss_k`: at a pure tensor it is the second hexagon equation of the category.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  (K : V.BraidedCells A)

/-- The second hexagon equation of the category, for the isomorphisms on objects of its
cells. -/
theorem BraidedCells.hexagon_obj' (x y z : A) :
    (K.assocIso x y z).symm ≪≫ K.braidIso (K.mul x y) z ≪≫
        (K.assocIso z x y).symm =
      K.m.functor.mapIso (V.pureIso (Iso.refl x) (K.braidIso y z)) ≪≫
        (K.assocIso x z y).symm ≪≫
          K.m.functor.mapIso (V.pureIso (K.braidIso x z) (Iso.refl y)) := by
  have hinv : ∀ a b c : A, (K.assocIso a b c).inv =
      (K.μ a (K.mul b c)).inv ≫ MonoidalCategoryStruct.whiskerLeft a (K.μ b c).inv ≫
        (MonoidalCategoryStruct.associator a b c).inv ≫
        MonoidalCategoryStruct.whiskerRight (K.μ a b).hom c ≫
        (K.μ (K.mul a b) c).hom := fun a b c => by
    rw [← cancel_epi (K.assocIso a b c).hom, Iso.hom_inv_id, K.assocIso_hom]
    simp
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  change (K.assocIso x y z).inv ≫ (K.braidIso (K.mul x y) z).hom ≫
      (K.assocIso z x y).inv =
    K.mulMap (𝟙 x) (K.braidIso y z).hom ≫ (K.assocIso x z y).inv ≫
      K.mulMap (K.braidIso x z).hom (𝟙 y)
  simp only [hinv, K.mulMap_eq, BraidedCells.braidIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Iso.hom_inv_id_assoc, MonoidalCategory.hom_inv_whiskerRight_assoc,
    MonoidalCategory.whiskerLeft_hom_inv_assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc,
    MonoidalCategory.whiskerLeft_hom_inv_assoc, BraidedCategory.hexagon_reverse_assoc]

/-- The cells of a braided category satisfy the second hexagon equation. -/
theorem BraidedCells.hexagonLaw' :
    BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators K.m K.α K.c := by
  unfold BalancedPseudomonoid.HexagonLaw'
  refine (V.box.generates_pure_of generatesSummands_id V.box.generates_pure).natTrans_ext ?_
  rintro ⟨x, y, z⟩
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
  let ea := V.box.assocInvPure (V.assocPure x y z)
  let eb := V.box.mapPure (𝟙 A) (V.symmetric.braiding.bApp A A) x (V.box.pure y z) ≪≫
    V.pureIso (Iso.refl x) (V.braidPure y z)
  rw [appIso_of_iso K.c ((V.monoidal.tensorHom K.m (𝟙 A)).functor.mapIso ea ≪≫
      V.box.mapPure K.m (𝟙 A) (V.box.pure x y) z),
    appIso_of_iso (V.symmetric.braiding.bNat K.m (𝟙 A)) ea,
    appIso_of_iso (Pseudomonoid.assocInv K.m K.α)
      ((V.symmetric.braiding.bApp (V.monoidal.tensorObj A A) A).functor.mapIso ea ≪≫
        V.braidPure (V.box.pure x y) z),
    appIso_of_iso (Pseudomonoid.assocInv K.m K.α) eb,
    appIso_of_iso (V.monoidal.tensorHomIso K.c (Iso.refl (𝟙 A)))
      ((V.monoidal.assocInvApp A A A).functor.mapIso eb ≪≫
        V.box.assocInvPure (V.assocPure x z y)),
    appIso_of_iso (V.monoidal.tensorCompRight (V.symmetric.braiding.bApp A A) K.m A)
      ((V.monoidal.assocInvApp A A A).functor.mapIso eb ≪≫
        V.box.assocInvPure (V.assocPure x z y))]
  simp only [appIso_bNat_pure, appIso_hexS_pure, appIso_tensorHomIso_pure,
    appIso_tensorCompLeft_pure, appIso_tensorCompRight_pure,
    K.appIso_assocInv, K.appIso_braid, appIso_refl, ea, eb,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl]
  simp only [categoryStruct_id_functor, Functor.id_obj,
    Functor.comp_obj, mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.trans_refl]
  congr 1
  rw [← Iso.trans_assoc (K.braidIso _ z), ← Iso.trans_assoc (K.assocIso x y z).symm,
    K.hexagon_obj']
  simp only [Iso.trans_assoc]

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
