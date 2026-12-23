/-
The pentagon equation for the cells of a braided category.
-/
import Canon.Lemmas.DelignePseudomonoid.Calculus

/-!
# The pentagon equation

The cells of a braided monoidal category satisfy the pentagon equation of a pseudomonoid in
`LinCat^ss_k`: at a pure tensor it is the pentagon equation of the category.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  (K : V.BraidedCells A)

/-- The pentagon equation of the category, for the isomorphisms on objects of its cells. -/
theorem BraidedCells.pentagon_obj (x y z t : A) :
    K.m.functor.mapIso (V.pureIso (K.assocIso x y z) (Iso.refl t)) ≪≫
        K.assocIso x (K.mul y z) t ≪≫
          K.m.functor.mapIso (V.pureIso (Iso.refl x) (K.assocIso y z t)) =
      K.assocIso (K.mul x y) z t ≪≫
        K.assocIso x y (K.mul z t) := by
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  change K.mulMap (K.assocIso x y z).hom (𝟙 t) ≫
      (K.assocIso x (K.mul y z) t).hom ≫
      K.mulMap (𝟙 x) (K.assocIso y z t).hom =
    (K.assocIso (K.mul x y) z t).hom ≫
      (K.assocIso x y (K.mul z t)).hom
  simp only [K.mulMap_eq, K.assocIso_hom, MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc,
    MonoidalCategory.hom_inv_whiskerRight_assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc,
    MonoidalCategory.associator_naturality_middle_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  simp only [Iso.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [MonoidalCategory.pentagon_assoc, MonoidalCategory.associator_naturality_left_assoc,
    ← MonoidalCategory.associator_naturality_right_assoc,
    MonoidalCategory.whisker_exchange_assoc]

/-- The cells of a braided category satisfy the pentagon equation. -/
theorem BraidedCells.pentagonLaw :
    Pseudomonoid.PentagonLaw V.monoidal.pentagonator K.m K.α := by
  unfold Pseudomonoid.PentagonLaw
  refine (V.box.generates_pure_of V.box.generates_pure₃ generatesSummands_id).natTrans_ext ?_
  rintro ⟨⟨⟨x, y⟩, z⟩, t⟩
  dsimp only
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
    Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, app_comp,
    app_whiskerLeft, app_whiskerRight, app_associator_hom, app_id,
    categoryStruct_comp_functor, Functor.comp_obj,
    Functor.comp_map, Category.comp_id, Category.id_comp, Functor.map_id,
    Category.assoc]
  simp only [app_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom]
  refine congrArg Iso.hom ?_
  simp only [appIso_symm, appIso_associator]
  let ea := V.box.mapPure (V.monoidal.assocApp A A A) (𝟙 A) (V.box.pure (V.box.pure x y) z) t ≪≫
    V.pureIso (V.assocPure x y z) (Iso.refl t)
  let ez := V.assocPure (V.box.pure x y) z t
  rw [appIso_tensorRightIso₂₃_pure, appIso_pentagonator_pure,
    appIso_of_iso K.α ((V.monoidal.tensorHom (V.monoidal.tensorHom (𝟙 A) K.m) (𝟙 A)).functor.mapIso
        ea ≪≫
      V.box.mapPure (V.monoidal.tensorHom (𝟙 A) K.m) (𝟙 A) (V.box.pure x (V.box.pure y z)) t ≪≫
      V.pureIso (V.box.mapPure (𝟙 A) K.m x (V.box.pure y z)) (Iso.refl t)),
    appIso_of_iso (V.monoidal.assocNat (𝟙 A) K.m (𝟙 A)) ea,
    appIso_of_iso (V.monoidal.tensorLeftIso₂₃ A K.α)
      ((V.monoidal.assocApp A (V.monoidal.tensorObj A A) A).functor.mapIso ea ≪≫
        V.assocPure x (V.box.pure y z) t),
    appIso_of_iso K.α
      (V.box.mapPure (V.monoidal.tensorHom K.m (𝟙 A)) (𝟙 A) (V.box.pure (V.box.pure x y) z) t ≪≫
        V.pureIso (V.box.mapPure K.m (𝟙 A) (V.box.pure x y) z) (Iso.refl t)),
    appIso_of_iso (V.monoidal.tensorInterchange₂ K.m K.m) ez,
    appIso_of_iso K.α ((V.monoidal.tensorHom (V.monoidal.tensorHom (𝟙 A) (𝟙 A)) K.m).functor.mapIso
        ez ≪≫
      V.box.mapPure (V.monoidal.tensorHom (𝟙 A) (𝟙 A)) K.m (V.box.pure x y) (V.box.pure z t) ≪≫
      V.pureIso (V.box.mapPure (𝟙 A) (𝟙 A) x y) (Iso.refl _)),
    appIso_of_iso (V.monoidal.assocNat (𝟙 A) (𝟙 A) K.m) ez]
  simp only [appIso_assocNat_pure, appIso_tensorLeftIso₂₃_pure, appIso_tensorInterchange₂_pure,
    K.appIso_assoc, ea, ez,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl]
  simp only [categoryStruct_id_functor, Functor.id_obj,
    Functor.comp_obj, mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.symm_self_id_assoc, Iso.trans_refl]
  congr 2
  have h₁ : ∀ {a b c : A} (f : a ≅ b) (g : b ≅ c),
      K.m.functor.mapIso (V.pureIso (f ≪≫ g) (Iso.refl t)) =
        K.m.functor.mapIso (V.pureIso f (Iso.refl t)) ≪≫
          K.m.functor.mapIso (V.pureIso g (Iso.refl t)) := fun f g => by
    rw [mapIso_pureIso_trans, Iso.refl_trans]
  have h₂ : ∀ {a b c : A} (f : a ≅ b) (g : b ≅ c),
      K.m.functor.mapIso (V.pureIso (Iso.refl x) (f ≪≫ g)) =
        K.m.functor.mapIso (V.pureIso (Iso.refl x) f) ≪≫
          K.m.functor.mapIso (V.pureIso (Iso.refl x) g) := fun f g => by
    rw [mapIso_pureIso_trans, Iso.refl_trans]
  rw [h₁, h₂, V.pureIso_refl, Functor.mapIso_refl, Iso.refl_trans]
  simp only [Iso.trans_assoc]
  congr 1
  rw [← Iso.trans_assoc (K.assocIso x _ t), ← Iso.trans_assoc (K.m.functor.mapIso _),
    K.pentagon_obj, Iso.trans_assoc]

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
