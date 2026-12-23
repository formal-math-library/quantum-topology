/-
The balance equation for the cells of a balanced braided category.
-/
import Canon.Lemmas.DelignePseudomonoid.Calculus
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced

/-!
# The balance and unit equations of a twist

For cells `K` of a braided monoidal category `A` and a twist `θ` of `A`, the cell `θ` satisfies
the balance equation and the unit equation of a balanced pseudomonoid.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  (K : V.BraidedCells A)

/-- The full twist of the syllepsis at a pure tensor is the double symmetry. -/
theorem app_fullTwistIso_pure (V : DeligneSymMonBicat.{w, v, u} k)
    {C D : FinSemisimpleLinCat.{w, v, u} k} (x : C) (y : D) :
    NatTrans.app (V.symmetric.syllepsis.fullTwistIso C D).hom (V.box.pure x y) =
      (V.symmetric.braiding.bApp D C).functor.map (V.braidPure x y).hom ≫
        (V.braidPure y x).hom := by
  have hσ := (Iso.eq_comp_inv (V.box.braidInvPure V.symmetric.braiding (V.braidPure y x))).2
    (V.syllepsis_pure x y)
  have hu := V.app_bCounitIso_bApp (C := D) (D := C) (V.box.pure y x)
  change (V.symmetric.braiding.bApp D C).functor.map
      (NatTrans.app (V.symmetric.syllepsis.app C D).hom (V.box.pure x y)) ≫
    NatTrans.app (V.symmetric.braiding.bCounitIso D C).hom (V.box.pure x y) = _
  rw [hσ, DeligneBox.braidInvPure]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, appIso, Functor.map_comp,
    Category.assoc]
  congr 1
  have h2 : (V.symmetric.braiding.bApp D C).functor.map
        ((V.symmetric.braiding.bInvApp D C).functor.map (V.braidPure y x).hom) ≫
      NatTrans.app (V.symmetric.braiding.bCounitIso D C).hom (V.box.pure x y) =
      NatTrans.app (V.symmetric.braiding.bCounitIso D C).hom
        ((V.symmetric.braiding.bApp D C).functor.obj (V.box.pure y x)) ≫
        (V.braidPure y x).hom :=
    NatTrans.naturality (V.symmetric.braiding.bCounitIso D C).hom (V.braidPure y x).hom
  refine (congrArg _ h2).trans ?_
  rw [← Category.assoc]
  refine (congrArg (fun t => t ≫ (V.braidPure y x).hom) hu).trans (Category.id_comp _)

/-- The component at a pure tensor of the double braiding of the cells is the double braiding of
the category. -/
theorem BraidedCells.app_doubleBraid (x y : A) :
    NatTrans.app (BalancedPseudomonoid.doubleBraid V.symmetric.syllepsis K.m K.c).hom
        (V.box.pure x y) =
      (K.μ x y).inv ≫ (β_ x y).hom ≫ (β_ y x).hom ≫ (K.μ x y).hom := by
  have hb := fun x y => congrArg Iso.hom (K.appIso_braid x y)
  simp only [braidIso, Iso.trans_hom, Iso.symm_hom, appIso, Category.assoc]
    at hb
  have hc : NatTrans.app K.c.hom
      ((V.symmetric.braiding.bApp A A).functor.obj (V.box.pure x y)) =
      K.m.functor.map (V.braidPure x y).hom ≫ NatTrans.app K.c.hom (V.box.pure y x) ≫
        K.m.functor.map ((V.symmetric.braiding.bApp A A).functor.map (V.braidPure x y).inv) :=
    app_of_iso K.c.hom (V.braidPure x y)
  simp only [BalancedPseudomonoid.doubleBraid, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Iso.symm_hom, app_comp, app_whiskerLeft, app_whiskerRight,
    app_associator_inv, app_leftUnitor_hom, categoryStruct_comp_functor,
    categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj, Category.id_comp,
    Category.comp_id]
  rw [app_fullTwistIso_pure, hc]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.map_inv_hom_id, Functor.map_id, Category.id_comp,
    reassoc_of% (hb x y), hb y x]
  simp

/-- The cells of a balanced braided category satisfy the balance equation. -/
theorem BraidedCells.balanceLaw (t : 𝟙 A ≅ 𝟙 A)
    (ht : ∀ x y : A, NatTrans.app t.hom (x ⊗ y) =
      (β_ x y).hom ≫ (β_ y x).hom ≫ (NatTrans.app t.hom x ⊗ₘ NatTrans.app t.hom y)) :
    BalancedPseudomonoid.BalanceLaw V.symmetric.syllepsis K.m K.c t := by
  unfold BalancedPseudomonoid.BalanceLaw
  refine V.box.generates_pure.natTrans_ext (F := K.m.functor) (F' := K.m.functor) ?_
  rintro ⟨x, y⟩
  dsimp only
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, app_comp, app_whiskerLeft, app_whiskerRight, app_leftUnitor_hom,
    app_leftUnitor_inv, app_rightUnitor_hom, app_rightUnitor_inv, app_tensorIdIso_pure,
    app_tensorIdIso_inv_pure, app_tensorHomIso_pure, K.app_doubleBraid,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj,
    Category.id_comp, Category.comp_id, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  change NatTrans.app t.hom (K.mul x y) =
    K.mulMap (NatTrans.app t.hom x) (NatTrans.app t.hom y) ≫ (K.μ x y).inv ≫
      (β_ x y).hom ≫ (β_ y x).hom ≫ (K.μ x y).hom
  have hn : (K.μ x y).hom ≫ NatTrans.app t.hom (K.mul x y) =
      NatTrans.app t.hom (x ⊗ y) ≫ (K.μ x y).hom :=
    NatTrans.naturality t.hom (K.μ x y).hom
  rw [← cancel_epi (K.μ x y).hom, hn, ht]
  simp only [Category.assoc]
  let tx : x ⟶ x := NatTrans.app t.hom x
  let ty : y ⟶ y := NatTrans.app t.hom y
  change (β_ x y).hom ≫ (β_ y x).hom ≫ (tx ⊗ₘ ty) ≫ (K.μ x y).hom =
    (K.μ x y).hom ≫ K.mulMap tx ty ≫ (K.μ x y).inv ≫
      (β_ x y).hom ≫ (β_ y x).hom ≫ (K.μ x y).hom
  rw [← reassoc_of% (K.μ_natural tx ty), Iso.hom_inv_id_assoc,
    BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc]

/-- The cells of a balanced braided category satisfy the unit equation of the twist. -/
theorem BraidedCells.twistUnitLaw (t : 𝟙 A ≅ 𝟙 A)
    (ht : ∀ x y : A, NatTrans.app t.hom (x ⊗ y) =
      (β_ x y).hom ≫ (β_ y x).hom ≫ (NatTrans.app t.hom x ⊗ₘ NatTrans.app t.hom y)) :
    BalancedPseudomonoid.TwistUnitLaw K.e t := by
  have h1 : NatTrans.app t.hom (𝟙_ A.carrier) = 𝟙 (𝟙_ A.carrier) :=
    BalancedCategory.twist_unit_of_tensor (fun x => appIso t x)
      (fun f => NatTrans.naturality t.hom f) ht
  unfold BalancedPseudomonoid.TwistUnitLaw
  refine V.generates_unitObj.natTrans_ext (F := (K.e ≫ 𝟙 A).functor)
    (F' := (K.e ≫ 𝟙 A).functor) fun _ => ?_
  change NatTrans.app t.hom (K.e.functor.obj V.unitObj) = 𝟙 (K.e.functor.obj V.unitObj)
  have hn : K.ν.hom ≫ NatTrans.app t.hom (K.e.functor.obj V.unitObj) =
      NatTrans.app t.hom (𝟙_ A.carrier) ≫ K.ν.hom :=
    NatTrans.naturality t.hom K.ν.hom
  rw [← cancel_epi K.ν.hom, hn, h1]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
