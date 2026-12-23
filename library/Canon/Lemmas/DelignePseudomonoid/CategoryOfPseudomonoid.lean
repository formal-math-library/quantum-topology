/-
The balanced braided monoidal category of a balanced pseudomonoid of linear categories.
-/
import Canon.Lemmas.DelignePseudomonoid.BalanceLaw
import Canon.Lemmas.DelignePseudomonoid.IdentityImage
import Canon.Lemmas.DelignePseudomonoid.ObjectLaws
import Canon.Lemmas.DelignePseudomonoid.ObjectNaturality
import Canon.TensorCat.Ribbon

/-!
# The category of a balanced pseudomonoid

The underlying category of a balanced pseudomonoid `P` of `LinCat^ss_k` is a balanced braided
monoidal category, with `x ⊗ y = m (x ⊠ y)` and the components of the cells of `P` as structure
isomorphisms.

* `DeligneSymMonBicat.exists_isBalancedCategoryOfImage_idHom`: this category is the balanced
  category of the image of `P` under the identity homomorphism.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)

section Cells

variable {A : FinSemisimpleLinCat.{w, v, u} k} {m : V.monoidal.tensorObj A A ⟶ A}
  {c : m ≅ V.symmetric.braiding.bApp A A ≫ m}

/-- The component at a pure tensor of the double braiding is the composite of two braiding
isomorphisms on objects. -/
theorem app_doubleBraid_pure (x y : A) :
    NatTrans.app (BalancedPseudomonoid.doubleBraid V.symmetric.syllepsis m c).hom
        (V.box.pure x y) =
      (V.braidObj m c x y).hom ≫ (V.braidObj m c y x).hom := by
  have hb : ∀ a b : A, NatTrans.app c.hom (V.box.pure a b) =
      (V.braidObj m c a b).hom ≫ m.functor.map (V.braidPure a b).inv := fun a b =>
    congrArg Iso.hom (V.appIso_braid_eq m c a b)
  have hc : NatTrans.app c.hom
      ((V.symmetric.braiding.bApp A A).functor.obj (V.box.pure x y)) =
      m.functor.map (V.braidPure x y).hom ≫ NatTrans.app c.hom (V.box.pure y x) ≫
        m.functor.map ((V.symmetric.braiding.bApp A A).functor.map (V.braidPure x y).inv) :=
    app_of_iso c.hom (V.braidPure x y)
  simp only [BalancedPseudomonoid.doubleBraid, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Iso.symm_hom, app_comp, app_whiskerLeft, app_whiskerRight,
    app_associator_inv, app_leftUnitor_hom, categoryStruct_comp_functor,
    categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj, Category.id_comp,
    Category.comp_id]
  rw [app_fullTwistIso_pure, hc, hb x y, hb y x]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id, Category.id_comp,
    ← Functor.map_comp_assoc, ← Functor.map_comp]
  simp

/-- The balance law gives the balance equation on objects. -/
theorem app_twist_mulObj {t : 𝟙 A ≅ 𝟙 A}
    (h : BalancedPseudomonoid.BalanceLaw V.symmetric.syllepsis m c t) (x y : A) :
    NatTrans.app t.hom (V.mulObj m x y) =
      (V.braidObj m c x y).hom ≫ (V.braidObj m c y x).hom ≫
        V.mulHom m (NatTrans.app t.hom x) (NatTrans.app t.hom y) := by
  unfold BalancedPseudomonoid.BalanceLaw at h
  have h' := congrArg (fun η => NatTrans.app η (V.box.pure x y)) h
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, app_comp, app_whiskerLeft,
    app_whiskerRight, app_leftUnitor_hom, app_leftUnitor_inv, app_rightUnitor_hom,
    app_rightUnitor_inv, app_tensorIdIso_pure, app_tensorIdIso_inv_pure, app_tensorHomIso_pure,
    app_doubleBraid_pure,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj,
    Category.id_comp, Category.comp_id, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id] at h'
  refine h'.trans ?_
  erw [← Category.assoc, V.braidObj_natural, Category.assoc, V.braidObj_natural]


variable {e : V.monoidal.tensorUnit.unit ⟶ A}
  {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
  {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}

/-- Cells which satisfy the pentagon, triangle and hexagon equations make a braided monoidal
category of the category `A`, for which the identity of `A` is a braided monoidal equivalence. -/
theorem exists_isBraidedEquivalenceOf_refl
    (hp : Pseudomonoid.PentagonLaw V.monoidal.pentagonator m α)
    (ht : Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l r)
    (hh : BalancedPseudomonoid.HexagonLaw V.symmetric.hexagonators m α c)
    (hh' : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators m α c) :
    ∃ (_ : MonoidalCategory A.carrier) (_ : BraidedCategory A.carrier),
      (∀ t : 𝟙 A ≅ 𝟙 A, BalancedPseudomonoid.BalanceLaw V.symmetric.syllepsis m c t →
        ∀ x y : A.carrier, NatTrans.app t.hom (x ⊗ y) =
          (β_ x y).hom ≫ (β_ y x).hom ≫ (NatTrans.app t.hom x ⊗ₘ NatTrans.app t.hom y)) ∧
        V.IsBraidedEquivalenceOf m e α l r c (@CategoryTheory.Equivalence.refl A.carrier _) := by
  let : MonoidalCategoryStruct A.carrier :=
    { tensorObj := fun x y => V.mulObj m x y
      tensorHom := fun f g => V.mulHom m f g
      whiskerLeft := fun x _ _ g => V.mulHom m (𝟙 x) g
      whiskerRight := fun f y => V.mulHom m f (𝟙 y)
      tensorUnit := e.functor.obj V.unitObj
      associator := fun x y z => V.assocObj m α x y z
      leftUnitor := fun x => V.leftUnitObj m e l x
      rightUnitor := fun x => V.rightUnitObj m e r x }
  let : MonoidalCategory A.carrier := MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun x y => V.mulHom_id m x y)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (V.mulHom_comp m f₁ g₁ f₂ g₂).symm)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (associator_naturality := fun f g h => V.assocObj_natural m α f g h)
    (leftUnitor_naturality := fun f => V.leftUnitObj_natural m e l f)
    (rightUnitor_naturality := fun f => V.rightUnitObj_natural m e r f)
    (pentagon := fun x y z t => congrArg Iso.hom (V.pentagon_assocObj hp x y z t))
    (triangle := fun x w => congrArg Iso.hom (V.triangle_assocObj ht x w))
  let : BraidedCategory A.carrier :=
    { braiding := fun x y => V.braidObj m c x y
      braiding_naturality_right := fun x _ _ f => V.braidObj_natural m c (𝟙 x) f
      braiding_naturality_left := fun f z => V.braidObj_natural m c f (𝟙 z)
      hexagon_forward := fun x y z => congrArg Iso.hom (V.hexagon_assocObj hh x y z)
      hexagon_reverse := fun x y z => congrArg Iso.hom (V.hexagon_assocObj' hh' x y z) }
  refine ⟨inferInstance, inferInstance, fun t h x y => V.app_twist_mulObj h x y,
    inferInstanceAs (𝟭 A.carrier).Additive, inferInstanceAs ((𝟭 A.carrier).Linear k),
    fun _ _ => Iso.refl _, Iso.refl _, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun f g => (Category.comp_id _).trans (Category.id_comp _).symm
  · intro X Y W
    change (V.assocObj m α X Y W).hom ≫ 𝟙 _ ≫ V.mulHom m (𝟙 X) (𝟙 (V.mulObj m Y W)) =
      𝟙 _ ≫ V.mulHom m (𝟙 (V.mulObj m X Y)) (𝟙 W) ≫ (V.assocObj m α X Y W).hom
    simp only [mulHom_id, Category.id_comp]
    exact Category.comp_id _
  · intro X
    change (V.leftUnitObj m e l X).hom =
      𝟙 _ ≫ V.mulHom m (𝟙 (e.functor.obj V.unitObj)) (𝟙 X) ≫ (V.leftUnitObj m e l X).hom
    simp only [mulHom_id, Category.id_comp]
  · intro X
    change (V.rightUnitObj m e r X).hom =
      𝟙 _ ≫ V.mulHom m (𝟙 X) (𝟙 (e.functor.obj V.unitObj)) ≫ (V.rightUnitObj m e r X).hom
    simp only [mulHom_id, Category.id_comp]
  · exact fun X Y => (Category.comp_id _).trans (Category.id_comp _).symm

end Cells

/-- The underlying category of a balanced pseudomonoid of `LinCat^ss_k`. -/
abbrev carrierObj (P : BalancedPseudomonoid V.toSymMonBicat) : FinSemisimpleLinCat.{w, v, u} k :=
  P.carrier

/-- Every balanced pseudomonoid of `LinCat^ss_k` makes a balanced braided monoidal category of
its underlying category, and this category is the balanced category of its image under the
identity homomorphism. -/
theorem exists_isBalancedCategoryOfImage_idHom (P : BalancedPseudomonoid V.toSymMonBicat) :
    ∃ (_ : MonoidalCategory (V.carrierObj P).carrier)
      (_ : BraidedCategory (V.carrierObj P).carrier)
      (θ : 𝟭 (V.carrierObj P).carrier ≅ 𝟭 (V.carrierObj P).carrier),
      V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat) P
        (V.carrierObj P).carrier θ := by
  let Q : Pseudomonoid V.monoidal := P.toPseudomonoid
  let θ : 𝟙 (V.carrierObj P) ≅ 𝟙 (V.carrierObj P) := P.twist
  obtain ⟨i, j, hθ, h₀, h₁, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ :=
    V.exists_isBraidedEquivalenceOf_refl (A := V.carrierObj P) P.pentagon P.triangle P.hexagon
      P.hexagon'
  refine ⟨i, j, NatIso.ofComponents
      (fun x => appIso θ x)
      (fun f => NatTrans.naturality θ.hom f),
    fun X Y => hθ θ P.balance X Y,
    CategoryTheory.Equivalence.refl (C := (V.carrierObj P).carrier), h₀, h₁,
    ⟨h₀, h₁, τ, ε, hnat, fun X Y W => ?_, fun X => ?_, fun X => ?_, fun X Y => ?_⟩,
    fun X => (V.appIso_mapTwist_id θ X).symm⟩
  · exact (hassoc X Y W).trans (congrArg (fun t => (τ (X ⊗ Y) W).hom ≫
      V.mulHom P.mul (τ X Y).hom (𝟙 W) ≫ t) (V.assocObj_id Q X Y W).symm)
  · exact (hleft X).trans (congrArg (fun t => (τ (𝟙_ _) X).hom ≫
      V.mulHom P.mul ε.hom (𝟙 X) ≫ t) (V.leftUnitObj_id Q X).symm)
  · exact (hright X).trans (congrArg (fun t => (τ X (𝟙_ _)).hom ≫
      V.mulHom P.mul (𝟙 X) ε.hom ≫ t) (V.rightUnitObj_id Q X).symm)
  · exact (hbraid X Y).trans (congrArg (fun t => (τ X Y).hom ≫ t)
      (V.braidObj_id P.braid X Y).symm)

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
