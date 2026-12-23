/-
Braiding cells made from exchanges which need not form a braiding.
-/
import Canon.Lemmas.DelignePseudomonoid.BalancedModel
import Canon.Lemmas.DelignePseudomonoid.ObjectLaws

/-!
# Braiding cells of natural exchanges

For cells `K` of a braided category `A` in `LinCat^ss_k`, a natural family `e` of exchanges
`x ⊗ y ≅ y ⊗ x` gives a cell in the place of the braiding of `K`, without any hexagon equation.

* `ExchangeCell.exists_cell`: there is a cell with these components at the pure tensors.
* `ExchangeCell.hexagonLaw`: it satisfies the first hexagon law if `e` does.
* `ExchangeCell.hexagon_of_hexagonLaw'`: the second hexagon law gives that equation for `e`.
* `ExchangeCell.balanceLaw`, `ExchangeCell.twistUnitLaw`: the laws of an automorphism of the
  identity which is balanced for `e` and trivial on the unit.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace ExchangeCell

open FinSemisimpleLinCat DeligneSymMonBicat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  (K : V.BraidedCells A) (e : ∀ x y : A.carrier, x ⊗ y ≅ y ⊗ x)

/-- An exchange, read through the identifications of the multiplication. -/
def exchangeIso (x y : A.carrier) : K.mul x y ≅ K.mul y x :=
  (K.μ x y).symm ≪≫ e x y ≪≫ K.μ y x

variable (he : ∀ {x x' y y' : A.carrier} (f : x ⟶ x') (g : y ⟶ y'),
  (f ⊗ₘ g) ≫ (e x' y').hom = (e x y).hom ≫ (g ⊗ₘ f))

include he in
/-- A natural family of exchanges gives a cell in the place of the braiding. -/
theorem exists_cell :
    ∃ c : K.m ≅ V.symmetric.braiding.bApp A A ≫ K.m, ∀ x y : A.carrier,
      appIso c (V.box.pure x y) =
        exchangeIso K e x y ≪≫ (K.m.functor.mapIso (V.braidPure x y)).symm := by
  obtain ⟨c, hc⟩ := V.box.exists_iso_of_pure (F := K.m)
    (F' := V.symmetric.braiding.bApp A A ≫ K.m)
    (fun x y => (K.μ x y).symm ≪≫ (e x y ≪≫ K.μ y x) ≪≫
      (K.m.functor.mapIso (V.braidPure x y)).symm)
    fun {x x' y y'} f g => conj_natural (a' := f ⊗ₘ g)
      (by rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
            K.μ_natural])
      (by simp only [Iso.trans_hom, Category.assoc]
          rw [reassoc_of% (he f g), K.μ_natural])
      (((K.m.functor.map_comp _ _).symm.trans (congrArg K.m.functor.map
        (V.braidPure_natural f g))).trans (K.m.functor.map_comp _ _))
  exact ⟨c, fun x y => by rw [hc, exchangeIso]; simp only [Iso.trans_assoc]⟩

omit [BraidedCategory A] in
include he in
/-- An exchange is natural in the second factor. -/
theorem whiskerLeft_exchange (x : A.carrier) {y y' : A.carrier} (f : y ⟶ y') :
    x ◁ f ≫ (e x y').hom = (e x y).hom ≫ f ▷ x := by
  simpa using he (𝟙 x) f

omit [BraidedCategory A] in
include he in
/-- An exchange is natural in the first factor. -/
theorem whiskerRight_exchange {x x' : A.carrier} (f : x ⟶ x') (y : A.carrier) :
    f ▷ y ≫ (e x' y).hom = (e x y).hom ≫ y ◁ f := by
  simpa using he f (𝟙 y)

variable {c : K.m ≅ V.symmetric.braiding.bApp A A ≫ K.m}
  (hc : ∀ x y : A.carrier, appIso c (V.box.pure x y) =
    exchangeIso K e x y ≪≫ (K.m.functor.mapIso (V.braidPure x y)).symm)

include he in
/-- The first hexagon equation of the exchanges, for the isomorphisms on objects. -/
theorem hexagon_obj
    (hex : ∀ x y z : A.carrier, (α_ x y z).hom ≫ (e x (y ⊗ z)).hom ≫ (α_ y z x).hom =
      (e x y).hom ▷ z ≫ (α_ y x z).hom ≫ y ◁ (e x z).hom)
    (x y z : A) :
    K.assocIso x y z ≪≫ exchangeIso K e x (K.mul y z) ≪≫ K.assocIso y z x =
      K.m.functor.mapIso (V.pureIso (exchangeIso K e x y) (Iso.refl z)) ≪≫
        K.assocIso y x z ≪≫
          K.m.functor.mapIso (V.pureIso (Iso.refl y) (exchangeIso K e x z)) := by
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  change (K.assocIso x y z).hom ≫ (exchangeIso K e x (K.mul y z)).hom ≫
      (K.assocIso y z x).hom =
    K.mulMap (exchangeIso K e x y).hom (𝟙 z) ≫ (K.assocIso y x z).hom ≫
      K.mulMap (𝟙 y) (exchangeIso K e x z).hom
  simp only [K.mulMap_eq, K.assocIso_hom, exchangeIso, Iso.trans_hom, Iso.symm_hom,
    id_tensorHom, tensorHom_id, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.hom_inv_whiskerRight_assoc,
    MonoidalCategory.whiskerLeft_hom_inv_assoc]
  rw [reassoc_of% (whiskerLeft_exchange e he x (K.μ y z).hom),
    MonoidalCategory.hom_inv_whiskerRight_assoc,
    reassoc_of% (hex x y z)]

include he hc in
/-- Exchanges with the first hexagon equation satisfy the first hexagon law. -/
theorem hexagonLaw
    (hex : ∀ x y z : A.carrier, (α_ x y z).hom ≫ (e x (y ⊗ z)).hom ≫ (α_ y z x).hom =
      (e x y).hom ▷ z ≫ (α_ y x z).hom ≫ y ◁ (e x z).hom) :
    BalancedPseudomonoid.HexagonLaw V.symmetric.hexagonators K.m K.α c := by
  unfold BalancedPseudomonoid.HexagonLaw
  refine V.box.generates_pure₃.natTrans_ext ?_
  rintro ⟨⟨x, y⟩, z⟩
  dsimp only
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
    Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    app_comp,
    app_whiskerLeft, app_whiskerRight, app_associator_hom, app_id,
    categoryStruct_comp_functor, Functor.comp_obj,
    Functor.comp_map, Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id,
    Category.assoc]
  simp only [app_hom_eq, app_inv_eq, ← Functor.mapIso_hom, ← Iso.trans_hom]
  refine congrArg Iso.hom ?_
  simp only [appIso_symm, appIso_associator]
  let ea := V.assocPure x y z
  let eb := V.box.mapPure (V.symmetric.braiding.bApp A A) (𝟙 A) (V.box.pure x y) z ≪≫
    V.pureIso (V.braidPure x y) (Iso.refl z)
  rw [appIso_of_iso c ((V.monoidal.tensorHom (𝟙 A) K.m).functor.mapIso ea ≪≫
      V.box.mapPure (𝟙 A) K.m x (V.box.pure y z)),
    appIso_of_iso (V.symmetric.braiding.bNat (𝟙 A) K.m) ea,
    appIso_of_iso K.α ((V.symmetric.braiding.bApp A (V.monoidal.tensorObj A A)).functor.mapIso ea ≪≫
      V.braidPure x (V.box.pure y z)),
    appIso_of_iso K.α eb,
    appIso_of_iso (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) c)
      ((V.monoidal.assocApp A A A).functor.mapIso eb ≪≫ V.assocPure y x z),
    appIso_of_iso (V.monoidal.tensorCompLeft A (V.symmetric.braiding.bApp A A) K.m)
      ((V.monoidal.assocApp A A A).functor.mapIso eb ≪≫ V.assocPure y x z)]
  simp only [appIso_bNat_pure, appIso_hexR_pure, appIso_tensorHomIso_pure,
    appIso_tensorCompLeft_pure, appIso_tensorCompRight_pure,
    K.appIso_assoc, hc, appIso_refl, ea, eb,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl]
  simp only [categoryStruct_id_functor, Functor.id_obj,
    Functor.comp_obj, mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.trans_refl]
  congr 1
  rw [← Iso.trans_assoc (exchangeIso K e x _), ← Iso.trans_assoc (K.assocIso x y z),
    hexagon_obj K e he hex]
  simp only [Iso.trans_assoc]

include he hc in
/-- The second hexagon law gives the second hexagon equation of the exchanges. -/
theorem hexagon_of_hexagonLaw'
    (h : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators K.m K.α c)
    (x y z : A.carrier) :
    (α_ x y z).inv ≫ (e (x ⊗ y) z).hom ≫ (α_ z x y).inv =
      x ◁ (e y z).hom ≫ (α_ x z y).inv ≫ (e x z).hom ▷ y := by
  have hb : ∀ a b : A.carrier, V.braidObj K.m c a b = exchangeIso K e a b := fun a b => by
    rw [braidObj, hc]
    simp only [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  have ha : ∀ a b d : A.carrier, V.assocObj K.m K.α a b d = K.assocIso a b d := fun a b d => by
    ext
    simp [assocObj, K.appIso_assoc]
  have hinv : ∀ a b d : A.carrier, (K.assocIso a b d).inv =
      (K.μ a (K.mul b d)).inv ≫ a ◁ (K.μ b d).inv ≫ (α_ a b d).inv ≫ (K.μ a b).hom ▷ d ≫
        (K.μ (K.mul a b) d).hom := fun a b d => by
    rw [← cancel_epi (K.assocIso a b d).hom, Iso.hom_inv_id, K.assocIso_hom]
    simp
  have hobj := hexagon_assocObj' V h x y z
  simp only [hb, ha] at hobj
  have hobj' : (K.assocIso x y z).inv ≫ (exchangeIso K e (K.mul x y) z).hom ≫
      (K.assocIso z x y).inv =
    K.mulMap (𝟙 x) (exchangeIso K e y z).hom ≫ (K.assocIso x z y).inv ≫
      K.mulMap (exchangeIso K e x z).hom (𝟙 y) := congrArg Iso.hom hobj
  simp only [hinv, K.mulMap_eq, exchangeIso, Iso.trans_hom, Iso.symm_hom,
    id_tensorHom, tensorHom_id, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.hom_inv_whiskerRight_assoc,
    MonoidalCategory.whiskerLeft_hom_inv_assoc] at hobj'
  rw [reassoc_of% (whiskerRight_exchange e he (K.μ x y).hom z),
    MonoidalCategory.whiskerLeft_hom_inv_assoc,
    cancel_epi, cancel_epi] at hobj'
  simp only [← Category.assoc, cancel_mono] at hobj'
  simpa only [Category.assoc] using hobj'

include hc in
/-- At a pure tensor the double cell is the double exchange. -/
theorem app_doubleBraid (x y : A.carrier) :
    NatTrans.app (BalancedPseudomonoid.doubleBraid V.symmetric.syllepsis K.m c).hom
        (V.box.pure x y) =
      (K.μ x y).inv ≫ (e x y).hom ≫ (e y x).hom ≫ (K.μ x y).hom := by
  have hb := fun x y => congrArg Iso.hom (hc x y)
  simp only [exchangeIso, Iso.trans_hom, Iso.symm_hom, appIso, Category.assoc] at hb
  have hc' : NatTrans.app c.hom
      ((V.symmetric.braiding.bApp A A).functor.obj (V.box.pure x y)) =
      K.m.functor.map (V.braidPure x y).hom ≫ NatTrans.app c.hom (V.box.pure y x) ≫
        K.m.functor.map ((V.symmetric.braiding.bApp A A).functor.map (V.braidPure x y).inv) :=
    app_of_iso c.hom (V.braidPure x y)
  simp only [BalancedPseudomonoid.doubleBraid, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Iso.symm_hom, app_comp, app_whiskerLeft, app_whiskerRight,
    app_associator_inv, app_leftUnitor_hom, categoryStruct_comp_functor,
    categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj, Category.id_comp,
    Category.comp_id]
  rw [app_fullTwistIso_pure, hc']
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.map_inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% (hb x y), hb y x]
  simp

include he hc in
/-- An automorphism balanced for the exchanges satisfies the balance law. -/
theorem balanceLaw (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
    (ht : ∀ x y : A.carrier, θ.hom.app (x ⊗ y) =
      (e x y).hom ≫ (e y x).hom ≫ (θ.hom.app x ⊗ₘ θ.hom.app y)) :
    BalancedPseudomonoid.BalanceLaw V.symmetric.syllepsis K.m c (twistCell θ) := by
  unfold BalancedPseudomonoid.BalanceLaw
  refine V.box.generates_pure.natTrans_ext (F := K.m.functor) (F' := K.m.functor) ?_
  rintro ⟨x, y⟩
  dsimp only
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, app_comp, app_whiskerLeft,
    app_whiskerRight, app_leftUnitor_hom,
    app_leftUnitor_inv, app_rightUnitor_hom, app_rightUnitor_inv, app_tensorIdIso_pure,
    app_tensorIdIso_inv_pure, app_tensorHomIso_pure, app_doubleBraid K e hc,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj,
    Category.id_comp, Category.comp_id, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  change θ.hom.app (K.mul x y) =
    K.mulMap (θ.hom.app x) (θ.hom.app y) ≫ (K.μ x y).inv ≫
      (e x y).hom ≫ (e y x).hom ≫ (K.μ x y).hom
  have hn : (K.μ x y).hom ≫ θ.hom.app (K.mul x y) = θ.hom.app (x ⊗ y) ≫ (K.μ x y).hom :=
    θ.hom.naturality (K.μ x y).hom
  let tx : x ⟶ x := θ.hom.app x
  let ty : y ⟶ y := θ.hom.app y
  rw [← cancel_epi (K.μ x y).hom, hn, ht]
  simp only [Category.assoc]
  change (e x y).hom ≫ (e y x).hom ≫ (tx ⊗ₘ ty) ≫ (K.μ x y).hom =
    (K.μ x y).hom ≫ K.mulMap tx ty ≫ (K.μ x y).inv ≫
      (e x y).hom ≫ (e y x).hom ≫ (K.μ x y).hom
  rw [← reassoc_of% (K.μ_natural tx ty), Iso.hom_inv_id_assoc, reassoc_of% (he tx ty),
    reassoc_of% (he ty tx)]

/-- An automorphism of the identity which is trivial on the unit object satisfies the unit law of
a twist. -/
theorem twistUnitLaw (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
    (h1 : θ.hom.app (𝟙_ A.carrier) = 𝟙 (𝟙_ A.carrier)) :
    BalancedPseudomonoid.TwistUnitLaw K.e (twistCell θ) := by
  unfold BalancedPseudomonoid.TwistUnitLaw
  refine V.generates_unitObj.natTrans_ext (F := (K.e ≫ 𝟙 A).functor)
    (F' := (K.e ≫ 𝟙 A).functor) fun _ => ?_
  change θ.hom.app (K.e.functor.obj V.unitObj) = 𝟙 (K.e.functor.obj V.unitObj)
  have hn : K.ν.hom ≫ θ.hom.app (K.e.functor.obj V.unitObj) =
      θ.hom.app (𝟙_ A.carrier) ≫ K.ν.hom :=
    θ.hom.naturality K.ν.hom
  rw [← cancel_epi K.ν.hom, hn, h1]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end ExchangeCell

end BordismPresentation
