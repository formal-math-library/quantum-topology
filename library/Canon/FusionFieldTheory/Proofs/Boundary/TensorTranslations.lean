/-
Translations of one factor of a tensor product of two boundaries.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendTransport
import Canon.Lemmas.FusionFieldTheory.Boundary.TranslationFactor
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorReading

/-!
# Translations in a tensor product of boundaries

A pair of boundaries `(u, v)` is `u` beside the unit followed by the identity beside `v`, and the
latter is labelled by an external product of a regular bimodule category and a regular boundary.
So the tensor product of the regular boundaries of `C` and `D` is that of `C ⊠ D`, a translation
of one factor being the translation by that object beside the unit.

* `FusionFieldTheory.Boundary.exchangeIso`: the two orders of a pair, `swap_eq_self` for units.
* `FusionFieldTheory.Boundary.exists_tensor_translations_fst`,
  `FusionFieldTheory.Boundary.exists_tensor_translations_snd`: the two factors.
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat CobordismLow.DimensionTwo.DualPart HigherCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w u₁

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u₁} 2} {hT : IsSymmetricMonoidalComplete T}

section Exchange

variable {e x y q : LabelBicat hT oneLabel}

/-- Exchanging the factors twice changes nothing. -/
theorem swap_swap (w : TensorObj hT x y q) : w.swap.swap = w := by
  have h : w.swap.swap.pair = w.pair :=
    (labelMap_obj_comp hT (h := 𝟙 twoLabel) (SegalGamma.hom_ext (by decide +revert))
      w.pair).symm.trans (obj_idLabel w.pair)
  rcases hs : w.swap.swap with ⟨p, h₀, h₁, h₂⟩
  rw [hs] at h
  cases w
  cases h
  rfl

/-- The pair of units over no labels is fixed by the exchange. -/
theorem swap_eq_self (w : TensorObj hT e e q) (o : LabelBicat hT noLabel)
    (h : (labelMap hT (SegalGamma.unitHom twoLabel)).obj o = w.pair) : w.swap = w := by
  have h' : w.swap.pair = w.pair := by
    refine Eq.trans ?_ h
    change (labelMap hT TensorObj.swapLabel).obj w.pair = _
    rw [← h]
    exact (labelMap_obj_comp hT (h := SegalGamma.unitHom twoLabel)
      (SegalGamma.hom_ext (by decide +revert)) o).symm
  rcases hs : w.swap with ⟨p, h₀, h₁, h₂⟩
  rw [hs] at h'
  cases w
  cases h'
  rfl

/-- When the pair of units is fixed by the exchange, the two orders of a pair of boundaries
differ by an isomorphism natural in both. -/
def exchangeIso {ue : TensorObj hT e e e} {wq : TensorObj hT y x q} {wm : TensorObj hT x y q}
    (hue : ue.swap = ue) (hwm : wm.swap = wq) :
    TensorObj.tensor ue wq ≅
      (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙
        TensorObj.tensor ue wm :=
  TensorObj.swapIso ue wq ≪≫ eqToIso (by rw [hue, ← hwm, swap_swap])

end Exchange

section Split

variable {e x y q : LabelBicat hT oneLabel} {ue : TensorObj hT e e e} {w₁ : TensorObj hT x e x}
  {w₂ : TensorObj hT e y y} {wm : TensorObj hT x y q}

/-- A pair is the first boundary followed by the identity beside the second. -/
def tensorSplitFst
    (hr : TensorObj.tensorAt ue w₁ (𝟭 (e ⟶ x)) ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _)
    (u : e ⟶ x) (v : e ⟶ y) :
    (TensorObj.tensor ue wm).obj (u, v) ≅ u ≫ (TensorObj.tensor w₁ wm).obj (𝟙 x, v) :=
  (TensorObj.tensor ue wm).mapIso (Iso.prod (ρ_ u).symm (λ_ v).symm) ≪≫
    (TensorObj.interchangeApp ue w₁ wm u (𝟙 e) (𝟙 x) v).symm ≪≫
      Bicategory.whiskerRightIso (hr.app u) _

/-- The splitting is natural in the first boundary. -/
theorem tensorSplitFst_naturality
    (hr : TensorObj.tensorAt ue w₁ (𝟭 (e ⟶ x)) ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _)
    {u : e ⟶ x} (φ : u ⟶ u) (v : e ⟶ y) :
    (TensorObj.tensor ue wm).map (Prod.mkHom φ (𝟙 v)) ≫ (tensorSplitFst hr u v).hom =
      (tensorSplitFst hr u v).hom ≫ φ ▷ (TensorObj.tensor w₁ wm).obj (𝟙 x, v) := by
  have h₁ : (TensorObj.tensor ue wm).map (Prod.mkHom φ (𝟙 v)) ≫
      (TensorObj.tensor ue wm).map (Prod.mkHom (ρ_ u).inv (λ_ v).inv) =
        (TensorObj.tensor ue wm).map (Prod.mkHom (ρ_ u).inv (λ_ v).inv) ≫
          (TensorObj.tensor ue wm).map (Prod.mkHom (φ ▷ 𝟙 x) (𝟙 (𝟙 e) ▷ v)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    simp
  have h₂ : (TensorObj.tensor ue wm).map (Prod.mkHom (φ ▷ 𝟙 x) (𝟙 (𝟙 e) ▷ v)) ≫
      (TensorObj.interchangeApp ue w₁ wm u (𝟙 e) (𝟙 x) v).inv =
        (TensorObj.interchangeApp ue w₁ wm u (𝟙 e) (𝟙 x) v).inv ≫
          (TensorObj.tensor ue w₁).map (Prod.mkHom φ (𝟙 (𝟙 e))) ▷ _ := by
    rw [Iso.comp_inv_eq, Category.assoc,
      BicatCoslice.whiskerRight_tensor_interchangeApp ue w₁ wm φ (𝟙 (𝟙 e)), Iso.inv_hom_id_assoc]
  have key : ∀ r : (TensorObj.tensor ue w₁).obj (u, 𝟙 e) ⟶ u,
      (TensorObj.tensor ue w₁).map (Prod.mkHom φ (𝟙 (𝟙 e))) ≫ r = r ≫ φ →
        (TensorObj.tensor ue wm).map (Prod.mkHom φ (𝟙 v)) ≫
            (TensorObj.tensor ue wm).map (Prod.mkHom (ρ_ u).inv (λ_ v).inv) ≫
              (TensorObj.interchangeApp ue w₁ wm u (𝟙 e) (𝟙 x) v).inv ≫
                r ▷ (TensorObj.tensor w₁ wm).obj (𝟙 x, v) =
          ((TensorObj.tensor ue wm).map (Prod.mkHom (ρ_ u).inv (λ_ v).inv) ≫
              (TensorObj.interchangeApp ue w₁ wm u (𝟙 e) (𝟙 x) v).inv ≫
                r ▷ (TensorObj.tensor w₁ wm).obj (𝟙 x, v)) ≫
            φ ▷ (TensorObj.tensor w₁ wm).obj (𝟙 x, v) := fun r h₃ => by
    rw [reassoc_of% h₁, reassoc_of% h₂, ← Bicategory.comp_whiskerRight, h₃,
      Bicategory.comp_whiskerRight]
    simp only [Category.assoc]
  exact key (hr.hom.app u) (hr.hom.naturality φ)

/-- A pair is the second boundary followed by the first beside the identity. -/
def tensorSplitSnd
    (hl : TensorObj.tensorAt ue w₂ ((Functor.const (e ⟶ y)).obj (𝟙 e)) (𝟭 _) ≅ 𝟭 _)
    (u : e ⟶ x) (v : e ⟶ y) :
    (TensorObj.tensor ue wm).obj (u, v) ≅ v ≫ (TensorObj.tensor w₂ wm).obj (u, 𝟙 y) :=
  (TensorObj.tensor ue wm).mapIso (Iso.prod (λ_ u).symm (ρ_ v).symm) ≪≫
    (TensorObj.interchangeApp ue w₂ wm (𝟙 e) v u (𝟙 y)).symm ≪≫
      Bicategory.whiskerRightIso (hl.app v) _

/-- The splitting is natural in the second boundary. -/
theorem tensorSplitSnd_naturality
    (hl : TensorObj.tensorAt ue w₂ ((Functor.const (e ⟶ y)).obj (𝟙 e)) (𝟭 _) ≅ 𝟭 _)
    (u : e ⟶ x) {v : e ⟶ y} (ψ : v ⟶ v) :
    (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 u) ψ) ≫ (tensorSplitSnd hl u v).hom =
      (tensorSplitSnd hl u v).hom ≫ ψ ▷ (TensorObj.tensor w₂ wm).obj (u, 𝟙 y) := by
  have h₁ : (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 u) ψ) ≫
      (TensorObj.tensor ue wm).map (Prod.mkHom (λ_ u).inv (ρ_ v).inv) =
        (TensorObj.tensor ue wm).map (Prod.mkHom (λ_ u).inv (ρ_ v).inv) ≫
          (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 (𝟙 e) ▷ u) (ψ ▷ 𝟙 y)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    simp
  have h₂ : (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 (𝟙 e) ▷ u) (ψ ▷ 𝟙 y)) ≫
      (TensorObj.interchangeApp ue w₂ wm (𝟙 e) v u (𝟙 y)).inv =
        (TensorObj.interchangeApp ue w₂ wm (𝟙 e) v u (𝟙 y)).inv ≫
          (TensorObj.tensor ue w₂).map (Prod.mkHom (𝟙 (𝟙 e)) ψ) ▷ _ := by
    rw [Iso.comp_inv_eq, Category.assoc,
      BicatCoslice.whiskerRight_tensor_interchangeApp ue w₂ wm (𝟙 (𝟙 e)) ψ, Iso.inv_hom_id_assoc]
  have key : ∀ r : (TensorObj.tensor ue w₂).obj (𝟙 e, v) ⟶ v,
      (TensorObj.tensor ue w₂).map (Prod.mkHom (𝟙 (𝟙 e)) ψ) ≫ r = r ≫ ψ →
        (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 u) ψ) ≫
            (TensorObj.tensor ue wm).map (Prod.mkHom (λ_ u).inv (ρ_ v).inv) ≫
              (TensorObj.interchangeApp ue w₂ wm (𝟙 e) v u (𝟙 y)).inv ≫
                r ▷ (TensorObj.tensor w₂ wm).obj (u, 𝟙 y) =
          ((TensorObj.tensor ue wm).map (Prod.mkHom (λ_ u).inv (ρ_ v).inv) ≫
              (TensorObj.interchangeApp ue w₂ wm (𝟙 e) v u (𝟙 y)).inv ≫
                r ▷ (TensorObj.tensor w₂ wm).obj (u, 𝟙 y)) ≫
            ψ ▷ (TensorObj.tensor w₂ wm).obj (u, 𝟙 y) := fun r h₃ => by
    rw [reassoc_of% h₁, reassoc_of% h₂, ← Bicategory.comp_whiskerRight, h₃,
      Bicategory.comp_whiskerRight]
    simp only [Category.assoc]
  exact key (hl.hom.app v) (hl.hom.naturality ψ)

end Split

variable {k : Type w} [Field k] (R : Dualizable.TCReading k (LabelBicat hT oneLabel))
  {C D E : FinTensorCat.{w, w, w + 1} k} (P : FinTensorCat.Product C D E)
  {ue : TensorObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k))}
  {wm : TensorObj hT (R.pt C) (R.pt D) (R.pt E)}
  {u : R.pt (vect k) ⟶ R.pt C} {v : R.pt (vect k) ⟶ R.pt D}
  (iu : u ≅ R.one (vectRegular C)) (iv : v ≅ R.one (vectRegular D))

include iv in
/-- **Translations of the first factor.** If the identity beside the regular boundary of `D` is
labelled by their external product, the pair is the regular boundary of `C ⊠ D`, a translation of
the first factor by `a` being that by `a ⊠ 1`. -/
theorem exists_tensor_translations_fst
    {w₁ : TensorObj hT (R.pt C) (R.pt (vect k)) (R.pt C)}
    (hr : TensorObj.tensorAt ue w₁ (𝟭 (R.pt (vect k) ⟶ R.pt C))
      ((Functor.const _).obj (𝟙 _)) ≅ 𝟭 _)
    {U : FinTensorCat.Product C (vect k) C}
    (hU : ∀ a : C.carrier, Nonempty (U.functor.obj (a, MonoidalCategoryStruct.tensorUnit _) ≅ a))
    {K : FinBimodCat k C E} (X : ExternalProduct (regular C) (vectRegular D) U P K)
    (jK : (TensorObj.tensor w₁ wm).obj (R.one (regular C), R.one (vectRegular D)) ≅ R.one K) :
    ∃ j : (TensorObj.tensor ue wm).obj (u, v) ≅ R.one (vectRegular E),
      ∀ (f : vectRegular C ⟶ vectRegular C) (a : C.carrier),
        Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit C.carrier) ≅ a) →
          ∃ h : vectRegular E ⟶ vectRegular E,
            (TensorObj.tensor ue wm).map (Prod.mkHom (iu.hom ≫ R.two f ≫ iu.inv) (𝟙 v)) ≫ j.hom =
                j.hom ≫ R.two h ∧
              Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
                P.functor.obj (a, MonoidalCategoryStruct.tensorUnit D.carrier)) := by
  obtain ⟨n, hn, hτ⟩ := exists_generator_fst P hU X
  obtain ⟨j₀, hj₀⟩ := exists_translationIso R K n _ hτ
  let jK' : (TensorObj.tensor w₁ wm).obj (𝟙 (R.pt C), v) ≅ R.one K :=
    (TensorObj.tensor w₁ wm).mapIso (Iso.prod (R.unit C).symm iv) ≪≫ jK
  refine ⟨tensorSplitFst hr u v ≪≫ Bicategory.whiskerRightIso iu _ ≪≫
    Bicategory.whiskerLeftIso _ jK' ≪≫ j₀, fun f a ha => ?_⟩
  obtain ⟨h, hh, hh'⟩ := hj₀ f a ha
  refine ⟨h, ?_, hh'⟩
  simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Category.assoc]
  rw [reassoc_of% (tensorSplitFst_naturality (wm := wm) hr (iu.hom ≫ R.two f ≫ iu.inv) v), ← hh]
  simp only [Bicategory.comp_whiskerRight, Category.assoc, Bicategory.inv_hom_whiskerRight_assoc]
  rw [Bicategory.whisker_exchange_assoc]

include iu in
/-- **Translations of the second factor.** If the regular boundary of `C` beside the identity is
labelled by their external product, the pair is the regular boundary of `C ⊠ D`, a translation of
the second factor by `b` being that by `1 ⊠ b`. -/
theorem exists_tensor_translations_snd
    {w₂ : TensorObj hT (R.pt (vect k)) (R.pt D) (R.pt D)}
    (hl : TensorObj.tensorAt ue w₂ ((Functor.const (R.pt (vect k) ⟶ R.pt D)).obj (𝟙 _))
      (𝟭 _) ≅ 𝟭 _)
    {U : FinTensorCat.Product (vect k) D D}
    (hU : ∀ b : D.carrier, Nonempty (U.functor.obj (MonoidalCategoryStruct.tensorUnit _, b) ≅ b))
    {K : FinBimodCat k D E} (X : ExternalProduct (vectRegular C) (regular D) U P K)
    (jK : (TensorObj.tensor w₂ wm).obj (R.one (vectRegular C), R.one (regular D)) ≅ R.one K) :
    ∃ j : (TensorObj.tensor ue wm).obj (u, v) ≅ R.one (vectRegular E),
      ∀ (f : vectRegular D ⟶ vectRegular D) (b : D.carrier),
        Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit D.carrier) ≅ b) →
          ∃ h : vectRegular E ⟶ vectRegular E,
            (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 u) (iv.hom ≫ R.two f ≫ iv.inv)) ≫ j.hom =
                j.hom ≫ R.two h ∧
              Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
                P.functor.obj (MonoidalCategoryStruct.tensorUnit C.carrier, b)) := by
  obtain ⟨n, hn, hτ⟩ := exists_generator_snd P hU X
  obtain ⟨j₀, hj₀⟩ := exists_translationIso R K n _ hτ
  let jK' : (TensorObj.tensor w₂ wm).obj (u, 𝟙 (R.pt D)) ≅ R.one K :=
    (TensorObj.tensor w₂ wm).mapIso (Iso.prod iu (R.unit D).symm) ≪≫ jK
  refine ⟨tensorSplitSnd hl u v ≪≫ Bicategory.whiskerRightIso iv _ ≪≫
    Bicategory.whiskerLeftIso _ jK' ≪≫ j₀, fun f b hb => ?_⟩
  obtain ⟨h, hh, hh'⟩ := hj₀ f b hb
  refine ⟨h, ?_, hh'⟩
  simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Category.assoc]
  rw [reassoc_of% (tensorSplitSnd_naturality (wm := wm) hl u (iv.hom ≫ R.two f ≫ iv.inv)), ← hh]
  simp only [Bicategory.comp_whiskerRight, Category.assoc, Bicategory.inv_hom_whiskerRight_assoc]
  rw [Bicategory.whisker_exchange_assoc]

end FusionFieldTheory.Boundary
