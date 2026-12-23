/-
The twist of a joining curve in the category of a modular object, on the summands of a coproduct.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularTwists
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Squares
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Blocks.Handle

/-!
# The twist II on the summands of a coproduct

In the data of a modular object made of cells of a braided category the left Frobeniusator sends
the summand `(y ⊗ p) ⊠ pᘁ` of `Δ y`, multiplied by `x`, to the summand of `p` of `Δ (x ⊗ y)`.
The twist II, which acts on the middle circle between the two Frobeniusators, therefore acts on
this summand by `θ` on `y ⊗ p`.

## Main results

* `SignatureTheory.comulIn_eq_mate`: the summands through the mate of the left square.
* `SignatureTheory.comulIn_middle`: a middle circle between the Frobeniusators, on a summand.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.SignatureTheory

open FinSemisimpleLinCat DeligneSymMonBicat ModularObjectOfCategory TensorCat LinearTrace

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k}

/-- The product of two loops, as a cell on the product of the categories. -/
abbrev pairCell (V : DeligneSymMonBicat.{w, v, u} k) {B C : FinSemisimpleLinCat.{w, v, u} k}
    (a : 𝟙 B ⟶ 𝟙 B) (b : 𝟙 C ⟶ 𝟙 C) :
    𝟙 (V.monoidal.tensorObj B C) ⟶ 𝟙 (V.monoidal.tensorObj B C) :=
  Bicategory.ModularObjectData.factorLoop (N := V.toSymMonBicat) a b

/-- The component of a product of two loops at a pure tensor. -/
theorem app_pairCell_pure {B C : FinSemisimpleLinCat.{w, v, u} k} (a : 𝟙 B ⟶ 𝟙 B)
    (b : 𝟙 C ⟶ 𝟙 C) (x : B) (y : C) :
    NatTrans.app (pairCell V a b) (V.box.pure x y) =
      V.box.pureHom (NatTrans.app a x) (NatTrans.app b y) := by
  change NatTrans.app (V.monoidal.tensorIdIso B C).inv (V.box.pure x y) ≫
    NatTrans.app (V.monoidal.tensor.map₂ (a ×ₘ b)) (V.box.pure x y) ≫
      NatTrans.app (V.monoidal.tensorIdIso B C).hom (V.box.pure x y) = _
  rw [app_tensorIdIso_inv_pure, app_tensorIdIso_pure, app_map₂_pure]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The loop acting by `a` on the middle factor of `(A ⊠ A) ⊠ A`. -/
abbrev middleLoop (V : DeligneSymMonBicat.{w, v, u} k) (a : 𝟙 A ⟶ 𝟙 A) :
    𝟙 (V.monoidal.tensorObj (V.monoidal.tensorObj A A) A) ⟶
      𝟙 (V.monoidal.tensorObj (V.monoidal.tensorObj A A) A) :=
  pairCell V (pairCell V (𝟙 (𝟙 A)) a) (𝟙 (𝟙 A))

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier] (K : V.BraidedCells A)

/-- The inverse of `leftActPure`, as a map into the product by `x`. -/
abbrev leftActIn (x u v : A.carrier) :
    V.box.pure (x ⊗ u) v ⟶ (leftAct K x).obj (V.box.pure u v) :=
  (leftActPure K x u v).inv

/-- A loop on the middle factor, read on the product by `x`. -/
abbrev midAct (a : 𝟙 A ⟶ 𝟙 A) (x : A.carrier) (Z : (V.monoidal.tensorObj A A).carrier) :
    (leftAct K x).obj Z ⟶ (leftAct K x).obj Z :=
  (V.monoidal.tensorHom K.m (𝟙 A)).functor.map (NatTrans.app (middleLoop V a)
    ((V.monoidal.assocInvApp A A A).functor.obj (V.box.pure x Z)))

/-- A middle loop on the product by `x` is natural. -/
theorem midAct_natural (a : 𝟙 A ⟶ 𝟙 A) (x : A.carrier)
    {Z Z' : (V.monoidal.tensorObj A A).carrier} (f : Z ⟶ Z') :
    (leftAct K x).map f ≫ midAct K a x Z' = midAct K a x Z ≫ (leftAct K x).map f := by
  have h := congrArg (V.monoidal.tensorHom K.m (𝟙 A)).functor.map (NatTrans.naturality
    (middleLoop V a) ((V.monoidal.assocInvApp A A A).functor.map (V.box.pureHom (𝟙 x) f)))
  simp only [Functor.map_comp] at h
  exact h

/-- A middle loop at multiplication by `x` of a pure tensor acts on its first factor. -/
theorem leftActPure_middle (a : 𝟙 A ⟶ 𝟙 A) (x u v : A.carrier) :
    leftActIn K x u v ≫ midAct K a x (V.box.pure u v) =
      V.box.pureHom (x ◁ (show u ⟶ u from NatTrans.app a u)) (𝟙 v) ≫ leftActIn K x u v := by
  set θu : u ⟶ u := NatTrans.app a u
  set i := V.box.assocInvPure (V.assocPure x u v)
  have h1 : i.inv ≫ NatTrans.app (middleLoop V a)
        ((V.monoidal.assocInvApp A A A).functor.obj (V.box.pure x (V.box.pure u v))) =
      V.box.pureHom (V.box.pureHom (𝟙 x) θu) (𝟙 v) ≫ i.inv := by
    refine (NatTrans.naturality (middleLoop V a) i.inv).trans (congrArg (· ≫ i.inv) ?_)
    refine (app_pairCell_pure _ _ (V.box.pure x u) v).trans ?_
    exact congrArg₂ V.box.pureHom (app_pairCell_pure _ _ x u) rfl
  have h2 := V.mapPure_natural K.m (𝟙 A) (V.box.pureHom (𝟙 x) θu) (𝟙 v)
  have h3 : V.box.pureHom (x ◁ θu) (𝟙 v) ≫ V.box.pureHom (K.μ x u).hom (𝟙 v) =
      V.box.pureHom (K.μ x u).hom (𝟙 v) ≫
        V.box.pureHom (K.m.functor.map (V.box.pureHom (𝟙 x) θu)) (𝟙 v) := by
    rw [← DeligneBox.pureHom_comp, ← DeligneBox.pureHom_comp, ← id_tensorHom, K.μ_natural]
  have h4 : (V.box.mapPure K.m (𝟙 A) (V.box.pure x u) v).inv ≫
        (V.monoidal.tensorHom K.m (𝟙 A)).functor.map
          (V.box.pureHom (V.box.pureHom (𝟙 x) θu) (𝟙 v)) =
      V.box.pureHom (K.m.functor.map (V.box.pureHom (𝟙 x) θu)) (𝟙 v) ≫
        (V.box.mapPure K.m (𝟙 A) (V.box.pure x u) v).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h2
  have h5 := congrArg (V.monoidal.tensorHom K.m (𝟙 A)).functor.map h1
  simp only [Functor.map_comp] at h5
  simp only [leftActIn, midAct, leftActPure, Iso.trans_inv, pureIso, Iso.symm_inv, Iso.refl_inv,
    Functor.mapIso_inv, Category.assoc]
  have key : ∀ {E : Type u} [Category.{v} E] {P P' Q R : E} {a : P ⟶ P'} {a₀ : P ⟶ P}
      {a₁ : P' ⟶ P'} {b : P' ⟶ Q} {b₁ : Q ⟶ Q} {c : Q ⟶ R} {m : R ⟶ R},
      c ≫ m = b₁ ≫ c → b ≫ b₁ = a₁ ≫ b → a₀ ≫ a = a ≫ a₁ →
        (a ≫ b ≫ c) ≫ m = a₀ ≫ a ≫ b ≫ c := by
    intro E _ P P' Q R a a₀ a₁ b b₁ c m e₁ e₂ e₃
    rw [Category.assoc, Category.assoc, e₁, reassoc_of% e₂, reassoc_of% e₃]
  exact key h5 h4 h3

variable [RightRigidCategory A.carrier] (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  {Δ : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
  (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)

/-- The summand of `p` of the coproduct of a product is the mate of the left square on the summand
of the second factor. -/
theorem comulIn_eq_mate (x y p : A.carrier) :
    V.box.pureHom ((α_ x y p).inv ≫ (K.μ x y).hom ▷ p) (𝟙 (pᘁ : A.carrier)) ≫
        comulIn K θ adjm (K.m.functor.obj (V.box.pure x y)) p =
      leftActIn K x (y ⊗ p) pᘁ ≫ (leftAct K x).map (comulIn K θ adjm y p) ≫
        mateApp adjm (leftSquare K x) y := by
  set σ := leftSquare K x
  have hm : mateApp adjm σ y =
      adjm.homEquiv _ _ (σ.hom.app (Δ.functor.obj y) ≫ (fixLeft K.m x).map (adjm.counit.app y)) :=
    (adjm.homEquiv_unit _ _ _).symm
  have key : K.m.functor.map
        (V.box.pureHom ((α_ x y p).inv ≫ (K.μ x y).hom ▷ p) (𝟙 (pᘁ : A.carrier))) ≫
        (K.μ (K.m.functor.obj (V.box.pure x y) ⊗ p) pᘁ).inv ≫
          (α_ (K.m.functor.obj (V.box.pure x y)) p pᘁ).hom ≫
            K.m.functor.obj (V.box.pure x y) ◁ rightEval θ p ≫ (ρ_ _).hom =
      K.m.functor.map (leftActIn K x (y ⊗ p) pᘁ) ≫
        K.m.functor.map ((leftAct K x).map (comulIn K θ adjm y p)) ≫
          σ.hom.app (Δ.functor.obj y) ≫ (fixLeft K.m x).map (adjm.counit.app y) := by
    have hσ := σ.hom.naturality (comulIn K θ adjm y p)
    simp only [Functor.comp_map] at hσ
    rw [reassoc_of% hσ, ← Functor.map_comp, map_comulIn_counit]
    have hσp : σ.hom.app (V.box.pure (y ⊗ p) (pᘁ : A.carrier)) =
        K.m.functor.map (leftActPure K x (y ⊗ p) pᘁ).hom ≫ (K.μ (x ⊗ (y ⊗ p)) pᘁ).inv ≫
          (α_ x (y ⊗ p) pᘁ).hom ≫ (K.μ x ((y ⊗ p) ⊗ pᘁ)).hom ≫
            K.mulMap (𝟙 x) (K.μ (y ⊗ p) pᘁ).hom :=
      congrArg Iso.hom (leftSquare_app K x (y ⊗ p) pᘁ)
    have hL : ∀ {z z' : A.carrier} (f : z ⟶ z'), (fixLeft K.m x).map f = K.mulMap (𝟙 x) f :=
      fun _ => rfl
    have hj : K.m.functor.map (leftActIn K x (y ⊗ p) pᘁ) ≫
        K.m.functor.map (leftActPure K x (y ⊗ p) pᘁ).hom = 𝟙 _ :=
      (K.m.functor.map_comp _ _).symm.trans ((congrArg K.m.functor.map
        (leftActPure K x (y ⊗ p) pᘁ).inv_hom_id).trans (K.m.functor.map_id _))
    have hin : K.m.functor.map (leftActIn K x (y ⊗ p) pᘁ) ≫
        σ.hom.app (V.box.pure (y ⊗ p) (pᘁ : A.carrier)) =
        (K.μ (x ⊗ (y ⊗ p)) pᘁ).inv ≫ (α_ x (y ⊗ p) pᘁ).hom ≫
          (K.μ x ((y ⊗ p) ⊗ pᘁ)).hom ≫ K.mulMap (𝟙 x) (K.μ (y ⊗ p) pᘁ).hom :=
      (congrArg (_ ≫ ·) hσp).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hj).trans (Category.id_comp _)))
    rw [reassoc_of% hin, hL]
    let r : K.m.functor.obj (V.box.pure (y ⊗ p) (pᘁ : A.carrier)) ⟶ y :=
      (K.μ (y ⊗ p) pᘁ).inv ≫ (α_ y p pᘁ).hom ≫ y ◁ rightEval θ p ≫ (ρ_ y).hom
    have hassoc : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ : A.carrier} (f₁ : X₀ ⟶ X₁) (f₂ : X₁ ⟶ X₂)
        (f₃ : X₂ ⟶ X₃) (f₄ : X₃ ⟶ X₄) (f₅ : X₄ ⟶ X₅),
        f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ = (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ≫ f₅ := fun _ _ _ _ _ => by simp
    refine Eq.trans ?_ (hassoc _ _ _ _ _)
    show (_ : _ ⟶ K.m.functor.obj (V.box.pure x y)) =
      (K.μ (x ⊗ (y ⊗ p)) pᘁ).inv ≫ (α_ x (y ⊗ p) pᘁ).hom ≫ (K.μ x ((y ⊗ p) ⊗ pᘁ)).hom ≫
        (K.mulMap (𝟙 x) (K.μ (y ⊗ p) pᘁ).hom ≫ K.mulMap (𝟙 x) r)
    change K.mulMap ((α_ x y p).inv ≫ (K.μ x y).hom ▷ p) (𝟙 (pᘁ : A.carrier)) ≫ _ = _
    simp only [r, K.mulMap_eq, id_tensorHom, tensorHom_id, Category.assoc, Iso.hom_inv_id_assoc,
      comp_whiskerRight, whiskerLeft_comp,
      whiskerLeft_hom_inv_assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
    monoidal
  rw [hm, comulIn]
  exact (adjm.homEquiv_naturality_left _ _).symm.trans ((congrArg (adjm.homEquiv _ _) key).trans
    ((adjm.homEquiv_naturality_left _ _).trans (congrArg (_ ≫ ·)
      (adjm.homEquiv_naturality_left _ _))))

/-- The component of a cell on the composite of the two Frobeniusators. -/
abbrev middleApp (η : (data K θ adjm adje tA t₂ t₁).mul ≫ (data K θ adjm adje tA t₂ t₁).comul ⟶
      (data K θ adjm adje tA t₂ t₁).mul ≫ (data K θ adjm adje tA t₂ t₁).comul)
    (P : (V.monoidal.tensorObj A A).carrier) :
    Δ.functor.obj (K.m.functor.obj P) ⟶ Δ.functor.obj (K.m.functor.obj P) :=
  NatTrans.app (show (K.m ≫ Δ : V.monoidal.tensorObj A A ⟶ V.monoidal.tensorObj A A) ⟶
    K.m ≫ Δ from η) P

/-- A middle circle between the Frobeniusators, on a summand of the coproduct of a product. -/
theorem comulIn_middle (hR : (data K θ adjm adje tA t₂ t₁).IsRibbon) (a : 𝟙 A ⟶ 𝟙 A)
    (x y p : A.carrier) :
    comulIn K θ adjm (K.m.functor.obj (V.box.pure x y)) p ≫
        middleApp K θ adjm adje tA t₂ t₁ ((data K θ adjm adje tA t₂ t₁).frobeniusatorLeftInv ≫
          (data K θ adjm adje tA t₂ t₁).middleCircle a ≫
            (data K θ adjm adje tA t₂ t₁).frobeniusatorLeft) (V.box.pure x y) =
      V.box.pureHom ((K.μ x y).inv ▷ p ≫ (α_ x y p).hom ≫
          x ◁ (show y ⊗ p ⟶ y ⊗ p from NatTrans.app a (y ⊗ p)) ≫ (α_ x y p).inv ≫
            (K.μ x y).hom ▷ p) (𝟙 (pᘁ : A.carrier)) ≫
        comulIn K θ adjm (K.m.functor.obj (V.box.pure x y)) p := by
  set D := data K θ adjm adje tA t₂ t₁
  set c := comulIn K θ adjm (K.m.functor.obj (V.box.pure x y)) p
  let H := V.monoidal.tensorHom (𝟙 A) Δ ≫ V.monoidal.assocInvApp A A A ≫
    V.monoidal.tensorHom K.m (𝟙 A)
  let L : H ⟶ K.m ≫ Δ := D.frobeniusatorLeft
  let L' : K.m ≫ Δ ⟶ H := D.frobeniusatorLeftInv
  let Mc : H ⟶ H := D.middleCircle a
  let P := V.box.pure x y
  set i := V.box.mapPure (𝟙 A) Δ x y
  let e : H.functor.obj P ≅ (leftAct K x).obj (Δ.functor.obj y) :=
    (V.monoidal.tensorHom K.m (𝟙 A)).functor.mapIso
      ((V.monoidal.assocInvApp A A A).functor.mapIso i)
  have hL : NatTrans.app L P = e.hom ≫ mateApp adjm (leftSquare K x) y :=
    app_frobeniusatorLeft K adjm x y
  have hcancel : NatTrans.app L P ≫ NatTrans.app L' P = 𝟙 _ := by
    have h : L ≫ L' = 𝟙 H := (rigidityLaw_of_isRibbon hR).1.1
    exact congrArg (fun t => NatTrans.app t P) h
  have hMc : NatTrans.app Mc P = e.hom ≫ midAct K a x (Δ.functor.obj y) ≫ e.inv := by
    have h0 : NatTrans.app Mc P = (V.monoidal.tensorHom K.m (𝟙 A)).functor.map
        (NatTrans.app (middleLoop V a) ((V.monoidal.assocInvApp A A A).functor.obj
          ((V.monoidal.tensorHom (𝟙 A) Δ).functor.obj P))) := by
      let F : V.monoidal.tensorObj A A ⟶ V.monoidal.tensorObj A (V.monoidal.tensorObj A A) :=
        V.monoidal.tensorHom (𝟙 A) Δ
      let G := V.monoidal.assocInvApp A A A
      let S := V.monoidal.tensorHom K.m (𝟙 A)
      have h : Mc = Bicategory.whiskerLeft F (Bicategory.whiskerLeft G
          ((Bicategory.leftUnitor S).inv ≫ Bicategory.whiskerRight (middleLoop V a) S ≫
            (Bicategory.leftUnitor S).hom)) := by
        show (data K θ adjm adje tA t₂ t₁).middleCircle a = _
        dsimp only [Bicategory.ModularObjectData.middleCircle, bicategoricalComp]
        bicategory
      rw [h, app_whiskerLeft, app_whiskerLeft, app_comp, app_comp, app_whiskerRight]
      exact (congrArg₂ (· ≫ ·) (app_leftUnitor_inv _ _) (congrArg (_ ≫ ·)
        (app_leftUnitor_hom _ _))).trans ((Category.id_comp _).trans (Category.comp_id _))
    have h1 := congrArg (V.monoidal.tensorHom K.m (𝟙 A)).functor.map (NatTrans.naturality
      (middleLoop V a) ((V.monoidal.assocInvApp A A A).functor.map i.hom))
    simp only [Functor.map_comp] at h1
    rw [h0, ← Category.assoc, Iso.eq_comp_inv]
    exact h1.symm
  set c₀ := leftActIn K x (y ⊗ p) pᘁ ≫ (leftAct K x).map (comulIn K θ adjm y p) ≫ e.inv
  set q := V.box.pureHom ((K.μ x y).inv ▷ p ≫ (α_ x y p).hom) (𝟙 (pᘁ : A.carrier))
  set q' := V.box.pureHom ((α_ x y p).inv ≫ (K.μ x y).hom ▷ p) (𝟙 (pᘁ : A.carrier))
  set θu : y ⊗ p ⟶ y ⊗ p := NatTrans.app a (y ⊗ p)
  have hcancel₂ : ∀ {W₀ W₁ W₂ W₃ W₄ : (V.monoidal.tensorObj A A).carrier} (f₁ : W₀ ⟶ W₁)
      (f₂ : W₁ ⟶ W₂) (j : W₃ ≅ W₂) (f₃ : W₂ ⟶ W₄),
      f₁ ≫ f₂ ≫ f₃ = (f₁ ≫ f₂ ≫ j.inv) ≫ j.hom ≫ f₃ := fun _ _ j _ => by simp
  have hc : q' ≫ c = c₀ ≫ NatTrans.app L P :=
    (comulIn_eq_mate K θ adjm x y p).trans
      ((hcancel₂ _ _ e _).trans (congrArg (c₀ ≫ ·) hL.symm))
  have hq : q ≫ q' = 𝟙 _ := by
    have h : ((K.μ x y).inv ▷ p ≫ (α_ x y p).hom) ≫ (α_ x y p).inv ≫ (K.μ x y).hom ▷ p = 𝟙 _ := by
      simp
    simp only [q, q']
    rw [← DeligneBox.pureHom_comp, h, Category.comp_id, DeligneBox.pureHom_id]
  have hw : c₀ ≫ NatTrans.app Mc P = V.box.pureHom (x ◁ θu) (𝟙 (pᘁ : A.carrier)) ≫ c₀ := by
    have hgen : ∀ {W₀ W₁ W₂ W₃ : (V.monoidal.tensorObj A A).carrier} {f₁ : W₀ ⟶ W₁} {f₂ : W₁ ⟶ W₂}
        {j : W₃ ≅ W₂} {m₂ : W₂ ⟶ W₂} {m₁ : W₁ ⟶ W₁} {z : W₀ ⟶ W₀} {m : W₃ ⟶ W₃},
        m = j.hom ≫ m₂ ≫ j.inv → f₂ ≫ m₂ = m₁ ≫ f₂ → f₁ ≫ m₁ = z ≫ f₁ →
          (f₁ ≫ f₂ ≫ j.inv) ≫ m = z ≫ f₁ ≫ f₂ ≫ j.inv := by
      intro W₀ W₁ W₂ W₃ f₁ f₂ j m₂ m₁ z m h₁ h₂ h₃
      rw [h₁]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% h₂, reassoc_of% h₃]
    exact hgen hMc (midAct_natural K a x (comulIn K θ adjm y p))
      (leftActPure_middle K a x (y ⊗ p) pᘁ)
  have key : c ≫ NatTrans.app L' P ≫ NatTrans.app Mc P ≫ NatTrans.app L P =
      q ≫ V.box.pureHom (x ◁ θu) (𝟙 (pᘁ : A.carrier)) ≫ q' ≫ c := by
    have hgen : ∀ {W₀ W₁ W₂ W₃ : (V.monoidal.tensorObj A A).carrier} {r : W₀ ⟶ W₁} {r' : W₁ ⟶ W₀}
        {f : W₀ ⟶ W₂} {f₀ : W₁ ⟶ W₃} {l : W₃ ⟶ W₂} {l' : W₂ ⟶ W₃} {m : W₃ ⟶ W₃} {z : W₁ ⟶ W₁},
        r ≫ r' = 𝟙 _ → r' ≫ f = f₀ ≫ l → l ≫ l' = 𝟙 _ → f₀ ≫ m = z ≫ f₀ →
          f ≫ l' ≫ m ≫ l = r ≫ z ≫ r' ≫ f := by
      intro W₀ W₁ W₂ W₃ r r' f f₀ l l' m z h₁ h₂ h₃ h₄
      conv_lhs => rw [← Category.id_comp f, ← h₁]
      simp only [Category.assoc]
      rw [reassoc_of% h₂, h₂, reassoc_of% h₃, reassoc_of% h₄]
    exact hgen hq hc hcancel hw
  refine Eq.trans key ?_
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ c) ?_
  simp only [q, q', ← DeligneBox.pureHom_comp, Category.assoc, Category.comp_id]

end BordismPresentation.SignatureTheory
