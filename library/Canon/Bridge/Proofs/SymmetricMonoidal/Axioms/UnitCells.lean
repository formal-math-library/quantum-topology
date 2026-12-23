/-
Cancellations in the cells of a bundled symmetric monoidal bicategory.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.Cancellation
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square

/-!
# Cells that cancel in (SM2)

The associator squares, the tensor and the right 2-unitor of a bundle respect the cancellation of
an inverse right unitor against the right unitor.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable (M : SymMonBicat.{w, v, u})

/-- The associator square in the first variable respects a cancellation. -/
theorem assocNatFirst_cancel {x y : M.carrier} {f : x ⟶ y} {g : y ⟶ x} (θ : f ≫ g ≅ 𝟙 x)
    (c d : M.carrier) :
    𝟙 (M.monoidal.tensorHom (M.monoidal.tensorHom f (𝟙 c)) (𝟙 d) ≫
          M.monoidal.tensorHom (M.monoidal.tensorHom g (𝟙 c)) (𝟙 d) ≫
          M.monoidal.assocApp x c d) ⊗≫ M.monoidal.tensorHom (M.monoidal.tensorHom f (𝟙 c)) (𝟙 d) ◁
          (M.monoidal.assocNat g (𝟙 c) (𝟙 d) ≪≫ whiskerLeftIso _
            (M.monoidal.tensorHomIso (Iso.refl g) (M.monoidal.tensorIdIso c d))).hom ⊗≫
        (M.monoidal.assocNat f (𝟙 c) (𝟙 d) ≪≫ whiskerLeftIso _
            (M.monoidal.tensorHomIso (Iso.refl f) (M.monoidal.tensorIdIso c d))).hom ▷
          M.monoidal.tensorHom g (𝟙 (M.monoidal.tensorObj c d)) ⊗≫
        M.monoidal.assocApp x c d ◁
          (show M.monoidal.tensorHom f (𝟙 (M.monoidal.tensorObj c d)) ≫
              M.monoidal.tensorHom g (𝟙 (M.monoidal.tensorObj c d)) ≅ 𝟙 _ from
            tensorator M.monoidal.tensor f g (𝟙 (M.monoidal.tensorObj c d)) (𝟙 _) ≪≫
              M.monoidal.tensorHomIso θ (λ_ _) ≪≫ M.monoidal.tensorIdIso x _).hom ⊗≫
        𝟙 (M.monoidal.assocApp x c d) =
      𝟙 _ ⊗≫ (show M.monoidal.tensorHom (M.monoidal.tensorHom f (𝟙 c)) (𝟙 d) ≫
            M.monoidal.tensorHom (M.monoidal.tensorHom g (𝟙 c)) (𝟙 d) ≅ 𝟙 _ from
          tensorator M.monoidal.tensor (M.monoidal.tensorHom f (𝟙 c))
            (M.monoidal.tensorHom g (𝟙 c)) (𝟙 d) (𝟙 d) ≪≫
          M.monoidal.tensorHomIso (tensorator M.monoidal.tensor f g (𝟙 c) (𝟙 c) ≪≫
              M.monoidal.tensorHomIso θ (λ_ _) ≪≫ M.monoidal.tensorIdIso x c) (λ_ _) ≪≫
          M.monoidal.tensorIdIso (M.monoidal.tensorObj x c) d).hom ▷ M.monoidal.assocApp x c d ⊗≫
        𝟙 (M.monoidal.assocApp x c d) := by
  let T := M.monoidal.tensor
  have key := strongTrans_cancel M.monoidal.associator.hom
    (((θ.hom ×ₘ (λ_ (𝟙 c)).hom) ×ₘ (λ_ (𝟙 d)).hom) :
      ((f ×ₘ 𝟙 c) ×ₘ 𝟙 d) ≫ ((g ×ₘ 𝟙 c) ×ₘ 𝟙 d) ⟶ 𝟙 ((x, c), d))
  let e₀ := (M.monoidal.tensorHomIso (Iso.refl f) (M.monoidal.tensorIdIso c d))
  let e₁ := (M.monoidal.tensorHomIso (Iso.refl g) (M.monoidal.tensorIdIso c d))
  let cG := (show M.monoidal.tensorHom f (𝟙 (M.monoidal.tensorObj c d)) ≫
              M.monoidal.tensorHom g (𝟙 (M.monoidal.tensorObj c d)) ≅ 𝟙 _ from
            tensorator M.monoidal.tensor f g (𝟙 (M.monoidal.tensorObj c d)) (𝟙 _) ≪≫
              M.monoidal.tensorHomIso θ (λ_ _) ≪≫ M.monoidal.tensorIdIso x _)
  let cF := (show M.monoidal.tensorHom (M.monoidal.tensorHom f (𝟙 c)) (𝟙 d) ≫
            M.monoidal.tensorHom (M.monoidal.tensorHom g (𝟙 c)) (𝟙 d) ≅ 𝟙 _ from
          tensorator M.monoidal.tensor (M.monoidal.tensorHom f (𝟙 c))
            (M.monoidal.tensorHom g (𝟙 c)) (𝟙 d) (𝟙 d) ≪≫
          M.monoidal.tensorHomIso (tensorator M.monoidal.tensor f g (𝟙 c) (𝟙 c) ≪≫
              M.monoidal.tensorHomIso θ (λ_ _) ≪≫ M.monoidal.tensorIdIso x c) (λ_ _) ≪≫
          M.monoidal.tensorIdIso (M.monoidal.tensorObj x c) d)
  let F := tensorLeftAssoc M.monoidal.tensor
  let G := tensorRightAssoc M.monoidal.tensor
  let θ' : ((f ×ₘ 𝟙 c) ×ₘ 𝟙 d) ≫ ((g ×ₘ 𝟙 c) ×ₘ 𝟙 d) ⟶ 𝟙 ((x, c), d) :=
    (θ.hom ×ₘ (λ_ (𝟙 c)).hom) ×ₘ (λ_ (𝟙 d)).hom
  have hF : (F.mapComp ((f ×ₘ 𝟙 c) ×ₘ 𝟙 d) ((g ×ₘ 𝟙 c) ×ₘ 𝟙 d)).inv ≫ F.map₂ θ' ≫
      (F.mapId ((x, c), d)).hom = cF.hom := by
    show ((T.mapComp (T.map (f ×ₘ 𝟙 c) ×ₘ 𝟙 d) (T.map (g ×ₘ 𝟙 c) ×ₘ 𝟙 d)).inv ≫
        T.map₂ ((T.mapComp (f ×ₘ 𝟙 c) (g ×ₘ 𝟙 c)).inv ×ₘ 𝟙 (𝟙 d ≫ 𝟙 d))) ≫
      T.map₂ (T.map₂ (θ.hom ×ₘ (λ_ (𝟙 c)).hom) ×ₘ (λ_ (𝟙 d)).hom) ≫
      (T.map₂ ((T.mapId (x, c)).hom ×ₘ 𝟙 (𝟙 d)) ≫ (T.mapId (T.obj (x, c), d)).hom) = _
    simp only [cF, tensorator, TensorAssociator.tensorHomIso, TensorAssociator.tensorIdIso,
      Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Category.assoc]
    erw [← T.map₂_comp_assoc, ← T.map₂_comp_assoc]
    congr 3
    apply Prod.ext <;> simp [T]
  have hG : (G.mapComp ((f ×ₘ 𝟙 c) ×ₘ 𝟙 d) ((g ×ₘ 𝟙 c) ×ₘ 𝟙 d)).inv ≫ G.map₂ θ' ≫
      (G.mapId ((x, c), d)).hom = e₀.hom ▷ _ ≫ _ ◁ e₁.hom ≫ cG.hom := by
    show ((((T.mapComp (f ×ₘ T.map (𝟙 c ×ₘ 𝟙 d)) (g ×ₘ T.map (𝟙 c ×ₘ 𝟙 d))).inv ≫
          T.map₂ (𝟙 (f ≫ g) ×ₘ (T.mapComp (𝟙 c ×ₘ 𝟙 d) (𝟙 c ×ₘ 𝟙 d)).inv)) ≫
          T.map₂ (𝟙 (f ≫ g) ×ₘ T.map₂ (𝟙 (𝟙 c ≫ 𝟙 c) ×ₘ 𝟙 (𝟙 d ≫ 𝟙 d)))) ≫
      T.map₂ (θ.hom ×ₘ T.map₂ ((λ_ (𝟙 c)).hom ×ₘ (λ_ (𝟙 d)).hom)) ≫
      (T.map₂ (𝟙 (𝟙 x) ×ₘ T.map₂ (𝟙 (𝟙 c) ×ₘ 𝟙 (𝟙 d))) ≫
        T.map₂ (𝟙 (𝟙 x) ×ₘ (T.mapId (c, d)).hom) ≫ (T.mapId (x, T.obj (c, d))).hom)) = _
    simp only [cG, e₀, e₁, tensorator, TensorAssociator.tensorHomIso, TensorAssociator.tensorIdIso,
      Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Category.assoc]
    have e : ∀ {a b z : M.carrier × M.carrier} {p p' : a ⟶ b} {q q' : b ⟶ z} (η : p ⟶ p')
        (η' : q ⟶ q') {W : T.obj a ⟶ T.obj z} (R : T.map (p' ≫ q') ⟶ W),
        T.map₂ η ▷ T.map q ≫ T.map p' ◁ T.map₂ η' ≫ (T.mapComp p' q').inv ≫ R =
          (T.mapComp p q).inv ≫ T.map₂ (η ▷ q ≫ p' ◁ η') ≫ R := by
      intros
      rw [PrelaxFunctor.map₂_comp, T.map₂_whisker_right, T.map₂_whisker_left]
      simp
    erw [e]
    erw [← T.map₂_comp_assoc, ← T.map₂_comp_assoc, ← T.map₂_comp_assoc, ← T.map₂_comp_assoc,
      ← T.map₂_comp_assoc]
    congr 3
    apply Prod.ext
    · simp
    · simp [T]
      erw [M.monoidal.tensor.map₂_id, M.monoidal.tensor.map₂_id]
      simp
      rw [show ((ρ_ (𝟙 c)).hom ×ₘ (ρ_ (𝟙 d)).hom) = (λ_ ((𝟙 c ×ₘ 𝟙 d) : (c, d) ⟶ (c, d))).hom
        from Prod.ext (by simp [unitors_equal]) (by simp [unitors_equal])]
      erw [M.monoidal.tensor.map₂_left_unitor]
      simp
  erw [hF, hG] at key
  have key' : 𝟙 (M.monoidal.tensorHom (M.monoidal.tensorHom f (𝟙 c)) (𝟙 d) ≫
        M.monoidal.tensorHom (M.monoidal.tensorHom g (𝟙 c)) (𝟙 d) ≫
        M.monoidal.assocApp x c d) ⊗≫
      M.monoidal.tensorHom (M.monoidal.tensorHom f (𝟙 c)) (𝟙 d) ◁
        (M.monoidal.assocNat g (𝟙 c) (𝟙 d)).hom ⊗≫
      (M.monoidal.assocNat f (𝟙 c) (𝟙 d)).hom ▷
        M.monoidal.tensorHom g (M.monoidal.tensorHom (𝟙 c) (𝟙 d)) ⊗≫
      M.monoidal.assocApp x c d ◁ (e₀.hom ▷ _ ≫ _ ◁ e₁.hom ≫ cG.hom) ⊗≫
        𝟙 (M.monoidal.assocApp x c d) =
      𝟙 _ ⊗≫ cF.hom ▷ M.monoidal.assocApp x c d ⊗≫ 𝟙 (M.monoidal.assocApp x c d) := key
  refine Eq.trans ?_ key'
  show 𝟙 _ ⊗≫ _ ◁ ((M.monoidal.assocNat g (𝟙 c) (𝟙 d)).hom ≫ _ ◁ e₁.hom) ⊗≫
    ((M.monoidal.assocNat f (𝟙 c) (𝟙 d)).hom ≫ _ ◁ e₀.hom) ▷ _ ⊗≫ _ ◁ cG.hom ⊗≫ 𝟙 _ = _
  clear_value cG e₀ e₁
  calc
    _ = 𝟙 _ ⊗≫ M.monoidal.tensorHom (M.monoidal.tensorHom f (𝟙 c)) (𝟙 d) ◁
          (M.monoidal.assocNat g (𝟙 c) (𝟙 d)).hom ⊗≫
        ((M.monoidal.tensorHom (M.monoidal.tensorHom f (𝟙 c)) (𝟙 d) ≫
            M.monoidal.assocApp y c d) ◁ e₁.hom ≫
          ((M.monoidal.assocNat f (𝟙 c) (𝟙 d)).hom ≫ M.monoidal.assocApp x c d ◁ e₀.hom) ▷
            M.monoidal.tensorHom g (𝟙 (M.monoidal.tensorObj c d))) ⊗≫
        M.monoidal.assocApp x c d ◁ cG.hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [Bicategory.whisker_exchange]
      bicategory

/-- The associator square in the second variable respects a cancellation. -/
theorem assocNatSecond_cancel (a : M.carrier) {x y : M.carrier} {f : x ⟶ y} {g : y ⟶ x}
    (θ : f ≫ g ≅ 𝟙 x) (d : M.carrier) :
    𝟙 (M.monoidal.tensorHom (M.monoidal.tensorHom (𝟙 a) f) (𝟙 d) ≫
          M.monoidal.tensorHom (M.monoidal.tensorHom (𝟙 a) g) (𝟙 d) ≫
          M.monoidal.assocApp a x d) ⊗≫
        M.monoidal.tensorHom (M.monoidal.tensorHom (𝟙 a) f) (𝟙 d) ◁
          (M.monoidal.assocNat (𝟙 a) g (𝟙 d)).hom ⊗≫
        (M.monoidal.assocNat (𝟙 a) f (𝟙 d)).hom ▷
          M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorHom g (𝟙 d)) ⊗≫
        M.monoidal.assocApp a x d ◁
          (show M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorHom f (𝟙 d)) ≫
              M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorHom g (𝟙 d)) ≅ 𝟙 _ from
            tensorator M.monoidal.tensor (𝟙 a) (𝟙 a) (M.monoidal.tensorHom f (𝟙 d))
              (M.monoidal.tensorHom g (𝟙 d)) ≪≫
              M.monoidal.tensorHomIso (λ_ _) (tensorator M.monoidal.tensor f g (𝟙 d) (𝟙 d) ≪≫
                M.monoidal.tensorHomIso θ (λ_ _) ≪≫ M.monoidal.tensorIdIso x d) ≪≫
              M.monoidal.tensorIdIso a _).hom ⊗≫
        𝟙 (M.monoidal.assocApp a x d) =
      𝟙 _ ⊗≫ (show M.monoidal.tensorHom (M.monoidal.tensorHom (𝟙 a) f) (𝟙 d) ≫
            M.monoidal.tensorHom (M.monoidal.tensorHom (𝟙 a) g) (𝟙 d) ≅ 𝟙 _ from
          tensorator M.monoidal.tensor (M.monoidal.tensorHom (𝟙 a) f)
            (M.monoidal.tensorHom (𝟙 a) g) (𝟙 d) (𝟙 d) ≪≫
          M.monoidal.tensorHomIso (tensorator M.monoidal.tensor (𝟙 a) (𝟙 a) f g ≪≫
              M.monoidal.tensorHomIso (λ_ _) θ ≪≫ M.monoidal.tensorIdIso a x) (λ_ _) ≪≫
          M.monoidal.tensorIdIso (M.monoidal.tensorObj a x) d).hom ▷ M.monoidal.assocApp a x d ⊗≫
        𝟙 (M.monoidal.assocApp a x d) := by
  let T := M.monoidal.tensor
  let θ' : ((𝟙 a ×ₘ f) ×ₘ 𝟙 d) ≫ ((𝟙 a ×ₘ g) ×ₘ 𝟙 d) ⟶ 𝟙 ((a, x), d) :=
    ((λ_ (𝟙 a)).hom ×ₘ θ.hom) ×ₘ (λ_ (𝟙 d)).hom
  have key := strongTrans_cancel M.monoidal.associator.hom θ'
  let F := tensorLeftAssoc M.monoidal.tensor
  let G := tensorRightAssoc M.monoidal.tensor
  let cG := (show M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorHom f (𝟙 d)) ≫
              M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorHom g (𝟙 d)) ≅ 𝟙 _ from
            tensorator M.monoidal.tensor (𝟙 a) (𝟙 a) (M.monoidal.tensorHom f (𝟙 d))
              (M.monoidal.tensorHom g (𝟙 d)) ≪≫
              M.monoidal.tensorHomIso (λ_ _) (tensorator M.monoidal.tensor f g (𝟙 d) (𝟙 d) ≪≫
                M.monoidal.tensorHomIso θ (λ_ _) ≪≫ M.monoidal.tensorIdIso x d) ≪≫
              M.monoidal.tensorIdIso a _)
  let cF := (show M.monoidal.tensorHom (M.monoidal.tensorHom (𝟙 a) f) (𝟙 d) ≫
            M.monoidal.tensorHom (M.monoidal.tensorHom (𝟙 a) g) (𝟙 d) ≅ 𝟙 _ from
          tensorator M.monoidal.tensor (M.monoidal.tensorHom (𝟙 a) f)
            (M.monoidal.tensorHom (𝟙 a) g) (𝟙 d) (𝟙 d) ≪≫
          M.monoidal.tensorHomIso (tensorator M.monoidal.tensor (𝟙 a) (𝟙 a) f g ≪≫
              M.monoidal.tensorHomIso (λ_ _) θ ≪≫ M.monoidal.tensorIdIso a x) (λ_ _) ≪≫
          M.monoidal.tensorIdIso (M.monoidal.tensorObj a x) d)
  have hF : (F.mapComp ((𝟙 a ×ₘ f) ×ₘ 𝟙 d) ((𝟙 a ×ₘ g) ×ₘ 𝟙 d)).inv ≫ F.map₂ θ' ≫
      (F.mapId ((a, x), d)).hom = cF.hom := by
    show ((T.mapComp (T.map (𝟙 a ×ₘ f) ×ₘ 𝟙 d) (T.map (𝟙 a ×ₘ g) ×ₘ 𝟙 d)).inv ≫
        T.map₂ ((T.mapComp (𝟙 a ×ₘ f) (𝟙 a ×ₘ g)).inv ×ₘ 𝟙 (𝟙 d ≫ 𝟙 d))) ≫
      T.map₂ (T.map₂ ((λ_ (𝟙 a)).hom ×ₘ θ.hom) ×ₘ (λ_ (𝟙 d)).hom) ≫
      (T.map₂ ((T.mapId (a, x)).hom ×ₘ 𝟙 (𝟙 d)) ≫ (T.mapId (T.obj (a, x), d)).hom) = _
    simp only [cF, tensorator, TensorAssociator.tensorHomIso, TensorAssociator.tensorIdIso,
      Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Category.assoc]
    erw [← T.map₂_comp_assoc, ← T.map₂_comp_assoc]
    congr 3
    apply Prod.ext <;> simp [T]
  have hG : (G.mapComp ((𝟙 a ×ₘ f) ×ₘ 𝟙 d) ((𝟙 a ×ₘ g) ×ₘ 𝟙 d)).inv ≫ G.map₂ θ' ≫
      (G.mapId ((a, x), d)).hom = cG.hom := by
    show ((((T.mapComp (𝟙 a ×ₘ T.map (f ×ₘ 𝟙 d)) (𝟙 a ×ₘ T.map (g ×ₘ 𝟙 d))).inv ≫
          T.map₂ (𝟙 (𝟙 a ≫ 𝟙 a) ×ₘ (T.mapComp (f ×ₘ 𝟙 d) (g ×ₘ 𝟙 d)).inv)) ≫
          T.map₂ (𝟙 (𝟙 a ≫ 𝟙 a) ×ₘ T.map₂ (𝟙 (f ≫ g) ×ₘ 𝟙 (𝟙 d ≫ 𝟙 d)))) ≫
      T.map₂ ((λ_ (𝟙 a)).hom ×ₘ T.map₂ (θ.hom ×ₘ (λ_ (𝟙 d)).hom)) ≫
      (T.map₂ (𝟙 (𝟙 a) ×ₘ T.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 d))) ≫
        T.map₂ (𝟙 (𝟙 a) ×ₘ (T.mapId (x, d)).hom) ≫ (T.mapId (a, T.obj (x, d))).hom)) = _
    simp only [cG, tensorator, TensorAssociator.tensorHomIso, TensorAssociator.tensorIdIso,
      Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Category.assoc]
    erw [← T.map₂_comp_assoc, ← T.map₂_comp_assoc, ← T.map₂_comp_assoc, ← T.map₂_comp_assoc]
    congr 3
    apply Prod.ext
    · simp
    · simp [T]
      erw [M.monoidal.tensor.map₂_id, M.monoidal.tensor.map₂_id]
      simp
  erw [hF, hG] at key
  exact key

/-- A cancellation after a whiskered cell, tensored with an object on the right. -/
theorem comp₃TensorRight_cancel {x y y' : M.carrier} {x₁ : x ⟶ y} {x₂ : y ⟶ y'} {x₃ : y' ⟶ x}
    {m : y ⟶ x} (μ : x₂ ≫ x₃ ⟶ m) (θ : x₁ ≫ m ⟶ 𝟙 x) (d : M.carrier) :
    @Eq (M.monoidal.tensorHom x₁ (𝟙 d) ≫ M.monoidal.tensorHom x₂ (𝟙 d) ≫
        M.monoidal.tensorHom x₃ (𝟙 d) ⟶ 𝟙 (M.monoidal.tensorObj x d))
      ((@SymmetricMonoidalBicategoryData.comp₃TensorRight M.carrier _ (symMonData M) x y y' x
          x₁ x₂ x₃ d).hom ≫ M.monoidal.tensor.map₂ ((x₁ ◁ μ ≫ θ) ×ₘ 𝟙 (𝟙 d)) ≫
        (M.monoidal.tensorIdIso x d).hom) <|
      M.monoidal.tensorHom x₁ (𝟙 d) ◁ ((tensorator M.monoidal.tensor x₂ x₃ (𝟙 d) (𝟙 d)).hom ≫
          M.monoidal.tensor.map₂ (μ ×ₘ (λ_ (𝟙 d)).hom)) ≫
        (tensorator M.monoidal.tensor x₁ m (𝟙 d) (𝟙 d)).hom ≫
        M.monoidal.tensor.map₂ (θ ×ₘ (λ_ (𝟙 d)).hom) ≫ (M.monoidal.tensorIdIso x d).hom := by
  let T := M.monoidal.tensor
  simp [SymmetricMonoidalBicategoryData.comp₃TensorRight,
    SymmetricMonoidalBicategoryData.compTensorRight, SymmetricMonoidalBicategoryData.tensorComp,
    SymmetricMonoidalBicategoryData.tensorIso, symMonData_tensor, tensorator]
  have e : ∀ {a b z : M.carrier × M.carrier} (p : a ⟶ b) {q q' : b ⟶ z} (η : q ⟶ q')
      {W : T.obj a ⟶ T.obj z} (R : T.map (p ≫ q') ⟶ W),
      T.map p ◁ T.map₂ η ≫ (T.mapComp p q').inv ≫ R =
        (T.mapComp p q).inv ≫ T.map₂ (p ◁ η) ≫ R := by
    intros
    rw [T.map₂_whisker_left]
    simp
  congr 1
  erw [e, e]
  congr 1
  erw [← T.map₂_comp_assoc, ← T.map₂_comp_assoc, ← T.map₂_comp_assoc]
  congr 2
  apply Prod.ext
  · simp
  · simp

/-- A cancellation after a whiskered cell, tensored with an object on the left. -/
theorem comp₃TensorLeft_cancel {x y y' : M.carrier} {x₁ : x ⟶ y} {x₂ : y ⟶ y'} {x₃ : y' ⟶ x}
    {m : y ⟶ x} (μ : x₂ ≫ x₃ ⟶ m) (θ : x₁ ≫ m ⟶ 𝟙 x) (d : M.carrier) :
    @Eq (M.monoidal.tensorHom (𝟙 d) x₁ ≫ M.monoidal.tensorHom (𝟙 d) x₂ ≫
        M.monoidal.tensorHom (𝟙 d) x₃ ⟶ 𝟙 (M.monoidal.tensorObj d x))
      ((@SymmetricMonoidalBicategoryData.comp₃TensorLeft M.carrier _ (symMonData M) d x y y' x
          x₁ x₂ x₃).hom ≫ M.monoidal.tensor.map₂ (𝟙 (𝟙 d) ×ₘ (x₁ ◁ μ ≫ θ)) ≫
        (M.monoidal.tensorIdIso d x).hom) <|
      M.monoidal.tensorHom (𝟙 d) x₁ ◁ ((tensorator M.monoidal.tensor (𝟙 d) (𝟙 d) x₂ x₃).hom ≫
          M.monoidal.tensor.map₂ ((λ_ (𝟙 d)).hom ×ₘ μ)) ≫
        (tensorator M.monoidal.tensor (𝟙 d) (𝟙 d) x₁ m).hom ≫
        M.monoidal.tensor.map₂ ((λ_ (𝟙 d)).hom ×ₘ θ) ≫ (M.monoidal.tensorIdIso d x).hom := by
  let T := M.monoidal.tensor
  simp [SymmetricMonoidalBicategoryData.comp₃TensorLeft,
    SymmetricMonoidalBicategoryData.compTensorLeft, SymmetricMonoidalBicategoryData.tensorComp,
    SymmetricMonoidalBicategoryData.tensorIso, symMonData_tensor, tensorator]
  have e : ∀ {a b z : M.carrier × M.carrier} (p : a ⟶ b) {q q' : b ⟶ z} (η : q ⟶ q')
      {W : T.obj a ⟶ T.obj z} (R : T.map (p ≫ q') ⟶ W),
      T.map p ◁ T.map₂ η ≫ (T.mapComp p q').inv ≫ R =
        (T.mapComp p q).inv ≫ T.map₂ (p ◁ η) ≫ R := by
    intros
    rw [T.map₂_whisker_left]
    simp
  congr 1
  erw [e, e]
  congr 1
  erw [← T.map₂_comp_assoc, ← T.map₂_comp_assoc, ← T.map₂_comp_assoc]
  congr 2
  apply Prod.ext
  · simp
  · simp

/-- The inverse right unitor of a product cancels against the right unitor. -/
theorem rightUnitorIso₂_cancel (a b : M.carrier) :
    M.rightUnitorInvApp (M.monoidal.tensorObj a b) ◁ (M.monoidal.twoUnitors.rightApp a b).inv ≫
        (α_ _ _ _).inv ≫
        (M.rightUnitorIso₂ a b).inv ▷
          M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorUnit.rApp b) ≫
        (show M.monoidal.tensorHom (𝟙 a) (M.rightUnitorInvApp b) ≫
            M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorUnit.rApp b) ≅ 𝟙 _ from
          tensorator M.monoidal.tensor (𝟙 a) (𝟙 a) (M.rightUnitorInvApp b)
              (M.monoidal.tensorUnit.rApp b) ≪≫
            M.monoidal.tensorHomIso (λ_ (𝟙 a))
              (M.monoidal.tensorUnit.rightUnitor.counitAppIso b) ≪≫
            M.monoidal.tensorIdIso a b).hom =
      (M.monoidal.tensorUnit.rightUnitor.counitAppIso (M.monoidal.tensorObj a b)).hom := by
  let q := M.monoidal.tensorHom (𝟙 a) (M.monoidal.tensorUnit.rApp b)
  let p := M.monoidal.tensorHom (𝟙 a) (M.rightUnitorInvApp b)
  let U : q ≫ p ≅ 𝟙 _ := tensorator M.monoidal.tensor (𝟙 a) (𝟙 a) (M.monoidal.tensorUnit.rApp b)
      (M.rightUnitorInvApp b) ≪≫
    M.monoidal.tensorHomIso (λ_ (𝟙 a)) (M.monoidal.tensorUnit.rightUnitor.unitAppIso b).symm ≪≫
    M.monoidal.tensorIdIso a (M.monoidal.tensorObj b M.monoidal.tensorUnit.unit)
  let V : p ≫ q ≅ 𝟙 _ := tensorator M.monoidal.tensor (𝟙 a) (𝟙 a) (M.rightUnitorInvApp b)
      (M.monoidal.tensorUnit.rApp b) ≪≫
    M.monoidal.tensorHomIso (λ_ (𝟙 a)) (M.monoidal.tensorUnit.rightUnitor.counitAppIso b) ≪≫
    M.monoidal.tensorIdIso a b
  let cab : M.rightUnitorInvApp (M.monoidal.tensorObj a b) ≫
      M.monoidal.tensorUnit.rApp (M.monoidal.tensorObj a b) ≅ 𝟙 (M.monoidal.tensorObj a b) :=
    M.monoidal.tensorUnit.rightUnitor.counitAppIso (M.monoidal.tensorObj a b)
  have hz := (M.monoidal.tensorAdjunction (Bicategory.Adjunction.id a)
    (M.monoidal.tensorUnit.rightUnitor.appAdjunction b)).left_triangle
  have hu : (M.monoidal.tensorAdjunction (Bicategory.Adjunction.id a)
      (M.monoidal.tensorUnit.rightUnitor.appAdjunction b)).unit = U.inv := by
    simp [U, TensorAssociator.tensorAdjunction, Adjunction.prod, Bicategory.Adjunction.id,
      Pseudofunctor.mapAdjunction, TensorAssociator.tensorHomIso, tensorator,
      TensorAssociator.tensorIdIso]
    erw [Iso.trans_inv]
    simp
    congr 2
    apply congrArg
    apply Prod.ext
    · exact unitors_inv_equal.symm
    · rfl
  have hv : (M.monoidal.tensorAdjunction (Bicategory.Adjunction.id a)
      (M.monoidal.tensorUnit.rightUnitor.appAdjunction b)).counit = V.hom := by
    simp [V, TensorAssociator.tensorAdjunction, Adjunction.prod, Bicategory.Adjunction.id,
      Pseudofunctor.mapAdjunction, TensorAssociator.tensorHomIso, tensorator,
      TensorAssociator.tensorIdIso]
    erw [Iso.trans_hom]
    simp
    congr 2
    apply congrArg
    apply Prod.ext
    · exact unitors_equal.symm
    · rfl
  rw [hu, hv] at hz
  have hru : (M.rightUnitorIso₂ a b).inv =
      𝟙 _ ⊗≫ (M.rightUnitorInvApp (M.monoidal.tensorObj a b) ≫
          M.monoidal.assocApp a b M.monoidal.tensorUnit.unit) ◁ U.inv ⊗≫
        M.rightUnitorInvApp (M.monoidal.tensorObj a b) ◁
          (M.monoidal.twoUnitors.rightApp a b).hom ▷ p ⊗≫
        cab.hom ▷ p ⊗≫
          𝟙 p := by
    let ρ' := M.monoidal.twoUnitors.rightApp a b
    have h' : M.rightUnitorIso₂ a b = ((λ_ p).symm ≪≫
        whiskerRightIso cab.symm p ≪≫
        whiskerRightIso (whiskerLeftIso (M.rightUnitorInvApp (M.monoidal.tensorObj a b))
          ρ'.symm) p ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ (M.monoidal.assocApp a b M.monoidal.tensorUnit.unit) q p ≪≫
          whiskerLeftIso (M.monoidal.assocApp a b M.monoidal.tensorUnit.unit) U ≪≫ ρ_ _) :
        p ≅ _) := rfl
    rw [h']
    simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, ρ']
    clear_value U cab
    bicategory
  rw [hru]
  show M.rightUnitorInvApp (M.monoidal.tensorObj a b) ◁
      (M.monoidal.twoUnitors.rightApp a b).inv ≫ (α_ _ _ _).inv ≫ _ ▷ q ≫ V.hom = cab.hom
  change leftZigzag U.inv V.hom = (λ_ q).hom ≫ (ρ_ q).inv at hz
  clear hru hu hv
  clear_value U V cab
  let ri := M.rightUnitorInvApp (M.monoidal.tensorObj a b)
  let A := M.monoidal.assocApp a b M.monoidal.tensorUnit.unit
  let r := M.monoidal.tensorUnit.rApp (M.monoidal.tensorObj a b)
  let ρ' : A ≫ q ≅ r := M.monoidal.twoUnitors.rightApp a b
  show ri ◁ ρ'.inv ≫ (α_ ri A q).inv ≫
    (𝟙 (ri ≫ A) ⊗≫ (ri ≫ A) ◁ U.inv ⊗≫ ri ◁ ρ'.hom ▷ p ⊗≫ cab.hom ▷ p ⊗≫ 𝟙 p) ▷ q ≫ V.hom =
      cab.hom
  clear_value ρ'
  calc
    _ = 𝟙 (ri ≫ r) ⊗≫ ri ◁ ρ'.inv ⊗≫ (ri ≫ A) ◁ U.inv ▷ q ⊗≫
        ((ri ◁ ρ'.hom ⊗≫ cab.hom) ▷ (p ≫ q) ≫ 𝟙 (M.monoidal.tensorObj a b) ◁ V.hom) ⊗≫
        𝟙 (𝟙 (M.monoidal.tensorObj a b)) := by bicategory
    _ = 𝟙 (ri ≫ r) ⊗≫ ri ◁ ρ'.inv ⊗≫ (ri ≫ A) ◁ leftZigzag U.inv V.hom ⊗≫
        ri ◁ ρ'.hom ⊗≫ cab.hom ⊗≫ 𝟙 (𝟙 (M.monoidal.tensorObj a b)) := by
      rw [← Bicategory.whisker_exchange]
      unfold leftZigzag
      bicategory
    _ = 𝟙 (ri ≫ r) ⊗≫ ri ◁ (ρ'.inv ≫ ρ'.hom) ⊗≫ cab.hom ⊗≫
        𝟙 (𝟙 (M.monoidal.tensorObj a b)) := by
      rw [hz]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

/-- A pasting of three cells tensored with an object on the right. -/
theorem tensorRight_paste {x y y' : M.carrier} {s : x ⟶ y} {r : y ⟶ x} {w : y ⟶ y'}
    {q : y' ⟶ x} {p : x ⟶ y'} (P : r ⟶ w ≫ q) (R : s ≫ w ⟶ p) (C : p ≫ q ⟶ 𝟙 x) (d : M.carrier) :
    M.monoidal.tensorHom s (𝟙 d) ◁ (M.monoidal.tensor.map₂ (P ×ₘ (λ_ (𝟙 d)).inv) ≫
          (tensorator M.monoidal.tensor w q (𝟙 d) (𝟙 d)).inv) ≫
        (α_ _ _ _).inv ≫
        ((@SymmetricMonoidalBicategoryData.compTensorRight M.carrier _ (symMonData M) x y y'
            s w d).hom ≫ M.monoidal.tensor.map₂ (R ×ₘ 𝟙 (𝟙 d))) ▷
          M.monoidal.tensorHom q (𝟙 d) ≫
        (tensorator M.monoidal.tensor p q (𝟙 d) (𝟙 d)).hom ≫
        M.monoidal.tensor.map₂ (C ×ₘ (λ_ (𝟙 d)).hom) ≫ (M.monoidal.tensorIdIso x d).hom =
      (tensorator M.monoidal.tensor s r (𝟙 d) (𝟙 d)).hom ≫
        M.monoidal.tensor.map₂ ((s ◁ P ≫ (α_ s w q).inv ≫ R ▷ q ≫ C) ×ₘ (λ_ (𝟙 d)).hom) ≫
        (M.monoidal.tensorIdIso x d).hom := by
  let T := M.monoidal.tensor
  simp [SymmetricMonoidalBicategoryData.compTensorRight,
    SymmetricMonoidalBicategoryData.tensorComp, SymmetricMonoidalBicategoryData.tensorIso,
    symMonData_tensor, tensorator]
  have eR : ∀ {a b z : M.carrier × M.carrier} {p p' : a ⟶ b} (η : p ⟶ p') (q : b ⟶ z)
      {W : T.obj a ⟶ T.obj z} (S : T.map (p' ≫ q) ⟶ W),
      T.map₂ η ▷ T.map q ≫ (T.mapComp p' q).inv ≫ S =
        (T.mapComp p q).inv ≫ T.map₂ (η ▷ q) ≫ S := by
    intros
    rw [T.map₂_whisker_right]
    simp
  have eL : ∀ {a b z : M.carrier × M.carrier} (p : a ⟶ b) {q q' : b ⟶ z} (η : q ⟶ q')
      {W : T.obj a ⟶ T.obj z} (S : T.map (p ≫ q') ⟶ W),
      T.map p ◁ T.map₂ η ≫ (T.mapComp p q').inv ≫ S =
        (T.mapComp p q).inv ≫ T.map₂ (p ◁ η) ≫ S := by
    intros
    rw [T.map₂_whisker_left]
    simp
  have eA : ∀ {a b c z : M.carrier × M.carrier} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ z)
      {W : T.obj a ⟶ T.obj z} (S : T.map ((f ≫ g) ≫ h) ⟶ W),
      T.map f ◁ (T.mapComp g h).hom ≫ (α_ _ _ _).inv ≫ (T.mapComp f g).inv ▷ T.map h ≫
          (T.mapComp (f ≫ g) h).inv ≫ S =
        (T.mapComp f (g ≫ h)).inv ≫ T.map₂ (α_ f g h).inv ≫ S := by
    intros
    simp [BicatSquare.map₂_associator_inv]
  erw [eR, eR, eA, eL]
  congr 1
  erw [← T.map₂_comp_assoc, ← T.map₂_comp_assoc, ← T.map₂_comp_assoc, ← T.map₂_comp_assoc]
  congr 2
  apply Prod.ext
  · simp
  · simp

end Canon.Bridge
