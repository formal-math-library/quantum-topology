import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Props


noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

section Ext

variable {X : Type w} (c : X → C)

def extL (P : List (X × ZMod 2)) {D E : List (X × ZMod 2)} (f : wordObj c D ⟶ wordObj c E) :
    wordObj c (P ++ D) ⟶ wordObj c (P ++ E) :=
  (wordObjAppendIso c P D).hom ≫ wordObj c P ◁ f ≫ (wordObjAppendIso c P E).inv

def extR {D E : List (X × ZMod 2)} (f : wordObj c D ⟶ wordObj c E) (A : List (X × ZMod 2)) :
    wordObj c (D ++ A) ⟶ wordObj c (E ++ A) :=
  (wordObjAppendIso c D A).hom ≫ f ▷ wordObj c A ≫ (wordObjAppendIso c E A).inv

theorem extL_comp (P : List (X × ZMod 2)) {D E F : List (X × ZMod 2)}
    (f : wordObj c D ⟶ wordObj c E) (g : wordObj c E ⟶ wordObj c F) :
    extL c P (f ≫ g) = extL c P f ≫ extL c P g := by
  simp only [extL, MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]

theorem extR_comp (A : List (X × ZMod 2)) {D E F : List (X × ZMod 2)}
    (f : wordObj c D ⟶ wordObj c E) (g : wordObj c E ⟶ wordObj c F) :
    extR c (f ≫ g) A = extR c f A ≫ extR c g A := by
  simp only [extR, MonoidalCategory.comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]

theorem extL_eqToHom (P : List (X × ZMod 2)) {D E : List (X × ZMod 2)} (h : D = E)
    (h' : wordObj c D = wordObj c E) :
    extL c P (eqToHom h') = eqToHom (congrArg (wordObj c) (congrArg (P ++ ·) h)) := by
  subst h
  simp only [extL, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id]

theorem extR_eqToHom (A : List (X × ZMod 2)) {D E : List (X × ZMod 2)} (h : D = E)
    (h' : wordObj c D = wordObj c E) :
    extR c (eqToHom h') A = eqToHom (congrArg (wordObj c) (congrArg (· ++ A) h)) := by
  subst h
  simp only [extR, eqToHom_refl, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Iso.hom_inv_id]

variable {c}

theorem appendIso_hom_of (hK : AppendAssocProp.{w} C) (l₁ l₂ l₃ : List (X × ZMod 2)) :
    (wordObjAppendIso c (l₁ ++ l₂) l₃).hom =
      eqToHom (congrArg (wordObj c) (List.append_assoc l₁ l₂ l₃)) ≫
        (wordObjAppendIso c l₁ (l₂ ++ l₃)).hom ≫ _ ◁ (wordObjAppendIso c l₂ l₃).hom ≫
          (α_ _ _ _).inv ≫ (wordObjAppendIso c l₁ l₂).inv ▷ _ := by
  have h := hK X c l₁ l₂ l₃
  calc (wordObjAppendIso c (l₁ ++ l₂) l₃).hom
      = ((wordObjAppendIso c (l₁ ++ l₂) l₃).hom ≫ (wordObjAppendIso c l₁ l₂).hom ▷ _ ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ (wordObjAppendIso c l₁ l₂).inv ▷ _ := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.hom_inv_whiskerRight,
          Category.comp_id]
    _ = _ := by rw [h]; simp only [Category.assoc]

theorem appendIso_inv_of (hK : AppendAssocProp.{w} C) (l₁ l₂ l₃ : List (X × ZMod 2)) :
    (wordObjAppendIso c (l₁ ++ l₂) l₃).inv =
      (wordObjAppendIso c l₁ l₂).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (wordObjAppendIso c l₂ l₃).inv ≫ (wordObjAppendIso c l₁ (l₂ ++ l₃)).inv ≫
          eqToHom (congrArg (wordObj c) (List.append_assoc l₁ l₂ l₃).symm) := by
  rw [← cancel_epi (wordObjAppendIso c (l₁ ++ l₂) l₃).hom, Iso.hom_inv_id,
    appendIso_hom_of hK]
  simp only [Category.assoc, MonoidalCategory.inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc,
    eqToHom_trans, eqToHom_refl]

theorem extL_append (hK : AppendAssocProp.{w} C) (P₁ P₂ : List (X × ZMod 2))
    {D E : List (X × ZMod 2)} (f : wordObj c D ⟶ wordObj c E) :
    extL c (P₁ ++ P₂) f =
      eqToHom (congrArg (wordObj c) (List.append_assoc P₁ P₂ D)) ≫ extL c P₁ (extL c P₂ f) ≫
        eqToHom (congrArg (wordObj c) (List.append_assoc P₁ P₂ E).symm) := by
  simp only [extL]
  rw [appendIso_hom_of hK, appendIso_inv_of hK]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  congr 3
  rw [← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc,
    MonoidalCategory.tensor_whiskerLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem extR_append (hK : AppendAssocProp.{w} C) (A₁ A₂ : List (X × ZMod 2))
    {D E : List (X × ZMod 2)} (f : wordObj c D ⟶ wordObj c E) :
    extR c f (A₁ ++ A₂) =
      eqToHom (congrArg (wordObj c) (List.append_assoc D A₁ A₂).symm) ≫
        extR c (extR c f A₁) A₂ ≫
          eqToHom (congrArg (wordObj c) (List.append_assoc E A₁ A₂)) := by
  simp only [extR]
  rw [appendIso_hom_of hK, appendIso_inv_of hK]
  simp only [Category.assoc, MonoidalCategory.comp_whiskerRight, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, MonoidalCategory.inv_hom_whiskerRight_assoc,
    eqToHom_trans, Category.comp_id]
  congr 1
  rw [← MonoidalCategory.whiskerRight_tensor_assoc, MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.whiskerLeft_hom_inv_assoc]

theorem extR_extL (hK : AppendAssocProp.{w} C) (P A : List (X × ZMod 2))
    {D E : List (X × ZMod 2)} (f : wordObj c D ⟶ wordObj c E) :
    extR c (extL c P f) A =
      eqToHom (congrArg (wordObj c) (List.append_assoc P D A)) ≫ extL c P (extR c f A) ≫
        eqToHom (congrArg (wordObj c) (List.append_assoc P E A).symm) := by
  simp only [extR, extL]
  rw [appendIso_hom_of hK, appendIso_inv_of hK]
  simp only [Category.assoc, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.inv_hom_whiskerRight_assoc, MonoidalCategory.whisker_assoc,
    Iso.inv_hom_id_assoc]

theorem wIso_conj (p u u' q : List (X × ZMod 2)) (f : wordObj c u ⟶ wordObj c u') :
    (wIso c p u q).hom ≫ (wordObj c p ◁ f) ▷ wordObj c q ≫ (wIso c p u' q).inv =
      extR c (extL c p f) q := by
  simp only [wIso, extR, extL, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, MonoidalCategory.comp_whiskerRight, Category.assoc]

end Ext

variable [PivotalCategory C]

omit [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] in
theorem eqToHom_sandwich {A A₁ A₂ A₃ B B₁ B₂ B₃ : C} (f : A ⟶ B) (h₁ : A = A₁) (h₂ : A₁ = A₂)
    (h₃ : A₂ = A₃) (h₄ : A₃ = A) (k₁ : B = B₁) (k₂ : B₁ = B₂) (k₃ : B₂ = B₃) (k₄ : B₃ = B) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ ≫ eqToHom h₄ ≫ f ≫
      eqToHom k₁ ≫ eqToHom k₂ ≫ eqToHom k₃ ≫ eqToHom k₄ = f := by
  subst h₁ h₂ h₃ k₁ k₂ k₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

omit [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] in
theorem conj_comp {A A' B B' D D' : C} (i : A ≅ A') (j : B ≅ B') (k : D ≅ D') (f : A' ⟶ B')
    (g : B' ⟶ D') : (i.hom ≫ f ≫ j.inv) ≫ j.hom ≫ g ≫ k.inv = i.hom ≫ (f ≫ g) ≫ k.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem evalLayer_eq {S : AutonomousSignature.{w}} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    {x y : B S} (ℓ : S.LabelledLayer pivotalLabels x y) :
    evalLayer c β ℓ =
      eqToHom (congrArg (wordObj c) ℓ.src) ≫
        extR c (extL c ℓ.below (evalGenerator c β ℓ.gen)) ℓ.above ≫
          eqToHom (congrArg (wordObj c) ℓ.tgt.symm) := by
  simp only [evalLayer, extR, extL, MonoidalCategory.comp_whiskerRight, Category.assoc]

theorem evalLayer_whisker (hK : AppendAssocProp.{w} C) {S : AutonomousSignature.{w}}
    (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (p q : Word S) {x y : B S} (ℓ : S.LabelledLayer pivotalLabels x y) :
    evalLayer c β ((whisker p q).map ℓ) =
      (wIso c p x.word q).hom ≫ (wordObj c p ◁ evalLayer c β ℓ) ▷ wordObj c q ≫
        (wIso c p y.word q).inv := by
  obtain ⟨b, g, a, hs, ht⟩ := ℓ
  obtain ⟨xw⟩ := x
  obtain ⟨yw⟩ := y
  dsimp only at hs ht
  subst hs ht
  rw [wIso_conj, evalLayer_eq, evalLayer_eq]
  dsimp only [whisker]
  rw [extL_append hK, extR_append hK]
  simp (disch := simp only [List.append_assoc]) only [extR_comp, extR_eqToHom, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rw [extR_extL hK p a]
  simp (disch := simp only [List.append_assoc]) only [extR_comp, extR_eqToHom, Category.assoc]
  exact eqToHom_sandwich (C := C) _ _ _ _ _ _ _ _ _

theorem evalWhisker_of_appendAssoc (hK : AppendAssocProp.{w} C) : EvalWhiskerProp.{w} C := by
  intro S c β p q u z M
  induction M with
  | nil =>
    simp only [Prefunctor.mapPath_nil, AutonomousSignature.evalPath,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Iso.hom_inv_id]
    rfl
  | cons M ℓ ih =>
    rw [Prefunctor.mapPath_cons, AutonomousSignature.evalPath, AutonomousSignature.evalPath, ih,
      evalLayer_whisker hK, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
    exact conj_comp (C := C) _ _ _ _ _

end CategoryTheory.PivotalIsotopy
