import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Coherence


noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

theorem wIso_nil_hom {X : Type w} (c : X → C) (u q : List (X × ZMod 2)) :
    (wIso c [] u q).hom =
      ((wordObjAppendIso c u q).hom ≫ (λ_ _).inv ▷ _ : wordObj c ([] ++ u ++ q) ⟶ _) :=
  rfl

theorem wIso_nil_inv {X : Type w} (c : X → C) (u q : List (X × ZMod 2)) :
    (wIso c [] u q).inv =
      ((λ_ _).hom ▷ _ ≫ (wordObjAppendIso c u q).inv : _ ⟶ wordObj c ([] ++ u ++ q)) :=
  rfl

theorem wIso_hom_eq {X : Type w} (c : X → C) (u m r : List (X × ZMod 2)) :
    (wIso c u m r).hom = eqToHom (congrArg (wordObj c) (List.append_assoc u m r)) ≫
      (wordObjAppendIso c u (m ++ r)).hom ≫ wordObj c u ◁ (wordObjAppendIso c m r).hom ≫
        (α_ _ _ _).inv := by
  rw [← cancel_mono (α_ _ _ _).hom]
  simp only [wIso, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact appendAssoc C X c u m r

theorem wIso_inv_eq {X : Type w} (c : X → C) (u m r : List (X × ZMod 2)) :
    (wIso c u m r).inv = (α_ _ _ _).hom ≫ wordObj c u ◁ (wordObjAppendIso c m r).inv ≫
      (wordObjAppendIso c u (m ++ r)).inv ≫
        eqToHom (congrArg (wordObj c) (List.append_assoc u m r).symm) := by
  refine Iso.inv_ext ?_
  rw [wIso_hom_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc,
    Iso.hom_inv_id_assoc, eqToHom_trans, eqToHom_refl]

theorem wAI_append_nil_inv {X : Type w} (c : X → C) (l : List (X × ZMod 2)) :
    (wordObjAppendIso c l []).inv =
      (ρ_ _).hom ≫ eqToHom (congrArg (wordObj c) (List.append_nil l).symm) := by
  refine Iso.inv_ext ?_
  rw [appendNil C]
  dsimp only [wordObj]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl]

variable [PivotalCategory C]

theorem evalPath_lay_left {S : AutonomousSignature.{w}} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (g : S.Generator (ZMod 2)) (m r : Word S)
    (hx : (⟨g.dom pivotalLabels ++ m ++ r⟩ : B S).word = [] ++ g.dom pivotalLabels ++ (m ++ r))
    (hy : (⟨g.cod pivotalLabels ++ m ++ r⟩ : B S).word = [] ++ g.cod pivotalLabels ++ (m ++ r)) :
    evalPath c β (lay ⟨g.dom pivotalLabels ++ m ++ r⟩ ⟨g.cod pivotalLabels ++ m ++ r⟩ [] g
        (m ++ r) hx hy) =
      (wIso c (g.dom pivotalLabels) m r).hom ≫
        (evalGenerator c β g ▷ wordObj c m) ▷ wordObj c r ≫
          (wIso c (g.cod pivotalLabels) m r).inv := by
  rw [layEval C, wIso_nil_hom, wIso_nil_inv, wIso_hom_eq, wIso_inv_eq]
  dsimp only [wordObj]
  simp only [Category.assoc]
  rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
    whiskerLeft_hom_inv_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    ← leftUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem evalPath_lay_right {S : AutonomousSignature.{w}} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (g : S.Generator (ZMod 2)) (a m : Word S)
    (hx : (⟨a ++ m ++ g.dom pivotalLabels⟩ : B S).word = a ++ m ++ g.dom pivotalLabels ++ [])
    (hy : (⟨a ++ m ++ g.cod pivotalLabels⟩ : B S).word = a ++ m ++ g.cod pivotalLabels ++ []) :
    evalPath c β (lay ⟨a ++ m ++ g.dom pivotalLabels⟩ ⟨a ++ m ++ g.cod pivotalLabels⟩ (a ++ m) g
        [] hx hy) =
      (wIso c a m (g.dom pivotalLabels)).hom ≫
        (wordObj c a ⊗ wordObj c m) ◁ evalGenerator c β g ≫
          (wIso c a m (g.cod pivotalLabels)).inv := by
  rw [layEval C]
  simp only [wIso, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  rw [appendNil C, wAI_append_nil_inv]
  dsimp only [wordObj]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc, ← rightUnitor_inv_naturality_assoc,
    ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc,
    hom_inv_whiskerRight_assoc, eqToHom_trans_assoc, eqToHom_trans]
  erw [eqToHom_refl, eqToHom_refl]
  simp only [Category.id_comp, Category.comp_id]

variable (C) in
theorem interchange : InterchangeProp C := by
  intro S c β g h m
  have e₁ : (⟨g.dom pivotalLabels ++ m ++ h.dom pivotalLabels⟩ : B S).word =
      [] ++ g.dom pivotalLabels ++ (m ++ h.dom pivotalLabels) := List.append_assoc _ _ _
  have e₂ : (⟨g.cod pivotalLabels ++ m ++ h.dom pivotalLabels⟩ : B S).word =
      [] ++ g.cod pivotalLabels ++ (m ++ h.dom pivotalLabels) := List.append_assoc _ _ _
  have e₃ : (⟨g.cod pivotalLabels ++ m ++ h.dom pivotalLabels⟩ : B S).word =
      g.cod pivotalLabels ++ m ++ h.dom pivotalLabels ++ [] := (List.append_nil _).symm
  have e₄ : (⟨g.cod pivotalLabels ++ m ++ h.cod pivotalLabels⟩ : B S).word =
      g.cod pivotalLabels ++ m ++ h.cod pivotalLabels ++ [] := (List.append_nil _).symm
  have e₅ : (⟨g.dom pivotalLabels ++ m ++ h.dom pivotalLabels⟩ : B S).word =
      g.dom pivotalLabels ++ m ++ h.dom pivotalLabels ++ [] := (List.append_nil _).symm
  have e₆ : (⟨g.dom pivotalLabels ++ m ++ h.cod pivotalLabels⟩ : B S).word =
      g.dom pivotalLabels ++ m ++ h.cod pivotalLabels ++ [] := (List.append_nil _).symm
  have e₇ : (⟨g.dom pivotalLabels ++ m ++ h.cod pivotalLabels⟩ : B S).word =
      [] ++ g.dom pivotalLabels ++ (m ++ h.cod pivotalLabels) := List.append_assoc _ _ _
  have e₈ : (⟨g.cod pivotalLabels ++ m ++ h.cod pivotalLabels⟩ : B S).word =
      [] ++ g.cod pivotalLabels ++ (m ++ h.cod pivotalLabels) := List.append_assoc _ _ _
  have hL : ichL g h m =
      (lay _ _ [] g (m ++ h.dom pivotalLabels) e₁ e₂).comp
        (lay _ _ (g.cod pivotalLabels ++ m) h [] e₃ e₄) := rfl
  have hR : ichR g h m =
      (lay _ _ (g.dom pivotalLabels ++ m) h [] e₅ e₆).comp
        (lay _ _ [] g (m ++ h.cod pivotalLabels) e₇ e₈) := rfl
  rw [hL, hR, evalPath_comp', evalPath_comp', evalPath_lay_left, evalPath_lay_right,
    evalPath_lay_right, evalPath_lay_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc]

end CategoryTheory.PivotalIsotopy
