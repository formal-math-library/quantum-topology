import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Props

noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The forward map of `wordObjAppendIso` at `[]`: the inverse left unitor. -/
theorem wAI_nil_hom {X : Type*} (c : X → C) (l : List (X × ZMod 2)) :
    (wordObjAppendIso c [] l).hom = ((λ_ (wordObj c l)).inv : wordObj c ([] ++ l) ⟶ _) :=
  rfl

/-- The backward map of `wordObjAppendIso` at `[]`: the left unitor. -/
theorem wAI_nil_inv {X : Type*} (c : X → C) (l : List (X × ZMod 2)) :
    (wordObjAppendIso c [] l).inv = ((λ_ (wordObj c l)).hom : _ ⟶ wordObj c ([] ++ l)) :=
  rfl

/-- The forward map of `wordObjAppendIso` at `a :: l₁`. -/
theorem wAI_cons_hom {X : Type*} (c : X → C) (a : X × ZMod 2) (l₁ l₂ : List (X × ZMod 2)) :
    (wordObjAppendIso c (a :: l₁) l₂).hom =
      (wireObj (c a.1) a.2 ◁ (wordObjAppendIso c l₁ l₂).hom ≫ (α_ _ _ _).inv :
        wordObj c (a :: l₁ ++ l₂) ⟶ wordObj c (a :: l₁) ⊗ wordObj c l₂) :=
  rfl

/-- The backward map of `wordObjAppendIso` at `a :: l₁`. -/
theorem wAI_cons_inv {X : Type*} (c : X → C) (a : X × ZMod 2) (l₁ l₂ : List (X × ZMod 2)) :
    (wordObjAppendIso c (a :: l₁) l₂).inv =
      ((α_ _ _ _).hom ≫ wireObj (c a.1) a.2 ◁ (wordObjAppendIso c l₁ l₂).inv :
        wordObj c (a :: l₁) ⊗ wordObj c l₂ ⟶ wordObj c (a :: l₁ ++ l₂)) :=
  rfl

variable (C) in
/-- K0: appending the empty word is the right unitor, up to `l ++ [] = l`. -/
theorem appendNil : AppendNilProp C := by
  intro X c l
  induction l with
  | nil =>
    show (λ_ (𝟙_ C)).inv = 𝟙 _ ≫ (ρ_ (𝟙_ C)).inv
    simp only [unitors_inv_equal, Category.id_comp]
  | cons a l ih =>
    rw [wAI_cons_hom, ih]
    dsimp only [wordObj, List.cons_append]
    simp only [List.append_eq, whiskerLeft_comp, whiskerLeft_eqToHom, whiskerLeft_rightUnitor_inv,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (C) in
/-- K: the triple-append coherence of `wordObjAppendIso`. -/
theorem appendAssoc : AppendAssocProp C := by
  intro X c l₁ l₂ l₃
  induction l₁ with
  | nil =>
    simp only [List.nil_append, wordObj, wordObjAppendIso, Iso.symm_hom,
      leftUnitor_inv_whiskerRight, Category.assoc, Iso.inv_hom_id, Category.comp_id, eqToHom_refl,
      id_whiskerLeft, Iso.inv_hom_id_assoc, Category.id_comp]
  | cons a l₁ ih =>
    dsimp only [List.cons_append]
    simp only [wAI_cons_hom]
    dsimp only [wordObj, List.cons_append]
    simp only [comp_whiskerRight, Category.assoc]
    have h5 : ∀ W X Y Z : C, (α_ W (X ⊗ Y) Z).inv ≫ (α_ W X Y).inv ▷ Z ≫ (α_ (W ⊗ X) Y Z).hom =
        W ◁ (α_ X Y Z).hom ≫ (α_ W X (Y ⊗ Z)).inv := fun W X Y Z => by monoidal
    rw [← associator_inv_naturality_middle_assoc, h5, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc, Category.assoc, ih]
    simp only [List.append_eq, whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc,
      tensor_whiskerLeft, Iso.inv_hom_id_assoc]

variable [PivotalCategory C]

variable (C) in
/-- L: the value of one layer is the value of its generator, whiskered through `wIso`. -/
theorem layEval : LayProp C := by
  intro S c β x y p g q hx hy
  simp only [lay, Quiver.Hom.toPath, evalPath, evalLayer, whisker_assoc, Category.assoc,
    Category.id_comp, wIso, Iso.trans_hom, whiskerRightIso_hom, Iso.trans_inv, whiskerRightIso_inv]

end CategoryTheory.PivotalIsotopy
