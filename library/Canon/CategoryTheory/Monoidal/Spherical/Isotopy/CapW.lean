import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Resplit


noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

omit [PivotalCategory C] in
theorem eqToHom_wordObj {X : Type w} {c : X → C} {l l' : List (X × ZMod 2)} (hl : l = l')
    (h : wordObj c l = wordObj c l') : eqToHom h = tr c hl := rfl

omit [PivotalCategory C] in
@[reassoc]
theorem tr_whiskerRight_appendIso_inv {X : Type w} {c : X → C} {l₁ l₁' : List (X × ZMod 2)}
    (h : l₁ = l₁') (l₂ : List (X × ZMod 2)) :
    tr c h ▷ wordObj c l₂ ≫ (wordObjAppendIso c l₁' l₂).inv =
      (wordObjAppendIso c l₁ l₂).inv ≫ tr c (congrArg (· ++ l₂) h) := by
  subst h; simp only [tr, eqToHom_refl, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Category.comp_id]

omit [PivotalCategory C] in
theorem appendIso_append_inv {X : Type w} {c : X → C} (hK : AppendAssocProp.{w} C)
    (l₁ l₂ l₃ : List (X × ZMod 2)) :
    (wordObjAppendIso c (l₁ ++ l₂) l₃).inv = (wordObjAppendIso c l₁ l₂).hom ▷ _ ≫
      (α_ _ _ _).hom ≫ wordObj c l₁ ◁ (wordObjAppendIso c l₂ l₃).inv ≫
        (wordObjAppendIso c l₁ (l₂ ++ l₃)).inv ≫ tr c (List.append_assoc l₁ l₂ l₃).symm := by
  have e : (wordObjAppendIso c (l₁ ++ l₂) l₃).inv =
      (wordObjAppendIso c l₁ l₂).hom ▷ _ ≫ (wIso c l₁ l₂ l₃).inv := by
    simp only [wIso, Iso.trans_inv, whiskerRightIso_inv,
      ← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [e, wIso_inv_of hK]

omit [PivotalCategory C] in
@[reassoc]
theorem appendIso_inv_tr_hom {X : Type w} {c : X → C} (l₁ : List (X × ZMod 2))
    {l₂ l₂' : List (X × ZMod 2)} (h : l₁ ++ l₂ = l₁ ++ l₂') :
    (wordObjAppendIso c l₁ l₂).inv ≫ tr c h ≫ (wordObjAppendIso c l₁ l₂').hom =
      wordObj c l₁ ◁ tr c (List.append_cancel_left h) := by
  obtain rfl := List.append_cancel_left h
  simp only [tr, eqToHom_refl, Category.id_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id]

theorem evalPath_nilOf {S : AutonomousSignature.{w}} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (x y : B S) (h : x.word = y.word) : evalPath c β (nilOf x y h) = tr c h := by
  cases x; cases y; cases h; rfl

def capVal {S : AutonomousSignature.{w}} (c : S.Obj → C) (w : Word S) :
    𝟙_ C ⟶ wordObj c (bar w ++ w) :=
  (wordPairing c w).coevaluation' ≫ (wordObjAppendIso c (bar w) w).inv

theorem wordPairing_cons_coevaluation {S : AutonomousSignature.{w}} (c : S.Obj → C)
    (a : S.Obj × ZMod 2) (w : Word S) :
    (wordPairing c (a :: w)).coevaluation' =
      (letI := wordPairing c w; letI := wirePairing (c a.1) a.2
        (η_ (wordObj c (bar w)) (wordObj c w) ⊗≫
          (wordObj c (bar w) ◁ η_ (wireObj (c a.1) (a.2 + 1)) (wireObj (c a.1) a.2)) ▷
            wordObj c w ⊗≫
          𝟙 ((wordObj c (bar w) ⊗ wireObj (c a.1) (a.2 + 1)) ⊗
            (wireObj (c a.1) a.2 ⊗ wordObj c w)) :
          𝟙_ C ⟶ (wordObj c (bar w) ⊗ wireObj (c a.1) (a.2 + 1)) ⊗ wordObj c (a :: w))) ≫
      (wordObj c (bar w) ◁ (ρ_ _).inv :
        _ ⟶ wordObj c (bar w) ⊗ wordObj c [(a.1, a.2 + 1)]) ▷ wordObj c (a :: w) ≫
      (wordObjAppendIso c (bar w) [(a.1, a.2 + 1)]).inv ▷ wordObj c (a :: w) ≫
      tr c (by simp [bar]) ▷ wordObj c (a :: w) := by
  rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
    wordPairing.eq_2, ← Category.assoc]
  rfl

theorem capVal_cons (hK : AppendAssocProp.{w} C) {S : AutonomousSignature.{w}}
    (c : S.Obj → C) (a : S.Obj × ZMod 2) (w : Word S) :
    capVal c w ≫ tr c (congrArg (· ++ w) (List.append_nil (bar w)).symm) ≫
        wE c (bar w) w (u := []) (u' := [(a.1, a.2 + 1), (a.1, a.2)])
          ((wirePairing (c a.1) a.2).coevaluation' ≫ _ ◁ (ρ_ _).inv) =
      capVal c (a :: w) ≫ tr c (by simp [bar]) := by
  rw [wE_eq_Lw_Rw hK]
  rw [capVal, capVal, wordPairing_cons_coevaluation]
  dsimp only [Lw, Rw, List.nil_append, List.cons_append]
  simp only [Category.assoc, tr_tr_assoc]
  simp only [tr_self, Category.id_comp,
    Iso.inv_hom_id_assoc]
  have hb : bar w ++ [(a.1, a.2 + 1)] = bar (a :: w) := by simp [bar]
  have e₃ : (wordObjAppendIso c (bar w) [(a.1, a.2 + 1)]).inv ▷ wordObj c (a :: w) ≫
      tr c hb ▷ wordObj c (a :: w) ≫ (wordObjAppendIso c (bar (a :: w)) (a :: w)).inv =
      (α_ _ _ _).hom ≫ wordObj c (bar w) ◁ (wordObjAppendIso c [(a.1, a.2 + 1)] (a :: w)).inv ≫
        (wordObjAppendIso c (bar w) ([(a.1, a.2 + 1)] ++ a :: w)).inv ≫
        tr c ((List.append_assoc _ _ _).symm.trans (congrArg (· ++ a :: w) hb)) := by
    rw [tr_whiskerRight_appendIso_inv, appendIso_append_inv hK]
    simp only [MonoidalCategory.inv_hom_whiskerRight_assoc, Category.assoc, tr_tr]
  dsimp only [wordObj, List.cons_append, List.nil_append] at e₃ ⊢
  simp only [reassoc_of% e₃, tr_tr]
  simp only [← Category.assoc]
  congr 2
  dsimp only [wordObjAppendIso, Iso.trans, Iso.symm, whiskerLeftIso, wordObj, List.nil_append]
  monoidal

def capVal0 {S : AutonomousSignature.{w}} (c : S.Obj → C) (w : Word S) :
    wordObj c [] ⟶ wordObj c (bar w ++ w) :=
  capVal c w

theorem capVal_cons' (hK : AppendAssocProp.{w} C) {S : AutonomousSignature.{w}}
    (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (a : S.Obj × ZMod 2) (w : Word S) (h₁ : bar w ++ w = bar w ++ (Generator.cap a.1 a.2).dom
      pivotalLabels ++ w)
    (h₂ : bar (a :: w) ++ a :: w = bar w ++ (Generator.cap a.1 a.2).cod pivotalLabels ++ w) :
    capVal0 c w ≫ tr c h₁ ≫ wE c (bar w) w (evalGenerator c β (.cap a.1 a.2)) =
      capVal0 c (a :: w) ≫ tr c h₂ :=
  capVal_cons hK c a w

theorem evalPath_lay (hL : LayProp.{w} C) {S : AutonomousSignature.{w}} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (x y : B S) (p : Word S) (g : S.Generator (ZMod 2)) (q : Word S)
    (hx : x.word = p ++ g.dom pivotalLabels ++ q) (hy : y.word = p ++ g.cod pivotalLabels ++ q) :
    evalPath c β (lay x y p g q hx hy) =
      tr c hx ≫ wE c p q (evalGenerator c β g) ≫ tr c hy.symm := by
  rw [hL S c β x y p g q hx hy]; simp only [wE, tr, Category.assoc]

omit [PivotalCategory C] in
@[reassoc]
theorem wE_tr_wE {X : Type w} {c : X → C} (p q : List (X × ZMod 2))
    {u₀ u v u₁ : List (X × ZMod 2)} (f : wordObj c u₀ ⟶ wordObj c u)
    (h : p ++ u ++ q = p ++ v ++ q) (g : wordObj c v ⟶ wordObj c u₁) :
    wE c p q f ≫ tr c h ≫ wE c p q g =
      wE c p q (f ≫ tr c (List.append_cancel_left (List.append_cancel_right h)) ≫ g) := by
  obtain rfl := List.append_cancel_left (List.append_cancel_right h)
  simp only [tr_self, Category.id_comp, wE_comp]

omit [PivotalCategory C] in
theorem wE_comp_tr {X : Type w} {c : X → C} (p q : List (X × ZMod 2))
    {u₀ u v : List (X × ZMod 2)} (f : wordObj c u₀ ⟶ wordObj c u) (h : u = v) :
    wE c p q (f ≫ tr c h) = wE c p q f ≫ tr c (congrArg (p ++ · ++ q) h) := by
  subst h; simp only [tr_self, Category.comp_id]

theorem evalPath_capW (hL : LayProp.{w} C) (hK : AppendAssocProp.{w} C)
    {S : AutonomousSignature.{w}} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (w : Word S) : ∀ (p q : Word S) (x y : B S) (hx : x.word = p ++ q)
      (hy : y.word = p ++ bar w ++ w ++ q),
      evalPath c β (capW w p q x y hx hy) =
        tr c (by simp [hx] : x.word = p ++ [] ++ q) ≫ wE c p q (u := []) (capVal0 c w) ≫
          tr c (by simp [hy] : p ++ (bar w ++ w) ++ q = y.word) := by
  induction w with
  | nil =>
    intro p q x y hx hy
    have e : wE c p q (u := []) (capVal0 c []) =
        tr c (l := p ++ [] ++ q) (l' := p ++ (bar [] ++ []) ++ q) (by simp [bar]) := by
      change (wIso c p [] q).hom ≫
          (wordObj c p ◁ ((ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom)) ▷ wordObj c q ≫
          (wIso c p [] q).inv = 𝟙 _
      rw [← unitors_inv_equal, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        MonoidalCategory.id_whiskerRight]
      exact Eq.trans (congrArg _ (Category.id_comp _)) (Iso.hom_inv_id _)
    rw [capW, evalPath_nilOf, e]
    simp only [tr_tr]
  | cons a w ih =>
    intro p q x y hx hy
    rw [capW, evalPath_comp', ih, evalPath_lay hL, wE_append hK]
    simp only [Category.assoc, tr_tr_assoc, tr_tr]
    rw [wE_tr_wE_assoc, capVal_cons' hK c β a w _ (by simp [bar, Generator.cod]), wE_comp_tr]
    simp only [Category.assoc, tr_tr]

theorem capWProp_of (hL : LayProp.{w} C) (hK : AppendAssocProp.{w} C) : CapWProp.{w} C := by
  intro S c β w p q x y hx hy
  rw [evalPath_capW hL hK c β w p q x y hx hy]
  simp only [wE, capVal0, capVal, tr, Category.assoc]
  rfl

end CategoryTheory.PivotalIsotopy
