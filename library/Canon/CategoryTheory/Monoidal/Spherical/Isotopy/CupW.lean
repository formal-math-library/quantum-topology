import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.CapW


noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

def cupVal {S : AutonomousSignature.{w}} (c : S.Obj → C) (w : Word S) :
    wordObj c (w ++ bar w) ⟶ 𝟙_ C :=
  (wordObjAppendIso c w (bar w)).hom ≫ (wordPairing c w).evaluation'

def cupVal0 {S : AutonomousSignature.{w}} (c : S.Obj → C) (w : Word S) :
    wordObj c (w ++ bar w) ⟶ wordObj c [] :=
  cupVal c w

theorem wordPairing_cons_evaluation {S : AutonomousSignature.{w}} (c : S.Obj → C)
    (a : S.Obj × ZMod 2) (w : Word S) :
    (wordPairing c (a :: w)).evaluation' =
      wordObj c (a :: w) ◁ (tr c (by simp [bar] : bar (a :: w) = bar w ++ [(a.1, a.2 + 1)]) ≫
        (wordObjAppendIso c (bar w) [(a.1, a.2 + 1)]).hom ≫
        wordObj c (bar w) ◁ (ρ_ (wireObj (c a.1) (a.2 + 1))).hom) ≫
      (letI := wordPairing c w; letI := wirePairing (c a.1) a.2
        𝟙 ((wireObj (c a.1) a.2 ⊗ wordObj c w) ⊗ (wordObj c (bar w) ⊗ wireObj (c a.1) (a.2 + 1)))
          ⊗≫ wireObj (c a.1) a.2 ◁ (ε_ (wordObj c (bar w)) (wordObj c w) ▷
            wireObj (c a.1) (a.2 + 1)) ⊗≫
          ε_ (wireObj (c a.1) (a.2 + 1)) (wireObj (c a.1) a.2)) := by
  rw [wordPairing.eq_2]
  rfl

omit [PivotalCategory C] in
@[reassoc]
theorem appendIso_hom_whiskerLeft_tr {X : Type w} {c : X → C} (l₁ : List (X × ZMod 2))
    {l₂ l₂' : List (X × ZMod 2)} (h : l₂ = l₂') :
    (wordObjAppendIso c l₁ l₂).hom ≫ wordObj c l₁ ◁ tr c h =
      tr c (congrArg (l₁ ++ ·) h) ≫ (wordObjAppendIso c l₁ l₂').hom := by
  subst h; simp only [tr, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    Category.id_comp]

omit [PivotalCategory C] in
@[reassoc]
theorem appendIso_hom_whiskerLeft_appendIso_hom {X : Type w} {c : X → C}
    (hK : AppendAssocProp.{w} C) (l₁ l₂ l₃ : List (X × ZMod 2)) :
    (wordObjAppendIso c l₁ (l₂ ++ l₃)).hom ≫ wordObj c l₁ ◁ (wordObjAppendIso c l₂ l₃).hom =
      tr c (List.append_assoc l₁ l₂ l₃).symm ≫ (wordObjAppendIso c (l₁ ++ l₂) l₃).hom ≫
        (wordObjAppendIso c l₁ l₂).hom ▷ _ ≫ (α_ _ _ _).hom := by
  rw [hK X c l₁ l₂ l₃]
  simp only [tr, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

omit [PivotalCategory C] in
theorem wireObj_whiskerLeft_tr {X : Type w} {c : X → C} (b : X × ZMod 2)
    {l l' : List (X × ZMod 2)} (h : l = l') :
    wireObj (c b.1) b.2 ◁ tr c h = tr c (l := b :: l) (l' := b :: l') (congrArg (b :: ·) h) := by
  subst h; simp only [tr, eqToHom_refl, MonoidalCategory.whiskerLeft_id]; rfl

theorem cupVal_cons (hK : AppendAssocProp.{w} C) {S : AutonomousSignature.{w}}
    (c : S.Obj → C) (a : S.Obj × ZMod 2) (w : Word S) :
    wE c [a] [(a.1, a.2 + 1)] (u := w ++ bar w) (u' := []) (cupVal0 c w) ≫
        tr c (l' := [a, (a.1, a.2 + 1)]) rfl ≫
        (wireObj (c a.1) a.2 ◁ (ρ_ _).hom ≫ (wirePairing (c a.1) a.2).evaluation' :
          wordObj c [a, (a.1, a.2 + 1)] ⟶ wordObj c []) =
      tr c (by simp [bar]) ≫ cupVal0 c (a :: w) := by
  rw [wE_eq_Rw_Lw, cupVal0, cupVal0, cupVal, cupVal, wordPairing_cons_evaluation]
  have hb : bar (a :: w) = bar w ++ [(a.1, a.2 + 1)] := by simp [bar]
  have eTK : (wordObjAppendIso c w (bar (a :: w))).hom ≫ wordObj c w ◁ (tr c hb ≫
      (wordObjAppendIso c (bar w) [(a.1, a.2 + 1)]).hom ≫
        wordObj c (bar w) ◁ (ρ_ (wireObj (c a.1) (a.2 + 1))).hom) =
      tr c (congrArg (w ++ ·) hb) ≫ tr c (List.append_assoc _ _ _).symm ≫
        (wordObjAppendIso c (w ++ bar w) [(a.1, a.2 + 1)]).hom ≫
        (wordObjAppendIso c w (bar w)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        wordObj c w ◁ wordObj c (bar w) ◁ (ρ_ (wireObj (c a.1) (a.2 + 1))).hom := by
    rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% (appendIso_hom_whiskerLeft_tr (c := c) w hb),
      MonoidalCategory.whiskerLeft_comp,
      reassoc_of% (appendIso_hom_whiskerLeft_appendIso_hom (c := c) hK w (bar w) [(a.1, a.2 + 1)])]
  dsimp only [Rw, Lw, List.cons_append, List.nil_append, wordObjAppendIso, Iso.trans, Iso.symm,
    whiskerLeftIso, wordObj] at eTK ⊢
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.tensor_whiskerLeft, Iso.inv_hom_id_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp]
  simp only [eTK]
  simp only [tr_tr_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [wireObj_whiskerLeft_tr, tr_self]
  erw [tr_tr_assoc, tr_self, Category.id_comp]
  dsimp only [wordObj]
  monoidal

theorem evalPath_lay_cup (hL : LayProp.{w} C) {S : AutonomousSignature.{w}} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (x y : B S) (p : Word S) (a : S.Obj × ZMod 2) (q : Word S)
    (hx : x.word = p ++ (Generator.cup a.1 a.2).dom pivotalLabels ++ q)
    (hy : y.word = p ++ (Generator.cup a.1 a.2).cod pivotalLabels ++ q) :
    evalPath c β (lay x y p (.cup a.1 a.2) q hx hy) =
      tr c (l' := p ++ [a, (a.1, a.2 + 1)] ++ q) hx ≫
        wE c p q (u := [a, (a.1, a.2 + 1)]) (u' := [])
          (wireObj (c a.1) a.2 ◁ (ρ_ _).hom ≫ (wirePairing (c a.1) a.2).evaluation') ≫
        tr c (l := p ++ [] ++ q) hy.symm :=
  evalPath_lay hL c β x y p _ q hx hy

omit [PivotalCategory C] in
theorem wE_append_cons {X : Type w} {c : X → C} (hK : AppendAssocProp.{w} C)
    (p m : List (X × ZMod 2)) (x : X × ZMod 2) (q : List (X × ZMod 2))
    {u u' : List (X × ZMod 2)} (g : wordObj c u ⟶ wordObj c u') :
    wE c (p ++ m) (x :: q) g =
      tr c (by simp only [List.append_assoc, List.cons_append, List.nil_append]) ≫
        wE c p q (wE c m [x] g) ≫
        tr c (by simp only [List.append_assoc, List.cons_append, List.nil_append]) :=
  wE_append hK p m [x] q g

omit [PivotalCategory C] in
theorem wE_tr_comp {X : Type w} {c : X → C} (p q : List (X × ZMod 2))
    {u₀ u v : List (X × ZMod 2)} (h : u₀ = u) (f : wordObj c u ⟶ wordObj c v) :
    wE c p q (tr c h ≫ f) = tr c (congrArg (p ++ · ++ q) h) ≫ wE c p q f := by
  subst h; simp only [tr_self, Category.id_comp]

theorem evalPath_cupW (hL : LayProp.{w} C) (hK : AppendAssocProp.{w} C)
    {S : AutonomousSignature.{w}} (c : S.Obj → C)
    (β : ∀ h : S.Hom, wordObj c (S.dom h).pivotalLabels ⟶ wordObj c (S.cod h).pivotalLabels)
    (w : Word S) : ∀ (p q : Word S) (x y : B S) (hx : x.word = p ++ w ++ bar w ++ q)
      (hy : y.word = p ++ q),
      evalPath c β (cupW w p q x y hx hy) =
        tr c (by simp [hx] : x.word = p ++ (w ++ bar w) ++ q) ≫
          wE c p q (u' := []) (cupVal0 c w) ≫
          tr c (by simp [hy] : p ++ [] ++ q = y.word) := by
  induction w with
  | nil =>
    intro p q x y hx hy
    have e : wE c p q (u := [] ++ bar []) (u' := []) (cupVal0 c []) =
        tr c (l := p ++ ([] ++ bar []) ++ q) (l' := p ++ [] ++ q) (by simp [bar]) := by
      change (wIso c p [] q).hom ≫
          (wordObj c p ◁ ((λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom)) ▷ wordObj c q ≫
          (wIso c p [] q).inv = 𝟙 _
      rw [unitors_inv_equal, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        MonoidalCategory.id_whiskerRight]
      exact Eq.trans (congrArg _ (Category.id_comp _)) (Iso.hom_inv_id _)
    rw [cupW, evalPath_nilOf, e]
    simp only [tr_tr]
  | cons a w ih =>
    intro p q x y hx hy
    rw [cupW, evalPath_comp', ih, evalPath_lay_cup hL, wE_append_cons hK]
    simp only [Category.assoc, tr_tr_assoc, tr_tr]
    erw [tr_tr_assoc]
    rw [wE_tr_wE_assoc, cupVal_cons hK c a w, wE_tr_comp]
    simp only [Category.assoc, tr_tr_assoc]

theorem cupWProp_of (hL : LayProp.{w} C) (hK : AppendAssocProp.{w} C) : CupWProp.{w} C := by
  intro S c β w p q x y hx hy
  rw [evalPath_cupW hL hK c β w p q x y hx hy]
  simp only [wE, cupVal0, cupVal, tr, Category.assoc]
  rfl

end CategoryTheory.PivotalIsotopy
