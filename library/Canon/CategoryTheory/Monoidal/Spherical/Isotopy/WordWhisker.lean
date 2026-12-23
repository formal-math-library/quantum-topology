import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Props

noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

variable {X : Type w} (c : X → C)

/-- The transport `wordObj c l ⟶ wordObj c l'` along a word equality `l = l'`. -/
def tr {l l' : List (X × ZMod 2)} (h : l = l') : wordObj c l ⟶ wordObj c l' :=
  eqToHom (congrArg (wordObj c) h)

/-- `f` whiskered by `p` below (through `wordObjAppendIso`). -/
def Lw (p : List (X × ZMod 2)) {u u' : List (X × ZMod 2)} (f : wordObj c u ⟶ wordObj c u') :
    wordObj c (p ++ u) ⟶ wordObj c (p ++ u') :=
  (wordObjAppendIso c p u).hom ≫ wordObj c p ◁ f ≫ (wordObjAppendIso c p u').inv

/-- `f` whiskered by `q` above (through `wordObjAppendIso`). -/
def Rw (q : List (X × ZMod 2)) {u u' : List (X × ZMod 2)} (f : wordObj c u ⟶ wordObj c u') :
    wordObj c (u ++ q) ⟶ wordObj c (u' ++ q) :=
  (wordObjAppendIso c u q).hom ≫ f ▷ wordObj c q ≫ (wordObjAppendIso c u' q).inv

/-- `f` whiskered by `p` below and `q` above, through `wIso`. -/
def wE (p q : List (X × ZMod 2)) {u u' : List (X × ZMod 2)} (f : wordObj c u ⟶ wordObj c u') :
    wordObj c (p ++ u ++ q) ⟶ wordObj c (p ++ u' ++ q) :=
  (wIso c p u q).hom ≫ (wordObj c p ◁ f) ▷ wordObj c q ≫ (wIso c p u' q).inv

variable {c}

omit [PivotalCategory C]

/-- A transport along `l = l` is the identity. -/
@[simp] theorem tr_self {l : List (X × ZMod 2)} (h : l = l) : tr c h = 𝟙 _ := rfl

/-- Transports compose. -/
@[reassoc (attr := simp)]
theorem tr_tr {l l' l'' : List (X × ZMod 2)} (h : l = l') (h' : l' = l'') :
    tr c h ≫ tr c h' = tr c (h.trans h') := by
  subst h h'; simp only [tr, eqToHom_refl, Category.comp_id]

/-- Whiskering below is functorial. -/
@[reassoc (attr := simp)]
theorem Lw_comp (p : List (X × ZMod 2)) {u u' u'' : List (X × ZMod 2)}
    (f : wordObj c u ⟶ wordObj c u') (g : wordObj c u' ⟶ wordObj c u'') :
    Lw c p f ≫ Lw c p g = Lw c p (f ≫ g) := by
  simp only [Lw, Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]

/-- Whiskering above is functorial. -/
@[reassoc (attr := simp)]
theorem Rw_comp (q : List (X × ZMod 2)) {u u' u'' : List (X × ZMod 2)}
    (f : wordObj c u ⟶ wordObj c u') (g : wordObj c u' ⟶ wordObj c u'') :
    Rw c q f ≫ Rw c q g = Rw c q (f ≫ g) := by
  simp only [Rw, Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.comp_whiskerRight]

/-- Whiskering on both sides is functorial. -/
@[reassoc (attr := simp)]
theorem wE_comp (p q : List (X × ZMod 2)) {u u' u'' : List (X × ZMod 2)}
    (f : wordObj c u ⟶ wordObj c u') (g : wordObj c u' ⟶ wordObj c u'') :
    wE c p q f ≫ wE c p q g = wE c p q (f ≫ g) := by
  simp only [wE, Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight]

/-- Whiskering below commutes with transports. -/
theorem Lw_tr (p : List (X × ZMod 2)) {u u' : List (X × ZMod 2)} (h : u = u') :
    Lw c p (tr c h) = tr c (congrArg (p ++ ·) h) := by
  subst h; simp only [Lw, tr, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id]

/-- Whiskering above commutes with transports. -/
theorem Rw_tr (q : List (X × ZMod 2)) {u u' : List (X × ZMod 2)} (h : u = u') :
    Rw c q (tr c h) = tr c (congrArg (· ++ q) h) := by
  subst h; simp only [Rw, tr, eqToHom_refl, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Iso.hom_inv_id]

/-- Whiskering on both sides commutes with transports. -/
theorem wE_tr (p q : List (X × ZMod 2)) {u u' : List (X × ZMod 2)} (h : u = u') :
    wE c p q (tr c h) = tr c (congrArg (p ++ · ++ q) h) := by
  subst h; simp only [wE, tr, eqToHom_refl, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.hom_inv_id]

/-- `wE` is whiskering below, inside whiskering above. -/
theorem wE_eq_Rw_Lw (p q : List (X × ZMod 2)) {u u' : List (X × ZMod 2)}
    (f : wordObj c u ⟶ wordObj c u') : wE c p q f = Rw c q (Lw c p f) := by
  simp only [wE, Rw, Lw, wIso, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc, MonoidalCategory.comp_whiskerRight]

variable (C) in
/-- K in the form used here: `wIso` through the split at `l₁` first. -/
theorem wIso_hom_of (hK : AppendAssocProp.{w} C) (c : X → C) (l₁ l₂ l₃ : List (X × ZMod 2)) :
    (wIso c l₁ l₂ l₃).hom = tr c (List.append_assoc l₁ l₂ l₃) ≫
      (wordObjAppendIso c l₁ (l₂ ++ l₃)).hom ≫ wordObj c l₁ ◁ (wordObjAppendIso c l₂ l₃).hom ≫
        (α_ _ _ _).inv := by
  have e : (wIso c l₁ l₂ l₃).hom = ((wordObjAppendIso c (l₁ ++ l₂) l₃).hom ≫
      (wordObjAppendIso c l₁ l₂).hom ▷ _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by
    simp only [wIso, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [e, hK X c l₁ l₂ l₃]
  simp only [tr, Category.assoc]

end CategoryTheory.PivotalIsotopy
