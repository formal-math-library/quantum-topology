import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.WordWhisker

noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

variable {X : Type w} {c : X → C}

omit [PivotalCategory C] in
/-- Conjugating by transports commutes with `Lw`. -/
theorem Lw_conj (p : List (X × ZMod 2)) {u₁ u u' u₂ : List (X × ZMod 2)} (h : u₁ = u)
    (f : wordObj c u ⟶ wordObj c u') (h' : u' = u₂) :
    Lw c p (tr c h ≫ f ≫ tr c h') =
      tr c (congrArg (p ++ ·) h) ≫ Lw c p f ≫ tr c (congrArg (p ++ ·) h') := by
  subst h h'; simp only [tr, eqToHom_refl, Category.id_comp, Category.comp_id]

omit [PivotalCategory C] in
/-- Conjugating by transports commutes with `Rw`. -/
theorem Rw_conj (q : List (X × ZMod 2)) {u₁ u u' u₂ : List (X × ZMod 2)} (h : u₁ = u)
    (f : wordObj c u ⟶ wordObj c u') (h' : u' = u₂) :
    Rw c q (tr c h ≫ f ≫ tr c h') =
      tr c (congrArg (· ++ q) h) ≫ Rw c q f ≫ tr c (congrArg (· ++ q) h') := by
  subst h h'; simp only [tr, eqToHom_refl, Category.id_comp, Category.comp_id]

omit [PivotalCategory C] in
/-- Conjugating by transports commutes with `wE`. -/
theorem wE_conj (p q : List (X × ZMod 2)) {u₁ u u' u₂ : List (X × ZMod 2)} (h : u₁ = u)
    (f : wordObj c u ⟶ wordObj c u') (h' : u' = u₂) :
    wE c p q (tr c h ≫ f ≫ tr c h') =
      tr c (congrArg (p ++ · ++ q) h) ≫ wE c p q f ≫ tr c (congrArg (p ++ · ++ q) h') := by
  subst h h'; simp only [tr, eqToHom_refl, Category.id_comp, Category.comp_id]

variable (hK : AppendAssocProp.{w} C)
include hK

omit [PivotalCategory C]

/-- K, for the inverse of `wIso`. -/
theorem wIso_inv_of (l₁ l₂ l₃ : List (X × ZMod 2)) :
    (wIso c l₁ l₂ l₃).inv = (α_ _ _ _).hom ≫ wordObj c l₁ ◁ (wordObjAppendIso c l₂ l₃).inv ≫
      (wordObjAppendIso c l₁ (l₂ ++ l₃)).inv ≫ tr c (List.append_assoc l₁ l₂ l₃).symm := by
  rw [← cancel_epi (wIso c l₁ l₂ l₃).hom, Iso.hom_inv_id, wIso_hom_of C hK]
  simp only [tr, Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
    eqToHom_trans, eqToHom_refl]

/-- A: `wE` is `Lw` of `Rw`, up to transports. -/
theorem wE_eq_Lw_Rw (p q : List (X × ZMod 2)) {u u' : List (X × ZMod 2)}
    (f : wordObj c u ⟶ wordObj c u') :
    wE c p q f = tr c (List.append_assoc p u q) ≫ Lw c p (Rw c q f) ≫
      tr c (List.append_assoc p u' q).symm := by
  simp only [wE, wIso_hom_of C hK, wIso_inv_of hK, Lw, Rw, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whisker_assoc, Iso.inv_hom_id_assoc]

/-- A, read backwards. -/
theorem Lw_Rw_eq (p q : List (X × ZMod 2)) {u u' : List (X × ZMod 2)}
    (f : wordObj c u ⟶ wordObj c u') :
    Lw c p (Rw c q f) = tr c (List.append_assoc p u q).symm ≫ wE c p q f ≫
      tr c (List.append_assoc p u' q) := by
  rw [wE_eq_Lw_Rw hK]
  simp only [tr_tr_assoc, tr_self, Category.id_comp, Category.assoc, tr_tr, Category.comp_id]

/-- B: whiskering below by `p ++ m` is whiskering by `m`, then by `p`. -/
theorem Lw_append (p m : List (X × ZMod 2)) {u u' : List (X × ZMod 2)}
    (f : wordObj c u ⟶ wordObj c u') :
    Lw c (p ++ m) f = tr c (List.append_assoc p m u) ≫ Lw c p (Lw c m f) ≫
      tr c (List.append_assoc p m u').symm := by
  have e₁ : (wordObjAppendIso c (p ++ m) u).hom =
      (wIso c p m u).hom ≫ (wordObjAppendIso c p m).inv ▷ _ := by
    simp only [wIso, Iso.trans_hom, whiskerRightIso_hom, Category.assoc,
      ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight,
      Category.comp_id]
  have e₂ : (wordObjAppendIso c (p ++ m) u').inv =
      (wordObjAppendIso c p m).hom ▷ _ ≫ (wIso c p m u').inv := by
    simp only [wIso, Iso.trans_inv, whiskerRightIso_inv, ← MonoidalCategory.comp_whiskerRight_assoc,
      Iso.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  simp only [Lw, e₁, e₂, Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  simp only [wIso_hom_of C hK, wIso_inv_of hK, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.tensor_whiskerLeft, Iso.inv_hom_id_assoc]

/-- C: whiskering above by `n ++ q` is whiskering by `n`, then by `q`. -/
theorem Rw_append (n q : List (X × ZMod 2)) {u u' : List (X × ZMod 2)}
    (f : wordObj c u ⟶ wordObj c u') :
    Rw c (n ++ q) f = tr c (List.append_assoc u n q).symm ≫ Rw c q (Rw c n f) ≫
      tr c (List.append_assoc u' n q) := by
  have e₁ : (wordObjAppendIso c u (n ++ q)).hom = tr c (List.append_assoc u n q).symm ≫
      (wIso c u n q).hom ≫ (α_ _ _ _).hom ≫ _ ◁ (wordObjAppendIso c n q).inv := by
    simp only [wIso_hom_of C hK, tr_tr_assoc, tr_self, Category.id_comp, Category.assoc,
      Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have e₂ : (wordObjAppendIso c u' (n ++ q)).inv = _ ◁ (wordObjAppendIso c n q).hom ≫
      (α_ _ _ _).inv ≫ (wIso c u' n q).inv ≫ tr c (List.append_assoc u' n q) := by
    simp only [wIso_inv_of hK, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, tr_tr, tr_self, Category.comp_id]
  simp only [Rw, e₁, e₂, Category.assoc]
  rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  simp only [wIso, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Category.assoc, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerRight_tensor,
    Iso.hom_inv_id_assoc]

/-- Re-splitting: whiskering by `p ++ m` below and `n ++ q` above is whiskering by `m`, `n`,
then by `p`, `q`. -/
theorem wE_append (p m n q : List (X × ZMod 2)) {u u' : List (X × ZMod 2)}
    (g : wordObj c u ⟶ wordObj c u') :
    wE c (p ++ m) (n ++ q) g =
      tr c (by simp only [List.append_assoc]) ≫ wE c p q (wE c m n g) ≫
        tr c (by simp only [List.append_assoc]) := by
  rw [wE_eq_Lw_Rw hK, Lw_append hK, Lw_Rw_eq hK m (n ++ q), wE_eq_Rw_Lw m (n ++ q),
    Rw_append hK n q, ← wE_eq_Rw_Lw m n]
  simp only [Category.assoc, tr_tr_assoc, tr_tr]
  rw [Lw_conj, Lw_Rw_eq hK]
  simp only [Category.assoc, tr_tr_assoc, tr_tr]

end CategoryTheory.PivotalIsotopy
