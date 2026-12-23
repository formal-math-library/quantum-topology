import Canon.Lemmas.CategoryTheory.Monoidal.LevelTensorator

/-!
# Tensorators changed by automorphisms of the functor

Automorphisms `θ a b` of the functor change tensorators that depend on levels into others.  If `θ`
absorbs the products with the unit the result does not depend on the levels.

## Main definitions

* `CategoryTheory.LevelTensorator.twist`

## Main results

* `CategoryTheory.LevelTensorator.exists_twist_eq`
-/

namespace CategoryTheory.LevelTensorator

open MonoidalCategory

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {F : C ⥤ D} (T : LevelTensorator F)

section Twist

variable (θ : ℕ → ℕ → (F ≅ F))

/-- The isomorphisms at three levels, changed by automorphisms of the functor. -/
def twist (A B : C) (a b c : ℕ) : F.obj (A ⊗ B) ≅ F.obj A ⊗ F.obj B :=
  (θ a c).symm.app _ ≪≫ T.iso A B a b c ≪≫ ((θ b c).app A ⊗ᵢ (θ a b).app B)

theorem exists_twist_natural (A A' B B' : C) : ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
    ∀ (f : A ⟶ A') (g : B ⟶ B'),
      F.map (f ⊗ₘ g) ≫ (T.twist θ A' B' a b c).hom =
        (T.twist θ A B a b c).hom ≫ (F.map f ⊗ₘ F.map g) := by
  obtain ⟨n, h⟩ := T.exists_natural A A' B B'
  refine ⟨n, fun a b c hb hc f g => ?_⟩
  simp [twist, reassoc_of% h a b c hb hc f g, tensorHom_comp_tensorHom]

theorem exists_twist_associator (A B X : C) : ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
    F.map (α_ A B X).hom ≫ (T.twist θ A (B ⊗ X) a c d).hom ≫
        F.obj A ◁ (T.twist θ B X a b c).hom =
      (T.twist θ (A ⊗ B) X a b d).hom ≫ (T.twist θ A B b c d).hom ▷ F.obj X ≫
        (α_ _ _ _).hom := by
  obtain ⟨n, h⟩ := T.exists_associator A B X
  refine ⟨n, fun a b c d hb hc hd => ?_⟩
  have h₁ : ((θ c d).hom.app A ⊗ₘ (θ a c).hom.app (B ⊗ X)) ≫ F.obj A ◁ (T.twist θ B X a b c).hom =
      F.obj A ◁ (T.iso B X a b c).hom ≫
        ((θ c d).hom.app A ⊗ₘ ((θ b c).hom.app B ⊗ₘ (θ a b).hom.app X)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp [twist]
  have h₂ : ((θ b d).hom.app (A ⊗ B) ⊗ₘ (θ a b).hom.app X) ≫
      (T.twist θ A B b c d).hom ▷ F.obj X = (T.iso A B b c d).hom ▷ F.obj X ≫
        (((θ c d).hom.app A ⊗ₘ (θ b c).hom.app B) ⊗ₘ (θ a b).hom.app X) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp [twist]
  have t₁ : (T.twist θ A (B ⊗ X) a c d).hom = (θ a d).inv.app _ ≫ (T.iso A (B ⊗ X) a c d).hom ≫
      ((θ c d).hom.app A ⊗ₘ (θ a c).hom.app (B ⊗ X)) := by simp [twist]
  have t₂ : (T.twist θ (A ⊗ B) X a b d).hom = (θ a d).inv.app _ ≫ (T.iso (A ⊗ B) X a b d).hom ≫
      ((θ b d).hom.app (A ⊗ B) ⊗ₘ (θ a b).hom.app X) := by simp [twist]
  rw [t₁, t₂]
  simp only [Category.assoc]
  rw [h₁, reassoc_of% h₂, associator_naturality, NatTrans.naturality_assoc,
    reassoc_of% h a b c d hb hc hd]

end Twist

section Constant

variable (u : F.obj (𝟙_ C) ≅ 𝟙_ D) {θ : ℕ → ℕ → (F ≅ F)} {k : Type w} [Semiring k] [Preadditive D]
  [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] {v : ℕ → ℕ → k}
  (hl : ∀ X : C, ∃ n, ∀ a b c, n ≤ a → a + n ≤ b → b + n ≤ c →
    (θ a c).hom.app X = v b c • ((T.left u X a b c).hom ≫ (θ a b).hom.app X))
  (hr : ∀ X : C, ∃ n, ∀ a b c, n ≤ a → a + n ≤ b → b + n ≤ c →
    (θ a c).hom.app X = v a b • ((T.right u X a b c).hom ≫ (θ b c).hom.app X))

include hl hr in
theorem exists_twist_middle (A X : C) : ∃ n, ∀ a b c d, n ≤ a → a + n ≤ b → b + n ≤ c → c + n ≤ d →
    T.twist θ A X a c d = T.twist θ A X a b d := by
  obtain ⟨n₁, h₁⟩ := T.exists_iso_left u A X
  obtain ⟨n₂, h₂⟩ := hl X
  obtain ⟨n₃, h₃⟩ := hr A
  refine ⟨n₁ + n₂ + n₃, fun a b c d ha hb hc hd => Iso.ext ?_⟩
  have e₁ := h₁ a b c d (by omega) (by omega) (by omega)
  have e₂ := h₂ a b c (by omega) (by omega) (by omega)
  have e₃ := h₃ b c d (by omega) (by omega) (by omega)
  simp only [twist, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom]
  congr 1
  rw [e₂, e₃, tensorHom_def, tensorHom_def]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    Linear.smul_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, reassoc_of% e₁]

include hl in
theorem exists_twist_upper (A X : C) : ∃ n, ∀ a b c d, n ≤ a → a + n ≤ b → b + n ≤ c → c + n ≤ d →
    T.twist θ A X a b c = T.twist θ A X a b d := by
  obtain ⟨n₁, h₁⟩ := T.exists_left_iso u A X
  obtain ⟨n₂, h₂⟩ := hl A
  obtain ⟨n₃, h₃⟩ := hl (A ⊗ X)
  refine ⟨n₁ + n₂ + n₃, fun a b c d ha hb hc hd => Iso.ext ?_⟩
  have e₁ := h₁ a b c d (by omega) (by omega) (by omega)
  have e₂ := h₂ b c d (by omega) (by omega) (by omega)
  have e₃ := h₃ a c d (by omega) (by omega) (by omega)
  rw [← cancel_epi ((θ a d).hom.app (A ⊗ X))]
  simp only [twist, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom,
    Iso.hom_inv_id_app_assoc]
  rw [e₂, e₃, tensorHom_def, tensorHom_def]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp,
    comp_whiskerRight, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% e₁]

include hr in
theorem exists_twist_lower (A X : C) : ∃ n, ∀ a b c d, n ≤ a → a + n ≤ b → b + n ≤ c → c + n ≤ d →
    T.twist θ A X b c d = T.twist θ A X a c d := by
  obtain ⟨n₁, h₁⟩ := T.exists_iso_right u A X
  obtain ⟨n₂, h₂⟩ := hr X
  obtain ⟨n₃, h₃⟩ := hr (A ⊗ X)
  refine ⟨n₁ + n₂ + n₃, fun a b c d ha hb hc hd => Iso.ext ?_⟩
  have e₁ := h₁ a b c d (by omega) (by omega) (by omega)
  have e₂ := h₂ a b c (by omega) (by omega) (by omega)
  have e₃ := h₃ a b d (by omega) (by omega) (by omega)
  rw [← cancel_epi ((θ a d).hom.app (A ⊗ X))]
  simp only [twist, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom,
    Iso.hom_inv_id_app_assoc]
  rw [e₂, e₃, tensorHom_def', tensorHom_def']
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% e₁]

include hl hr in
/-- The changed isomorphisms do not depend on the levels. -/
theorem exists_twist_eq (A X : C) : ∃ i : F.obj (A ⊗ X) ≅ F.obj A ⊗ F.obj X, ∃ n, ∀ a b c,
    n ≤ a → a + n ≤ b → b + n ≤ c → T.twist θ A X a b c = i := by
  obtain ⟨n₁, h₁⟩ := T.exists_twist_middle u hl hr A X
  obtain ⟨n₂, h₂⟩ := T.exists_twist_upper u hl A X
  obtain ⟨n₃, h₃⟩ := T.exists_twist_lower u hr A X
  let n := n₁ + n₂ + n₃
  have key : ∀ a b c m, n ≤ a → a + n ≤ b → b + n ≤ c → c + n ≤ m →
      T.twist θ A X a b c = T.twist θ A X m (2 * m) (3 * m) := fun a b c m ha hb hc hm =>
    (h₂ a b c (3 * m) (by omega) (by omega) (by omega) (by omega)).trans
      ((h₁ a b (2 * m) (3 * m) (by omega) (by omega) (by omega) (by omega)).symm.trans
        (h₃ a m (2 * m) (3 * m) (by omega) (by omega) (by omega) (by omega)).symm)
  refine ⟨T.twist θ A X n (2 * n) (3 * n), n, fun a b c ha hb hc => ?_⟩
  rw [key a b c (c + 4 * n) ha hb hc (by omega),
    key n (2 * n) (3 * n) (c + 4 * n) le_rfl (by omega) (by omega) (by omega)]

end Constant

end CategoryTheory.LevelTensorator
