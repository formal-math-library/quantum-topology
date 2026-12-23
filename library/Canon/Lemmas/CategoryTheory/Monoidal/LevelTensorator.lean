import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Tensorators that depend on levels

Let `F` be a functor between monoidal categories with isomorphisms `F (A ⊗ B) ≅ F A ⊗ F B` that
depend on three levels `a ≤ b ≤ c`, such that for levels far apart they are natural and compatible
with the associators: those at `(a, c, d)` and `(a, b, c)` correspond to those at `(a, b, d)` and
`(b, c, d)`.  The products with the unit give automorphisms of `F X`, by which the levels of the
isomorphisms can be changed.

## Main definitions

* `CategoryTheory.LevelTensorator`
* `CategoryTheory.LevelTensorator.left`, `CategoryTheory.LevelTensorator.right`

## Main results

* `CategoryTheory.LevelTensorator.exists_iso_left`,
  `CategoryTheory.LevelTensorator.exists_left_iso`,
  `CategoryTheory.LevelTensorator.exists_iso_right`: change of the levels.
-/

namespace CategoryTheory

open MonoidalCategory

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

/-- Isomorphisms `F (A ⊗ B) ≅ F A ⊗ F B` that depend on three levels and, for levels far apart, are
natural and compatible with the associators. -/
structure LevelTensorator (F : C ⥤ D) where
  /-- The isomorphisms. -/
  iso (A B : C) (a b c : ℕ) : F.obj (A ⊗ B) ≅ F.obj A ⊗ F.obj B
  exists_natural (A A' B B' : C) : ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
    ∀ (f : A ⟶ A') (g : B ⟶ B'),
      F.map (f ⊗ₘ g) ≫ (iso A' B' a b c).hom = (iso A B a b c).hom ≫ (F.map f ⊗ₘ F.map g)
  exists_associator (A B X : C) : ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
    F.map (α_ A B X).hom ≫ (iso A (B ⊗ X) a c d).hom ≫ F.obj A ◁ (iso B X a b c).hom =
      (iso (A ⊗ B) X a b d).hom ≫ (iso A B b c d).hom ▷ F.obj X ≫ (α_ _ _ _).hom

namespace LevelTensorator

variable {F : C ⥤ D} (T : LevelTensorator F) (u : F.obj (𝟙_ C) ≅ 𝟙_ D)

/-- The automorphism given by the product with the unit on the left. -/
def left (X : C) (a b c : ℕ) : F.obj X ≅ F.obj X :=
  F.mapIso (λ_ X).symm ≪≫ T.iso (𝟙_ C) X a b c ≪≫ whiskerRightIso u _ ≪≫ λ_ _

/-- The automorphism given by the product with the unit on the right. -/
def right (X : C) (a b c : ℕ) : F.obj X ≅ F.obj X :=
  F.mapIso (ρ_ X).symm ≪≫ T.iso X (𝟙_ C) a b c ≪≫ whiskerLeftIso _ u ≪≫ ρ_ _

@[reassoc]
theorem map_leftUnitor_left (X : C) (a b c : ℕ) : F.map (λ_ X).hom ≫ (T.left u X a b c).hom =
    (T.iso (𝟙_ C) X a b c).hom ≫ u.hom ▷ _ ≫ (λ_ _).hom := by
  simp [left, ← F.map_comp_assoc]

@[reassoc]
theorem map_rightUnitor_right (X : C) (a b c : ℕ) : F.map (ρ_ X).hom ≫ (T.right u X a b c).hom =
    (T.iso X (𝟙_ C) a b c).hom ≫ _ ◁ u.hom ≫ (ρ_ _).hom := by
  simp [right, ← F.map_comp_assoc]

/-- On the unit the two automorphisms agree. -/
theorem left_unit (a b c : ℕ) : T.left u (𝟙_ C) a b c = T.right u (𝟙_ C) a b c := by
  ext
  have h : u.hom ▷ F.obj (𝟙_ C) ≫ (λ_ (F.obj (𝟙_ C))).hom =
      F.obj (𝟙_ C) ◁ u.hom ≫ (ρ_ (F.obj (𝟙_ C))).hom := by
    rw [← cancel_mono u.hom, Category.assoc, Category.assoc, ← leftUnitor_naturality,
      ← rightUnitor_naturality, whisker_exchange_assoc, unitors_equal]
  simp [left, right, h, unitors_inv_equal]

theorem exists_left_natural (X Y : C) : ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → ∀ f : X ⟶ Y,
    F.map f ≫ (T.left u Y a b c).hom = (T.left u X a b c).hom ≫ F.map f := by
  obtain ⟨n, h⟩ := T.exists_natural (𝟙_ C) (𝟙_ C) X Y
  refine ⟨n, fun a b c hb hc f => ?_⟩
  have h₁ := h a b c hb hc (𝟙 _) f
  rw [← cancel_epi (F.map (λ_ X).hom), ← F.map_comp_assoc, ← leftUnitor_naturality,
    map_leftUnitor_left_assoc, F.map_comp_assoc, map_leftUnitor_left]
  simp only [id_tensorHom, F.map_id] at h₁
  rw [reassoc_of% h₁]
  simp [whisker_exchange_assoc]

theorem exists_right_natural (X Y : C) : ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → ∀ f : X ⟶ Y,
    F.map f ≫ (T.right u Y a b c).hom = (T.right u X a b c).hom ≫ F.map f := by
  obtain ⟨n, h⟩ := T.exists_natural X Y (𝟙_ C) (𝟙_ C)
  refine ⟨n, fun a b c hb hc f => ?_⟩
  have h₁ := h a b c hb hc f (𝟙 _)
  rw [← cancel_epi (F.map (ρ_ X).hom), ← F.map_comp_assoc, ← rightUnitor_naturality,
    map_rightUnitor_right_assoc, F.map_comp_assoc, map_rightUnitor_right]
  simp only [tensorHom_id, F.map_id] at h₁
  rw [reassoc_of% h₁]
  simp [← whisker_exchange_assoc]

/-- Change of the middle level. -/
theorem exists_iso_left (A X : C) : ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
    (T.iso A X a c d).hom ≫ F.obj A ◁ (T.left u X a b c).hom =
      (T.iso A X a b d).hom ≫ (T.right u A b c d).hom ▷ F.obj X := by
  obtain ⟨n₁, h₁⟩ := T.exists_associator A (𝟙_ C) X
  obtain ⟨n₂, h₂⟩ := T.exists_natural A A (𝟙_ C ⊗ X) X
  obtain ⟨n₃, h₃⟩ := T.exists_natural (A ⊗ 𝟙_ C) A X X
  refine ⟨n₁ + n₂ + n₃, fun a b c d hb hc hd => ?_⟩
  have e₁ := h₁ a b c d (by omega) (by omega) (by omega)
  have e₂ := h₂ a c d (by omega) (by omega) (𝟙 _) (λ_ X).hom
  have e₃ := h₃ a b d (by omega) (by omega) (ρ_ A).hom (𝟙 _)
  simp only [id_tensorHom, tensorHom_id, F.map_id] at e₂ e₃
  have key := congrArg (fun t => t ≫ F.obj A ◁ (u.hom ▷ _ ≫ (λ_ _).hom)) e₁
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp] at key
  rw [← map_leftUnitor_left] at key
  rw [MonoidalCategory.whiskerLeft_comp, ← reassoc_of% e₂, ← F.map_comp_assoc,
    MonoidalCategory.triangle] at key
  rw [← cancel_epi (F.map ((ρ_ A).hom ▷ X)), key, reassoc_of% e₃, ← comp_whiskerRight,
    map_rightUnitor_right]
  simp

/-- Change of the upper level. -/
theorem exists_left_iso (A X : C) : ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
    (T.left u (A ⊗ X) a c d).hom ≫ (T.iso A X a b c).hom =
      (T.iso A X a b d).hom ≫ (T.left u A b c d).hom ▷ F.obj X := by
  obtain ⟨n₁, h₁⟩ := T.exists_associator (𝟙_ C) A X
  obtain ⟨n₂, h₂⟩ := T.exists_natural (𝟙_ C ⊗ A) A X X
  refine ⟨n₁ + n₂, fun a b c d hb hc hd => ?_⟩
  have e₁ := h₁ a b c d (by omega) (by omega) (by omega)
  have e₂ := h₂ a b d (by omega) (by omega) (λ_ A).hom (𝟙 _)
  simp only [tensorHom_id, F.map_id] at e₂
  have key := congrArg (fun t => t ≫ u.hom ▷ _ ≫ (λ_ _).hom) e₁
  simp only [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality] at key
  rw [← map_leftUnitor_left_assoc, ← F.map_comp_assoc, leftUnitor_tensor_hom,
    Iso.hom_inv_id_assoc] at key
  rw [← cancel_epi (F.map ((λ_ A).hom ▷ X)), key, reassoc_of% e₂, ← comp_whiskerRight,
    map_leftUnitor_left]
  simp

/-- Change of the lower level. -/
theorem exists_iso_right (A X : C) : ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
    (T.iso A X a c d).hom ≫ F.obj A ◁ (T.right u X a b c).hom =
      (T.right u (A ⊗ X) a b d).hom ≫ (T.iso A X b c d).hom := by
  obtain ⟨n₁, h₁⟩ := T.exists_associator A X (𝟙_ C)
  obtain ⟨n₂, h₂⟩ := T.exists_natural A A (X ⊗ 𝟙_ C) X
  refine ⟨n₁ + n₂, fun a b c d hb hc hd => ?_⟩
  have e₁ := h₁ a b c d (by omega) (by omega) (by omega)
  have e₂ := h₂ a c d (by omega) (by omega) (𝟙 _) (ρ_ X).hom
  simp only [id_tensorHom, F.map_id] at e₂
  have key := congrArg (fun t => t ≫ F.obj A ◁ (_ ◁ u.hom ≫ (ρ_ _).hom)) e₁
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp] at key
  rw [← map_rightUnitor_right, MonoidalCategory.whiskerLeft_comp, ← reassoc_of% e₂,
    ← F.map_comp_assoc, ← rightUnitor_tensor_hom] at key
  rw [← cancel_epi (F.map (ρ_ (A ⊗ X)).hom), key, map_rightUnitor_right_assoc,
    ← rightUnitor_naturality, whisker_exchange_assoc]
  simp

/-- Changes of the upper and of the lower level commute. -/
theorem exists_left_right (X : C) : ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
    (T.left u X a c d).hom ≫ (T.right u X a b c).hom =
      (T.right u X a b d).hom ≫ (T.left u X b c d).hom := by
  obtain ⟨n₁, h₁⟩ := T.exists_iso_right u (𝟙_ C) X
  obtain ⟨n₂, h₂⟩ := T.exists_right_natural u (𝟙_ C ⊗ X) X
  refine ⟨n₁ + n₂, fun a b c d hb hc hd => ?_⟩
  have e₁ := h₁ a b c d (by omega) (by omega) (by omega)
  have e₂ := h₂ a b d (by omega) (by omega) (λ_ X).hom
  rw [← cancel_epi (F.map (λ_ X).hom), reassoc_of% e₂, map_leftUnitor_left, ← reassoc_of% e₁,
    map_leftUnitor_left_assoc, whisker_exchange_assoc]
  simp

section Linear

variable {k : Type w} [Semiring k] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  [MonoidalLinear k D] {s : ℕ → ℕ → ℕ → k}
  (hs : ∀ a b c, (T.left u (𝟙_ C) a b c).hom = s a b c • 𝟙 _)

include hs

/-- Two changes of the upper level are one, up to a scalar. -/
theorem exists_left_left (X : C) : ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
    (T.left u X a c d).hom ≫ (T.left u X a b c).hom = s b c d • (T.left u X a b d).hom := by
  obtain ⟨n₁, h₁⟩ := T.exists_left_iso u (𝟙_ C) X
  obtain ⟨n₂, h₂⟩ := T.exists_left_natural u (𝟙_ C ⊗ X) X
  refine ⟨n₁ + n₂, fun a b c d hb hc hd => ?_⟩
  have e₁ := h₁ a b c d (by omega) (by omega) (by omega)
  have e₂ := h₂ a c d (by omega) (by omega) (λ_ X).hom
  rw [← cancel_epi (F.map (λ_ X).hom), reassoc_of% e₂, map_leftUnitor_left, reassoc_of% e₁,
    Linear.comp_smul, map_leftUnitor_left, hs]
  simp

/-- Two changes of the lower level are one, up to a scalar. -/
theorem exists_right_right (X : C) : ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
    (T.right u X a b d).hom ≫ (T.right u X b c d).hom = s a b c • (T.right u X a c d).hom := by
  obtain ⟨n₁, h₁⟩ := T.exists_iso_right u X (𝟙_ C)
  obtain ⟨n₂, h₂⟩ := T.exists_right_natural u (X ⊗ 𝟙_ C) X
  refine ⟨n₁ + n₂, fun a b c d hb hc hd => ?_⟩
  have e₁ := h₁ a b c d (by omega) (by omega) (by omega)
  have e₂ := h₂ a b d (by omega) (by omega) (ρ_ X).hom
  rw [← cancel_epi (F.map (ρ_ X).hom), reassoc_of% e₂, map_rightUnitor_right, ← reassoc_of% e₁,
    Linear.comp_smul, map_rightUnitor_right, ← left_unit, hs]
  simp

end Linear

end LevelTensorator

end CategoryTheory
