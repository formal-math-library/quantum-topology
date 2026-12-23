import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Pairings with invertible snakes

A pairing `e : x ⊗ y ⟶ 𝟙` is the evaluation of an exact pairing as soon as it has, on each
side, some arrow out of the unit for which the snake composite is invertible.  The two arrows
may differ, and the snakes need not be identities.

## Main results

* `CobordismLow.DimensionOne.exists_exactPairing_of_isIso_snakes`: the criterion.
* `CobordismLow.DimensionOne.isIso_snake_left`, `isIso_snake_right`: snakes from composites
  through two bracketings.
-/

open CategoryTheory MonoidalCategory

namespace CobordismLow.DimensionOne

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {x y : D}

/-- If some arrow `c` gives an invertible snake on `y` with the pairing `e`, then an endomorphism
`g` of `y` is determined by `(x ◁ g) ≫ e`. -/
theorem eq_of_whiskerLeft_comp_pairing (e : x ⊗ y ⟶ 𝟙_ D) (c : 𝟙_ D ⟶ y ⊗ x)
    [IsIso (c ▷ y ≫ (α_ y x y).hom ≫ y ◁ e)] {g h : y ⟶ y}
    (hgh : x ◁ g ≫ e = x ◁ h ≫ e) : g = h := by
  have key : ∀ f : y ⟶ y, c ▷ y ≫ (α_ y x y).hom ≫ y ◁ (x ◁ f ≫ e) =
      𝟙_ D ◁ f ≫ c ▷ y ≫ (α_ y x y).hom ≫ y ◁ e := fun f => by
    rw [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc]
  have e' := key g
  rw [hgh, key h, cancel_mono] at e'
  simpa using e'.symm

/-- A pairing with an invertible snake on each side is the evaluation of an exact pairing. -/
theorem exists_exactPairing_of_isIso_snakes (e : x ⊗ y ⟶ 𝟙_ D) (c c' : 𝟙_ D ⟶ y ⊗ x)
    (hx : IsIso (x ◁ c ≫ (α_ x y x).inv ≫ e ▷ x))
    (hy : IsIso (c' ▷ y ≫ (α_ y x y).hom ≫ y ◁ e)) :
    ∃ p : ExactPairing y x, p.evaluation' = e := by
  let a : x ⟶ x := (ρ_ x).inv ≫ (x ◁ c ≫ (α_ x y x).inv ≫ e ▷ x) ≫ (λ_ x).hom
  have : IsIso a := inferInstance
  let η : 𝟙_ D ⟶ y ⊗ x := c ≫ y ◁ inv a
  have h₁ : x ◁ η ≫ (α_ x y x).inv ≫ e ▷ x = (ρ_ x).hom ≫ (λ_ x).inv := by
    have h : x ◁ η ≫ (α_ x y x).inv ≫ e ▷ x =
        (x ◁ c ≫ (α_ x y x).inv ≫ e ▷ x) ≫ 𝟙_ D ◁ inv a := by
      simp only [η, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange]
    have ha : x ◁ c ≫ (α_ x y x).inv ≫ e ▷ x = (ρ_ x).hom ≫ a ≫ (λ_ x).inv := by simp [a]
    rw [h, ha, Category.assoc, Category.assoc, id_whiskerLeft, Iso.inv_hom_id_assoc,
      IsIso.hom_inv_id_assoc]
  refine ⟨{ coevaluation' := η
            evaluation' := e
            coevaluation_evaluation' := h₁
            evaluation_coevaluation' := ?_ }, rfl⟩
  have hb : (λ_ y).inv ≫ (η ▷ y ≫ (α_ y x y).hom ≫ y ◁ e) ≫ (ρ_ y).hom = 𝟙 y := by
    refine eq_of_whiskerLeft_comp_pairing e c' ?_
    calc x ◁ ((λ_ y).inv ≫ (η ▷ y ≫ (α_ y x y).hom ≫ y ◁ e) ≫ (ρ_ y).hom) ≫ e
        = 𝟙 _ ⊗≫ x ◁ η ▷ y ⊗≫ ((x ⊗ y) ◁ e ≫ e ▷ 𝟙_ D) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (x ◁ η ≫ (α_ x y x).inv ≫ e ▷ x) ▷ y ⊗≫ e ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = x ◁ 𝟙 y ≫ e := by
        rw [h₁]
        monoidal
  calc η ▷ y ≫ (α_ y x y).hom ≫ y ◁ e
      = (λ_ y).hom ≫ ((λ_ y).inv ≫ (η ▷ y ≫ (α_ y x y).hom ≫ y ◁ e) ≫ (ρ_ y).hom) ≫
          (ρ_ y).inv := by simp
    _ = (λ_ y).hom ≫ (ρ_ y).inv := by rw [hb, Category.id_comp]

variable {a b p₀ p₁ p₂ U V W : D} {u u' : D}

/-- An invertible composite of `f₀ ⊗ c` and `k ⊗ g₁` through two bracketings of three objects
gives an invertible snake. -/
theorem isIso_snake_left (t₁₂₂ : p₀ ⊗ U ≅ W) (t₁₁₂ : V ⊗ p₂ ≅ W) (t₀₁₂ : p₁ ⊗ p₂ ≅ U)
    (t₁₂₀ : p₀ ⊗ p₁ ≅ V)
    (hassoc : (α_ p₀ p₁ p₂).hom ≫ p₀ ◁ t₀₁₂.hom ≫ t₁₂₂.hom = t₁₂₀.hom ▷ p₂ ≫ t₁₁₂.hom)
    {f₀ : a ⟶ p₀} [IsIso f₀] {c : u' ⟶ U} {k : V ⟶ u} {g₁ : p₂ ⟶ b} [IsIso g₁]
    (h : IsIso ((f₀ ⊗ₘ c) ≫ t₁₂₂.hom ≫ t₁₁₂.inv ≫ (k ⊗ₘ g₁))) :
    IsIso (p₀ ◁ (c ≫ t₀₁₂.inv) ≫ (α_ p₀ p₁ p₂).inv ≫ (t₁₂₀.hom ≫ k) ▷ p₂) := by
  have e : (f₀ ⊗ₘ c) ≫ t₁₂₂.hom ≫ t₁₁₂.inv ≫ (k ⊗ₘ g₁) =
      f₀ ▷ u' ≫ (p₀ ◁ (c ≫ t₀₁₂.inv) ≫ (α_ p₀ p₁ p₂).inv ≫ (t₁₂₀.hom ≫ k) ▷ p₂) ≫ u ◁ g₁ := by
    have hm : t₁₂₂.hom = p₀ ◁ t₀₁₂.inv ≫ (α_ p₀ p₁ p₂).inv ≫ t₁₂₀.hom ▷ p₂ ≫ t₁₁₂.hom := by
      rw [← hassoc]
      simp
    rw [hm, tensorHom_def f₀ c, tensorHom_def k g₁]
    simp
  rw [e, isIso_comp_left_iff, isIso_comp_right_iff] at h
  exact h

/-- The mirror image of `isIso_snake_left`. -/
theorem isIso_snake_right (t₁₂₂ : p₀ ⊗ U ≅ W) (t₁₁₂ : V ⊗ p₂ ≅ W) (t₀₁₂ : p₁ ⊗ p₂ ≅ U)
    (t₁₂₀ : p₀ ⊗ p₁ ≅ V)
    (hassoc : (α_ p₀ p₁ p₂).hom ≫ p₀ ◁ t₀₁₂.hom ≫ t₁₂₂.hom = t₁₂₀.hom ▷ p₂ ≫ t₁₁₂.hom)
    {c : u' ⟶ V} {f₁ : b ⟶ p₂} [IsIso f₁] {g₀ : p₀ ⟶ a} [IsIso g₀] {k : U ⟶ u}
    (h : IsIso ((c ⊗ₘ f₁) ≫ t₁₁₂.hom ≫ t₁₂₂.inv ≫ (g₀ ⊗ₘ k))) :
    IsIso ((c ≫ t₁₂₀.inv) ▷ p₂ ≫ (α_ p₀ p₁ p₂).hom ≫ p₀ ◁ (t₀₁₂.hom ≫ k)) := by
  have e : (c ⊗ₘ f₁) ≫ t₁₁₂.hom ≫ t₁₂₂.inv ≫ (g₀ ⊗ₘ k) =
      u' ◁ f₁ ≫ ((c ≫ t₁₂₀.inv) ▷ p₂ ≫ (α_ p₀ p₁ p₂).hom ≫ p₀ ◁ (t₀₁₂.hom ≫ k)) ≫
        g₀ ▷ u := by
    have hm : t₁₁₂.hom = t₁₂₀.inv ▷ p₂ ≫ (α_ p₀ p₁ p₂).hom ≫ p₀ ◁ t₀₁₂.hom ≫ t₁₂₂.hom := by
      rw [hassoc]
      simp
    rw [hm, tensorHom_def' c f₁, tensorHom_def' g₀ k]
    simp
  rw [e, isIso_comp_left_iff, isIso_comp_right_iff] at h
  exact h

variable {x' y' x'' y'' : D}

/-- An invertible snake on objects isomorphic to those of a pairing gives one of the pairing, on
the left. -/
theorem exists_isIso_snake_left (i : x ≅ x') (j : y ≅ y') (k : x ≅ x'') (υ : 𝟙_ D ≅ u)
    (υ' : 𝟙_ D ≅ u') (e : x ⊗ y ⟶ 𝟙_ D) {e' : x' ⊗ y' ⟶ u}
    (he : e' = (i.inv ⊗ₘ j.inv) ≫ e ≫ υ.hom) {c : u' ⟶ y' ⊗ x''}
    (h : IsIso (x' ◁ c ≫ (α_ x' y' x'').inv ≫ e' ▷ x'')) :
    ∃ c₀ : 𝟙_ D ⟶ y ⊗ x, IsIso (x ◁ c₀ ≫ (α_ x y x).inv ≫ e ▷ x) := by
  refine ⟨υ'.hom ≫ c ≫ (j.inv ⊗ₘ k.inv), ?_⟩
  have key : x ◁ (υ'.hom ≫ c ≫ (j.inv ⊗ₘ k.inv)) ≫ (α_ x y x).inv ≫ e ▷ x =
      (i.hom ⊗ₘ υ'.hom) ≫ (x' ◁ c ≫ (α_ x' y' x'').inv ≫ e' ▷ x'') ≫
        (υ.inv ⊗ₘ k.inv) := by
    subst he
    calc _ = ((i.hom ⊗ₘ υ'.hom) ≫ x' ◁ c ≫ (i.inv ⊗ₘ (j.inv ⊗ₘ k.inv))) ≫
          (α_ x y x).inv ≫ e ▷ x := by simp [← id_tensorHom, tensorHom_comp_tensorHom]
      _ = (i.hom ⊗ₘ υ'.hom) ≫ x' ◁ c ≫ (α_ x' y' x'').inv ≫
          ((i.inv ⊗ₘ j.inv) ⊗ₘ k.inv) ≫ e ▷ x := by
        rw [Category.assoc, Category.assoc, associator_inv_naturality_assoc]
      _ = _ := by
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp]
  rw [key]
  infer_instance

/-- An invertible snake on objects isomorphic to those of a pairing gives one of the pairing, on
the right. -/
theorem exists_isIso_snake_right (i : x ≅ x') (j : y ≅ y'') (k : y ≅ y') (υ : 𝟙_ D ≅ u)
    (υ' : 𝟙_ D ≅ u') (e : x ⊗ y ⟶ 𝟙_ D) {e' : x' ⊗ y'' ⟶ u}
    (he : e' = (i.inv ⊗ₘ j.inv) ≫ e ≫ υ.hom) {c : u' ⟶ y' ⊗ x'}
    (h : IsIso (c ▷ y'' ≫ (α_ y' x' y'').hom ≫ y' ◁ e')) :
    ∃ c₀ : 𝟙_ D ⟶ y ⊗ x, IsIso (c₀ ▷ y ≫ (α_ y x y).hom ≫ y ◁ e) := by
  refine ⟨υ'.hom ≫ c ≫ (k.inv ⊗ₘ i.inv), ?_⟩
  have key : (υ'.hom ≫ c ≫ (k.inv ⊗ₘ i.inv)) ▷ y ≫ (α_ y x y).hom ≫ y ◁ e =
      (υ'.hom ⊗ₘ j.hom) ≫ (c ▷ y'' ≫ (α_ y' x' y'').hom ≫ y' ◁ e') ≫
        (k.inv ⊗ₘ υ.inv) := by
    subst he
    calc _ = ((υ'.hom ⊗ₘ j.hom) ≫ c ▷ y'' ≫ ((k.inv ⊗ₘ i.inv) ⊗ₘ j.inv)) ≫
          (α_ y x y).hom ≫ y ◁ e := by
            simp only [← tensorHom_id, tensorHom_comp_tensorHom, Iso.hom_inv_id,
              Category.id_comp]
      _ = (υ'.hom ⊗ₘ j.hom) ≫ c ▷ y'' ≫ (α_ y' x' y'').hom ≫
          (k.inv ⊗ₘ (i.inv ⊗ₘ j.inv)) ≫ y ◁ e := by
        rw [Category.assoc, Category.assoc, associator_naturality_assoc]
      _ = _ := by
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp]
  rw [key]
  infer_instance

end CobordismLow.DimensionOne
