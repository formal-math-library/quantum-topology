/-
Lemmas on endo-2-morphisms that absorb a 1-morphism, and their mates under an adjunction.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Absorbing 2-morphisms and their mates

Lemmas for 2-morphisms `σ : f ≫ h ⟶ f` and `σ : h ≫ f ⟶ f` of a bicategory, which absorb an
endomorphism `h`: such a 2-morphism is invertible when two applications of it compose to an
invertible 2-morphism, and, for an adjunction `l ⊣ r`, a 2-morphism `h ≫ l ⟶ l` and a 2-morphism
`r ≫ h ⟶ r` that agree under the counit, or after the unit, are mates of each other.

The hypotheses are stated with the identity whiskerings that the evaluation of a pasting
produces, so that the lemmas apply to the values of paragraphs as they are.
-/

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b : B}

/-- A 2-morphism `σ : f ≫ h ⟶ f` is invertible when `σ` whiskered by `h`, followed by `σ`, is
an invertible 2-morphism. -/
theorem isIso_of_whiskerRight_comp_eq {f : a ⟶ b} {h : b ⟶ b} (σ : f ≫ h ⟶ f)
    (u : (f ≫ h) ≫ h ⟶ f) [IsIso u] (e : (σ ▷ h ≫ f ◁ 𝟙 h) ≫ σ = u) : IsIso σ := by
  have e' : σ ▷ h ≫ σ = u := by simpa using e
  have h₁ : σ ▷ h ≫ σ ≫ inv u = 𝟙 _ := by rw [← Category.assoc, e', IsIso.hom_inv_id]
  have h₂ : (inv u ≫ σ ▷ h) ≫ σ = 𝟙 _ := by rw [Category.assoc, e', IsIso.inv_hom_id]
  have h₃ : (inv u ≫ σ ▷ h) ▷ h ≫ σ ▷ h = 𝟙 _ := by rw [← comp_whiskerRight, h₂, id_whiskerRight]
  have h₄ : σ ≫ inv u = (inv u ≫ σ ▷ h) ▷ h := by
    calc σ ≫ inv u = ((inv u ≫ σ ▷ h) ▷ h ≫ σ ▷ h) ≫ σ ≫ inv u := by rw [h₃, Category.id_comp]
      _ = (inv u ≫ σ ▷ h) ▷ h := by rw [Category.assoc, h₁, Category.comp_id]
  have : IsIso (σ ▷ h) := ⟨⟨σ ≫ inv u, h₁, by rw [h₄, h₃]⟩⟩
  have : IsIso (σ ▷ h ≫ σ) := e' ▸ inferInstance
  exact IsIso.of_isIso_comp_left (σ ▷ h) σ

/-- A 2-morphism `σ : h ≫ f ⟶ f` is invertible when `h` whiskered by `σ`, followed by `σ`, is
an invertible 2-morphism. -/
theorem isIso_of_whiskerLeft_comp_eq {h : a ⟶ a} {f : a ⟶ b} (σ : h ≫ f ⟶ f)
    (u : h ≫ h ≫ f ⟶ f) [IsIso u] (e : (𝟙 h ▷ (h ≫ f) ≫ h ◁ σ) ≫ σ = u) : IsIso σ := by
  have e' : h ◁ σ ≫ σ = u := by simpa using e
  have h₁ : h ◁ σ ≫ σ ≫ inv u = 𝟙 _ := by rw [← Category.assoc, e', IsIso.hom_inv_id]
  have h₂ : (inv u ≫ h ◁ σ) ≫ σ = 𝟙 _ := by rw [Category.assoc, e', IsIso.inv_hom_id]
  have h₃ : h ◁ (inv u ≫ h ◁ σ) ≫ h ◁ σ = 𝟙 _ := by rw [← whiskerLeft_comp, h₂, whiskerLeft_id]
  have h₄ : σ ≫ inv u = h ◁ (inv u ≫ h ◁ σ) := by
    calc σ ≫ inv u = (h ◁ (inv u ≫ h ◁ σ) ≫ h ◁ σ) ≫ σ ≫ inv u := by rw [h₃, Category.id_comp]
      _ = h ◁ (inv u ≫ h ◁ σ) := by rw [Category.assoc, h₁, Category.comp_id]
  have : IsIso (h ◁ σ) := ⟨⟨σ ≫ inv u, h₁, by rw [h₄, h₃]⟩⟩
  have : IsIso (h ◁ σ ≫ σ) := e' ▸ inferInstance
  exact IsIso.of_isIso_comp_left (h ◁ σ) σ

/-- A 2-morphism `σ : f ≫ h ⟶ f` is invertible when `σ` whiskered by `h`, followed by `σ`, is
the pasting of the inverse of an isomorphism `s : 𝟙 ≅ h ≫ h` with the associator and the right
unitor. -/
theorem isIso_of_whiskerRight_comp_eq_pasting {f : a ⟶ b} {h : b ⟶ b} (σ : f ≫ h ⟶ f)
    (s : 𝟙 b ≅ h ≫ h)
    (e : (σ ▷ h ≫ f ◁ 𝟙 h) ≫ σ =
      ((α_ f h h).symm.inv ≫ 𝟙 f ▷ (h ≫ h) ≫ f ◁ s.inv) ≫ (ρ_ f).hom) : IsIso σ :=
  isIso_of_whiskerRight_comp_eq σ _ e

/-- A 2-morphism `σ : h ≫ f ⟶ f` is invertible when `h` whiskered by `σ`, followed by `σ`, is
the pasting of the inverse of an isomorphism `s : 𝟙 ≅ h ≫ h` with the associator and the left
unitor. -/
theorem isIso_of_whiskerLeft_comp_eq_pasting {h : a ⟶ a} {f : a ⟶ b} (σ : h ≫ f ⟶ f)
    (s : 𝟙 a ≅ h ≫ h)
    (e : (𝟙 h ▷ (h ≫ f) ≫ h ◁ σ) ≫ σ =
      ((α_ h h f).symm.hom ≫ s.inv ▷ f ≫ 𝟙 a ◁ 𝟙 f) ≫ (λ_ f).hom) : IsIso σ :=
  isIso_of_whiskerLeft_comp_eq σ _ e

variable {l : b ⟶ a} {r : a ⟶ b} {h : b ⟶ b}

/-- The pasting of `σl` whiskered by `r` with `ε` equals the pasting of `σr` whiskered by `l`
with `ε`, across the associator, exactly when the two composites `r ≫ h ≫ l ⟶ 𝟙` agree. -/
theorem counit_pasting_iff (ε : r ≫ l ⟶ 𝟙 a) (σr : r ≫ h ⟶ r) (σl : h ≫ l ⟶ l) :
    (𝟙 r ▷ (h ≫ l) ≫ r ◁ σl) ≫ ε = ((α_ r h l).symm.hom ≫ σr ▷ l ≫ r ◁ 𝟙 l) ≫ ε ↔
      r ◁ σl ≫ ε = (α_ r h l).inv ≫ σr ▷ l ≫ ε := by
  simp

/-- The pasting of `η` whiskered by `h` with `σr` equals the pasting of `η` with `σl`, across
the unitors and associators, exactly when the two composites `h ⟶ l ≫ r` agree. -/
theorem unit_pasting_iff (η : 𝟙 b ⟶ l ≫ r) (σr : r ≫ h ⟶ r) (σl : h ≫ l ⟶ l) :
    (((λ_ h).inv ≫ η ▷ h ≫ (l ≫ r) ◁ 𝟙 h) ≫ (α_ l r h).symm.inv) ≫ 𝟙 l ▷ (r ≫ h) ≫ l ◁ σr =
        (((ρ_ h).inv ≫ 𝟙 h ▷ 𝟙 b ≫ h ◁ η) ≫ (α_ h l r).symm.hom) ≫ σl ▷ r ≫ l ◁ 𝟙 r ↔
      (λ_ h).inv ≫ η ▷ h ≫ (α_ l r h).hom ≫ l ◁ σr =
        (ρ_ h).inv ≫ h ◁ η ≫ (α_ h l r).inv ≫ σl ▷ r := by
  simp

/-- For an adjunction `l ⊣ r`, a 2-morphism `σl : h ≫ l ⟶ l` that agrees under the counit with
`σr : r ≫ h ⟶ r` is the mate of `σr`. -/
theorem eq_mate_of_counit_pasting (adj : Adjunction l r) (σr : r ≫ h ⟶ r) (σl : h ≫ l ⟶ l)
    (e : r ◁ σl ≫ adj.counit = (α_ r h l).inv ≫ σr ▷ l ≫ adj.counit) :
    σl = (λ_ (h ≫ l)).inv ≫ adj.unit ▷ (h ≫ l) ≫ (α_ l r (h ≫ l)).hom ≫
      l ◁ ((α_ r h l).inv ≫ σr ▷ l ≫ adj.counit) ≫ (ρ_ l).hom := by
  rw [← e]
  symm
  calc (λ_ (h ≫ l)).inv ≫ adj.unit ▷ (h ≫ l) ≫ (α_ l r (h ≫ l)).hom ≫
        l ◁ (r ◁ σl ≫ adj.counit) ≫ (ρ_ l).hom
      = 𝟙 _ ⊗≫ (adj.unit ▷ (h ≫ l) ≫ (l ≫ r) ◁ σl) ⊗≫ l ◁ adj.counit ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 b ◁ σl ≫ adj.unit ▷ l) ⊗≫ l ◁ adj.counit ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = σl ≫ (λ_ l).inv ≫ leftZigzag adj.unit adj.counit ≫ (ρ_ l).hom := by
        rw [leftZigzag]
        bicategory
    _ = σl := by
        rw [adj.left_triangle]
        simp

/-- For an adjunction `l ⊣ r`, a 2-morphism `σr : r ≫ h ⟶ r` that agrees after the unit with
`σl : h ≫ l ⟶ l` is the mate of `σl`. -/
theorem eq_mate_of_unit_pasting (adj : Adjunction l r) (σr : r ≫ h ⟶ r) (σl : h ≫ l ⟶ l)
    (e : (λ_ h).inv ≫ adj.unit ▷ h ≫ (α_ l r h).hom ≫ l ◁ σr =
      (ρ_ h).inv ≫ h ◁ adj.unit ≫ (α_ h l r).inv ≫ σl ▷ r) :
    σr = (ρ_ (r ≫ h)).inv ≫ (r ≫ h) ◁ adj.unit ≫ (α_ (r ≫ h) l r).inv ≫
      ((α_ r h l).hom ≫ r ◁ σl ≫ adj.counit) ▷ r ≫ (λ_ r).hom := by
  have e₁ : (r ≫ h) ◁ adj.unit ≫ (α_ (r ≫ h) l r).inv ≫ ((α_ r h l).hom ≫ r ◁ σl) ▷ r =
      𝟙 _ ⊗≫ r ◁ ((ρ_ h).inv ≫ h ◁ adj.unit ≫ (α_ h l r).inv ≫ σl ▷ r) ⊗≫ 𝟙 _ := by
    bicategory
  symm
  calc (ρ_ (r ≫ h)).inv ≫ (r ≫ h) ◁ adj.unit ≫ (α_ (r ≫ h) l r).inv ≫
        ((α_ r h l).hom ≫ r ◁ σl ≫ adj.counit) ▷ r ≫ (λ_ r).hom
      = (ρ_ (r ≫ h)).inv ≫ ((r ≫ h) ◁ adj.unit ≫ (α_ (r ≫ h) l r).inv ≫
          ((α_ r h l).hom ≫ r ◁ σl) ▷ r) ≫ adj.counit ▷ r ≫ (λ_ r).hom := by
        simp
    _ = 𝟙 _ ⊗≫ r ◁ ((λ_ h).inv ≫ adj.unit ▷ h ≫ (α_ l r h).hom ≫ l ◁ σr) ⊗≫
          adj.counit ▷ r ⊗≫ 𝟙 _ := by
        rw [e₁, ← e]
        bicategory
    _ = 𝟙 _ ⊗≫ r ◁ adj.unit ▷ h ⊗≫ ((r ≫ l) ◁ σr ≫ adj.counit ▷ r) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ r ◁ adj.unit ▷ h ⊗≫ (adj.counit ▷ (r ≫ h) ≫ 𝟙 a ◁ σr) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = (ρ_ r).inv ▷ h ≫ rightZigzag adj.unit adj.counit ▷ h ≫ (λ_ r).hom ▷ h ≫ σr := by
        rw [rightZigzag]
        bicategory
    _ = σr := by
        rw [adj.right_triangle]
        simp

end CategoryTheory.Bicategory
