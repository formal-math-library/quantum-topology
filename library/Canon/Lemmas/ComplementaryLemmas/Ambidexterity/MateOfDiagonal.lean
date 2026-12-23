import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The mate of a square with a section

Let `L ⊣ F` and `Q ⊣ P₁` be adjunctions in a bicategory and `θ : F P₂ ⟶ F P₁` a 2-morphism whose
composite with `D` comes from `P₂ D ⟶ 𝟙 ⟶ P₁ D`.  When the counit of `E ⊣ D` has a section, the mate
`P₂ Q ⟶ L F` of `θ` factors through the unit of `L ⊣ F`.

## Main results

* `ComplementaryLemmas.mateEquiv_symm_of_section`: the mate of `θ` factors through the unit.
* `ComplementaryLemmas.conjugateEquiv_symm_id_comp`: the conjugate of `𝟙 ⟶ P₁ D`.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas

variable {B : Type u} [Bicategory.{w, v} B] {a b p : B} {L : a ⟶ b} {F : b ⟶ a}
  {P₁ P₂ : a ⟶ p} {Q : p ⟶ a} {D : p ⟶ a} {E : a ⟶ p}

/-- The conjugate of a 2-morphism `𝟙 ⟶ P₁ D` is adjunct to it. -/
theorem conjugateEquiv_symm_id_comp (A₂ : E ⊣ D) (A₁ : Q ⊣ P₁) (e₁ : 𝟙 a ⟶ P₁ ≫ D) :
    (conjugateEquiv (Adjunction.id a) (A₂.comp A₁)).symm e₁ =
      𝟙 _ ⊗≫ e₁ ▷ (E ≫ Q) ⊗≫ P₁ ◁ A₂.counit ▷ Q ⊗≫ A₁.counit := by
  rw [conjugateEquiv_symm_apply']
  dsimp [Adjunction.id, Adjunction.comp]
  bicategory

/-- The mate of `θ : F P₂ ⟶ F P₁` factors through the unit of `L ⊣ F` when `θ D` is
`F (P₂ D ⟶ 𝟙 ⟶ P₁ D)` and the counit of `E ⊣ D` has a section `μ`. -/
theorem mateEquiv_symm_of_section (A : L ⊣ F) (A₁ : Q ⊣ P₁) (φ : D ≫ E ⟶ 𝟙 p) (μ : 𝟙 p ⟶ D ≫ E)
    (hμ : μ ≫ φ = 𝟙 _) (e₁ : 𝟙 a ⟶ P₁ ≫ D) (e₂ : P₂ ≫ D ⟶ 𝟙 a) (θ : F ≫ P₂ ⟶ F ≫ P₁)
    (hθ : θ ▷ D = (α_ _ _ _).hom ≫ F ◁ (e₂ ≫ e₁) ≫ (α_ _ _ _).inv) (c : E ≫ Q ⟶ 𝟙 a)
    (hc : c = 𝟙 _ ⊗≫ e₁ ▷ (E ≫ Q) ⊗≫ P₁ ◁ φ ▷ Q ⊗≫ A₁.counit) :
    (mateEquiv A A₁).symm θ = P₂ ◁ ((λ_ Q).inv ≫ μ ▷ Q ≫ (α_ D E Q).hom) ≫
      (α_ P₂ D (E ≫ Q)).inv ≫ e₂ ▷ (E ≫ Q) ≫ (λ_ (E ≫ Q)).hom ≫ c ≫ A.unit := by
  calc _ = 𝟙 _ ⊗≫ P₂ ◁ (μ ≫ φ) ▷ Q ⊗≫ A.unit ▷ P₂ ▷ Q ⊗≫ L ◁ θ ▷ Q ⊗≫ L ◁ F ◁ A₁.counit ⊗≫ 𝟙 _ := by
        rw [mateEquiv_symm_apply', hμ]
        bicategory
    _ = 𝟙 _ ⊗≫ P₂ ◁ μ ▷ Q ⊗≫ (𝟙 a ◁ (P₂ ◁ φ ▷ Q) ≫ A.unit ▷ (P₂ ≫ 𝟙 p ≫ Q)) ⊗≫ L ◁ θ ▷ Q ⊗≫
          L ◁ F ◁ A₁.counit ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ P₂ ◁ μ ▷ Q ⊗≫ A.unit ▷ (P₂ ≫ (D ≫ E) ≫ Q) ⊗≫
          L ◁ ((F ≫ P₂) ◁ (φ ▷ Q) ≫ θ ▷ (𝟙 p ≫ Q)) ⊗≫ L ◁ F ◁ A₁.counit ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ P₂ ◁ μ ▷ Q ⊗≫ A.unit ▷ (P₂ ≫ D ≫ E ≫ Q) ⊗≫ L ◁ (θ ▷ D) ▷ (E ≫ Q) ⊗≫
          L ◁ F ◁ P₁ ◁ φ ▷ Q ⊗≫ L ◁ F ◁ A₁.counit ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ P₂ ◁ μ ▷ Q ⊗≫ (A.unit ▷ ((P₂ ≫ D) ≫ E ≫ Q) ≫ (L ≫ F) ◁ (e₂ ▷ (E ≫ Q))) ⊗≫
          (L ≫ F) ◁ (𝟙 (E ≫ Q) ⊗≫ e₁ ▷ (E ≫ Q) ⊗≫ P₁ ◁ φ ▷ Q ⊗≫ A₁.counit) ⊗≫ 𝟙 _ := by
        rw [hθ]
        bicategory
    _ = 𝟙 _ ⊗≫ P₂ ◁ μ ▷ Q ⊗≫ e₂ ▷ (E ≫ Q) ⊗≫ (A.unit ▷ (E ≫ Q) ≫ (L ≫ F) ◁ c) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← hc]
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

/-- A square of comparisons with the same legs: if `k ≫ t₁ D` and `k ≫ t₂ D` are `s ≫ F d₁` and
`s ≫ F d₂`, then `t₂⁻¹ t₁` becomes `F (d₂⁻¹ d₁)` after composition with `D`. -/
theorem whiskerRight_inv_comp_of_cocycle {H : b ⟶ p} {S : a ⟶ a} {T : b ⟶ a} (k : T ≅ H ≫ D)
    (s : T ≅ F ≫ S) (t₁ : H ≅ F ≫ P₁) (t₂ : H ≅ F ≫ P₂) (d₁ : S ≅ P₁ ≫ D) (d₂ : S ≅ P₂ ≫ D)
    (h₁ : k.hom ≫ t₁.hom ▷ D ≫ (α_ _ _ _).hom = s.hom ≫ F ◁ d₁.hom)
    (h₂ : k.hom ≫ t₂.hom ▷ D ≫ (α_ _ _ _).hom = s.hom ≫ F ◁ d₂.hom) :
    (t₂.inv ≫ t₁.hom) ▷ D = (α_ _ _ _).hom ≫ F ◁ (d₂.inv ≫ d₁.hom) ≫ (α_ _ _ _).inv := by
  have e₁ : t₁.hom ▷ D = k.inv ≫ s.hom ≫ F ◁ d₁.hom ≫ (α_ _ _ _).inv := by
    rw [Iso.eq_inv_comp, ← reassoc_of% h₁, Iso.hom_inv_id, Category.comp_id]
  have e₂ : t₂.inv ▷ D = (α_ _ _ _).hom ≫ F ◁ d₂.inv ≫ s.inv ≫ k.hom := by
    rw [← cancel_epi (t₂.hom ▷ D), hom_inv_whiskerRight, ← cancel_epi k.hom, reassoc_of% h₂,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, Category.comp_id]
  rw [comp_whiskerRight, e₁, e₂, whiskerLeft_comp]
  simp

section Kernel

variable (A : L ⊣ F) (A₁ : Q ⊣ P₁) (A₂ : E ⊣ D) {S S' : a ⟶ a} (A₀ : S' ⊣ S) (u : S ≅ 𝟙 a)
  {H : b ⟶ p} {T : b ⟶ a} (k : T ≅ H ≫ D) (s : T ≅ F ≫ S) (t₁ : H ≅ F ≫ P₁) (t₂ : H ≅ F ≫ P₂)
  (d₁ : S ≅ P₁ ≫ D) (d₂ : S ≅ P₂ ≫ D)
  (h₁ : k.hom ≫ t₁.hom ▷ D ≫ (α_ _ _ _).hom = s.hom ≫ F ◁ d₁.hom)
  (h₂ : k.hom ≫ t₂.hom ▷ D ≫ (α_ _ _ _).hom = s.hom ≫ F ◁ d₂.hom)
  (μ : 𝟙 p ⟶ D ≫ E)

include h₁ h₂

/-- The mate of the comparison of two squares with a common diagonal factors through the unit. -/
theorem mateEquiv_symm_of_diagonal (hμ : μ ≫ A₂.counit = 𝟙 _) :
    (mateEquiv A A₁).symm (t₂.inv ≫ t₁.hom) =
      (P₂ ◁ ((λ_ Q).inv ≫ μ ▷ Q ≫ (α_ D E Q).hom) ≫ (α_ P₂ D (E ≫ Q)).inv ≫
        (d₂.inv ≫ u.hom) ▷ (E ≫ Q) ≫ (λ_ (E ≫ Q)).hom ≫
        ((conjugateIsoEquiv A₀ (A₂.comp A₁)).symm d₁).hom ≫
        ((conjugateIsoEquiv (Adjunction.id a) A₀).symm u.symm).hom) ≫ A.unit := by
  have hc : ((conjugateIsoEquiv A₀ (A₂.comp A₁)).symm d₁).hom ≫
      ((conjugateIsoEquiv (Adjunction.id a) A₀).symm u.symm).hom =
      𝟙 _ ⊗≫ (u.inv ≫ d₁.hom) ▷ (E ≫ Q) ⊗≫ P₁ ◁ A₂.counit ▷ Q ⊗≫ A₁.counit :=
    (conjugateEquiv_symm_comp _ _ _ _ _).trans (conjugateEquiv_symm_id_comp _ _ _)
  rw [mateEquiv_symm_of_section A A₁ A₂.counit μ hμ (u.inv ≫ d₁.hom) (d₂.inv ≫ u.hom)
    (t₂.inv ≫ t₁.hom) ?_ _ hc]
  · simp only [Category.assoc]
  · rw [whiskerRight_inv_comp_of_cocycle k s t₁ t₂ d₁ d₂ h₁ h₂]
    simp

/-- The transformation that the diagonal defines is inverse to the unit. -/
theorem inv_mateEquiv_symm_of_diagonal (hμ : μ ≫ A₂.counit = 𝟙 _) (hμ' : A₂.counit ≫ μ = 𝟙 _)
    [IsIso ((mateEquiv A A₁).symm (t₂.inv ≫ t₁.hom))] {ν : L ≫ F ⟶ 𝟙 a}
    (hν : ν = inv ((mateEquiv A A₁).symm (t₂.inv ≫ t₁.hom)) ≫
      P₂ ◁ ((λ_ Q).inv ≫ μ ▷ Q ≫ (α_ D E Q).hom) ≫ (α_ P₂ D (E ≫ Q)).inv ≫
        (d₂.inv ≫ u.hom) ▷ (E ≫ Q) ≫ (λ_ (E ≫ Q)).hom ≫
        ((conjugateIsoEquiv A₀ (A₂.comp A₁)).symm d₁).hom ≫
        ((conjugateIsoEquiv (Adjunction.id a) A₀).symm u.symm).hom) :
    ν ≫ A.unit = 𝟙 _ ∧ A.unit ≫ ν = 𝟙 _ := by
  have hβ := mateEquiv_symm_of_diagonal A A₁ A₂ A₀ u k s t₁ t₂ d₁ d₂ h₁ h₂ μ hμ
  have : IsIso μ := ⟨A₂.counit, hμ, hμ'⟩
  have h : ν ≫ A.unit = 𝟙 _ := by
    rw [hν, Category.assoc, ← hβ, IsIso.inv_hom_id]
  have : IsIso ν := by
    rw [hν]
    infer_instance
  exact ⟨h, by rw [← IsIso.inv_eq_of_hom_inv_id h, IsIso.inv_hom_id]⟩

end Kernel

end ComplementaryLemmas
