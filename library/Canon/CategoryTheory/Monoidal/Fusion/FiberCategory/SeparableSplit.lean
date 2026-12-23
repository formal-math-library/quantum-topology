import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.RetractFree
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits
  CategoryTheory.Separable

namespace CategoryTheory.SeparableSplit

variable {C : Type u₁} [Category.{v₁} C]

/-- A parallel pair `f g : X ⇉ Y` with `t : Y ⟶ X`, `t ≫ g = 𝟙` and
`f ≫ (t ≫ f) = g ≫ (t ≫ f)` has a split coequalizer once idempotents split: `q = t ≫ f` is
idempotent, its image is the coequalizer, `t` the left section (Mathlib's field order). -/
theorem hasSplitCoequalizer_of_section [IsIdempotentComplete C] {X Y : C} (f g : X ⟶ Y)
    (t : Y ⟶ X) (ht : t ≫ g = 𝟙 Y) (hq : f ≫ t ≫ f = g ≫ t ≫ f) : HasSplitCoequalizer f g := by
  have hidem : (t ≫ f) ≫ (t ≫ f) = t ≫ f := by
    rw [Category.assoc, hq, ← Category.assoc t g, ht, Category.id_comp]
  obtain ⟨Z, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split Y (t ≫ f) hidem
  have h3 : ∀ {W : C} (x : W ⟶ Y), x ≫ e = x ≫ t ≫ f ≫ e := fun x => by
    rw [← reassoc_of% h₂, h₁, Category.comp_id]
  exact ⟨Z, e, ⟨IsSplitCoequalizer.mk i t ((h3 f).trans (((reassoc_of% hq) e).trans (h3 g).symm))
    h₁ ht h₂.symm⟩⟩

variable [MonoidalCategory C]

/-- The left section `m ⊗ n ↦ Σ (m ⊗ e') ⊗ e'' n` of the pair, for any `e : 𝟙 ⟶ A ⊗ A` and any
left action `a : A ⊗ M₂ ⟶ M₂`. -/
def section' (A : C) (e : 𝟙_ C ⟶ A ⊗ A) (M₁ : C) {M₂ : C} (a : A ⊗ M₂ ⟶ M₂) :
    M₁ ⊗ M₂ ⟶ (M₁ ⊗ A) ⊗ M₂ :=
  M₁ ◁ ((λ_ M₂).inv ≫ e ▷ M₂ ≫ (α_ _ _ _).hom ≫ A ◁ a) ≫ (α_ _ _ _).inv

/-- The interchange that moves the left action `a` past a right action `r` on the other side. -/
theorem whiskerLeft_whiskerLeft_comp_whiskerRight {A P N M₂ : C} (r : P ⊗ A ⟶ N)
    (a : A ⊗ M₂ ⟶ M₂) :
    P ◁ A ◁ a ≫ (α_ P A M₂).inv ≫ r ▷ M₂ = (α_ P A (A ⊗ M₂)).inv ≫ r ▷ (A ⊗ M₂) ≫ N ◁ a := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange]

/-- The common value of both sides of `section_condition`: `(m ⊗ a) ⊗ n ↦ m s'(a) ⊗ s''(a) n`. -/
def sandwich (A : C) (s : A ⟶ A ⊗ A) {M₁ M₂ : C} (r : M₁ ⊗ A ⟶ M₁) (a : A ⊗ M₂ ⟶ M₂) :
    (M₁ ⊗ A) ⊗ M₂ ⟶ M₁ ⊗ M₂ :=
  (M₁ ◁ s) ▷ M₂ ≫ (α_ M₁ (A ⊗ A) M₂).hom ≫ M₁ ◁ (α_ A A M₂).hom ≫ (α_ M₁ A (A ⊗ M₂)).inv ≫
    r ▷ (A ⊗ M₂) ≫ M₁ ◁ a

/-- The first side: `((m a) e') ⊗ e'' n = m (a e') ⊗ e'' n = m s'(a) ⊗ s''(a) n`, by the
associativity `hr` of `r` and the left linearity `hsl` of `s`. -/
theorem pairL_section_pairL (A : C) [MonObj A] (s : A ⟶ A ⊗ A) (e : 𝟙_ C ⟶ A ⊗ A)
    (hsl : (ρ_ A).inv ≫ A ◁ e ≫ (α_ A A A).inv ≫ μ[A] ▷ A = s) {M₁ M₂ : C} (r : M₁ ⊗ A ⟶ M₁)
    (hr : M₁ ◁ μ[A] ≫ r = (α_ M₁ A A).inv ≫ r ▷ A ≫ r) (a : A ⊗ M₂ ⟶ M₂) :
    r ▷ M₂ ≫ section' A e M₁ a ≫ r ▷ M₂ = sandwich A s r a := by
  have hr' : r ▷ A ≫ r = (α_ M₁ A A).hom ≫ M₁ ◁ μ[A] ≫ r := by
    rw [hr, Iso.hom_inv_id_assoc]
  rw [section', Category.assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, hr']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whiskerLeft_whiskerLeft_comp_whiskerRight, sandwich, ← hsl]
  monoidal

/-- The second side: `m e' ⊗ e'' (a n) = m e' ⊗ (e'' a) n = m s'(a) ⊗ s''(a) n`, by the
associativity `ha` of `a` and the right linearity `hsr` of `s`. -/
theorem pairR_section_pairL (A : C) [MonObj A] (s : A ⟶ A ⊗ A) (e : 𝟙_ C ⟶ A ⊗ A)
    (hsr : (λ_ A).inv ≫ e ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = s) {M₁ M₂ : C} (r : M₁ ⊗ A ⟶ M₁)
    (a : A ⊗ M₂ ⟶ M₂) (ha : μ[A] ▷ M₂ ≫ a = (α_ A A M₂).hom ≫ A ◁ a ≫ a) :
    ((α_ M₁ A M₂).hom ≫ M₁ ◁ a) ≫ section' A e M₁ a ≫ r ▷ M₂ = sandwich A s r a := by
  have hX : a ≫ (λ_ M₂).inv ≫ e ▷ M₂ ≫ (α_ A A M₂).hom ≫ A ◁ a = (λ_ _).inv ≫
      e ▷ (A ⊗ M₂) ≫ (α_ A A (A ⊗ M₂)).hom ≫ A ◁ ((α_ A A M₂).inv ≫ μ[A] ▷ M₂) ≫ A ◁ a := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, ha, Iso.inv_hom_id_assoc,
      MonoidalCategory.whiskerLeft_comp, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc]
  rw [section', Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hX]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whiskerLeft_whiskerLeft_comp_whiskerRight, sandwich, ← hsr]
  monoidal

/-- The coequalizing identity `f ≫ q = g ≫ q` for `q = t ≫ f`, for any separability morphism,
any associative right action `r` on `M₁` and any associative left action `a` on `M₂`. -/
theorem section_condition (A : C) [MonObj A] (s : A ⟶ A ⊗ A) (hs : IsSeparability A s)
    {M₁ M₂ : C} (r : M₁ ⊗ A ⟶ M₁) (hr : M₁ ◁ μ[A] ≫ r = (α_ M₁ A A).inv ≫ r ▷ A ≫ r)
    (a : A ⊗ M₂ ⟶ M₂) (ha : μ[A] ▷ M₂ ≫ a = (α_ A A M₂).hom ≫ A ◁ a ≫ a) :
    r ▷ M₂ ≫ section' A (η[A] ≫ s) M₁ a ≫ r ▷ M₂ =
      ((α_ M₁ A M₂).hom ≫ M₁ ◁ a) ≫ section' A (η[A] ≫ s) M₁ a ≫ r ▷ M₂ :=
  (pairL_section_pairL A s _ (sep_eq_left A s hs) r hr a).trans
    (pairR_section_pairL A s _ (sep_eq_right A s hs) r a ha).symm

/-- Smallest case `A = 𝟙`: `λ⁻¹` splits `μ = λ` as a bimodule map, so the hypothesis `hs` of
`section_condition` is satisfiable there. -/
theorem isSeparability_unit : IsSeparability (𝟙_ C) (λ_ (𝟙_ C)).inv := by
  refine ⟨?_, ?_, ?_⟩
  · change (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom = 𝟙 _
    exact Iso.inv_hom_id _
  · change (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv =
      𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).inv ≫ (λ_ (𝟙_ C)).hom ▷ 𝟙_ C
    monoidal
  · change (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv =
      (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom
    monoidal

/-- Smallest case `A = 𝟙`, `r = ρ`, `a = λ`: all hypotheses of `section_condition` hold. -/
theorem section_condition_unit (M₁ M₂ : C) :
    (ρ_ M₁).hom ▷ M₂ ≫ section' (𝟙_ C) (η[𝟙_ C] ≫ (λ_ (𝟙_ C)).inv) M₁ (λ_ M₂).hom ≫
        (ρ_ M₁).hom ▷ M₂ =
      ((α_ M₁ (𝟙_ C) M₂).hom ≫ M₁ ◁ (λ_ M₂).hom) ≫
        section' (𝟙_ C) (η[𝟙_ C] ≫ (λ_ (𝟙_ C)).inv) M₁ (λ_ M₂).hom ≫ (ρ_ M₁).hom ▷ M₂ :=
  section_condition (𝟙_ C) _ isSeparability_unit (ρ_ M₁).hom
    (by change M₁ ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ M₁).hom = _; monoidal) (λ_ M₂).hom
    (by change (λ_ (𝟙_ C)).hom ▷ M₂ ≫ (λ_ M₂).hom = _; monoidal)

end CategoryTheory.SeparableSplit
