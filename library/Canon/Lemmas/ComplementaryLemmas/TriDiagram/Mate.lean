import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Mates of squares that begin with a counit

Let `l₁ ⊣ r₁`, `l₂ ⊣ r₂` and `l₃ ⊣ r₃`. A square `θ : l₂ ∘ g → h ∘ l₁` can be extended by the counit
`l₃ ∘ r₃ → id` to a square `(l₂ ∘ l₃) ∘ (r₃ ∘ g) → h ∘ l₁`. Its mate is the mate of `θ`, followed by
`r₃`, so it is invertible when the mate of `θ` is.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas.TriDiagram

variable {B : Type u} [Bicategory.{w, v} B] {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d}
  {r₁ : d ⟶ c} {l₂ : e ⟶ f} {r₂ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- The mate of a square after precomposition with a 2-morphism on its left side. -/
theorem mateEquiv_whiskerRight {g' : c ⟶ e} (i : g' ⟶ g) (θ : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂ (i ▷ l₂ ≫ θ) = r₁ ◁ i ≫ mateEquiv adj₁ adj₂ θ := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ (g' ◁ adj₂.unit ≫ i ▷ (l₂ ≫ r₂)) ⊗≫ r₁ ◁ θ ▷ r₂ ⊗≫
          adj₁.counit ▷ h ▷ r₂ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- The mate of a square after precomposition with a 2-morphism of left adjoints. -/
theorem mateEquiv_whiskerLeft {l₂' : e ⟶ f} {r₂' : f ⟶ e} (adj₂' : l₂' ⊣ r₂') (j : l₂' ⟶ l₂)
    (θ : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂' (g ◁ j ≫ θ) =
      mateEquiv adj₁ adj₂ θ ≫ h ◁ conjugateEquiv adj₂ adj₂' j := by
  have key := mateEquiv_vcomp adj₁ adj₂ adj₂' θ ((λ_ _).hom ≫ j ≫ (ρ_ _).inv)
  have h₁ : mateEquiv adj₁ adj₂' (g ◁ j ≫ θ) = r₁ ◁ (ρ_ g).inv ≫ mateEquiv adj₁ adj₂'
      (leftAdjointSquare.vcomp θ ((λ_ _).hom ≫ j ≫ (ρ_ _).inv)) ≫ (ρ_ h).hom ▷ r₂' := by
    rw [mateEquiv_apply', mateEquiv_apply', leftAdjointSquare.vcomp]
    bicategory
  rw [h₁, key, rightAdjointSquare.vcomp, conjugateEquiv_apply]
  bicategory

/-- The mate of a square that begins with the counit of an adjunction `l₃ ⊣ r₃` is the mate of the
square, followed by `r₃`. -/
theorem mateEquiv_counit {x : B} {l₃ : x ⟶ e} {r₃ : e ⟶ x} (adj₃ : l₃ ⊣ r₃)
    (θ : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ (adj₃.comp adj₂) ((α_ g r₃ (l₃ ≫ l₂)).hom ≫
      g ◁ ((α_ r₃ l₃ l₂).inv ≫ adj₃.counit ▷ l₂ ≫ (λ_ l₂).hom) ≫ θ) =
        (α_ r₁ g r₃).inv ≫ mateEquiv adj₁ adj₂ θ ▷ r₃ ≫ (α_ h r₂ r₃).hom := by
  rw [mateEquiv_apply', mateEquiv_apply', Adjunction.comp_unit, Adjunction.compUnit]
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ r₃ ◁ adj₃.unit ⊗≫
          r₁ ◁ g ◁ ((r₃ ≫ l₃) ◁ adj₂.unit ≫ adj₃.counit ▷ (l₂ ≫ r₂)) ▷ r₃ ⊗≫
            r₁ ◁ θ ▷ r₂ ▷ r₃ ⊗≫ adj₁.counit ▷ h ▷ r₂ ▷ r₃ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ rightZigzag adj₃.unit adj₃.counit ⊗≫ r₁ ◁ g ◁ adj₂.unit ▷ r₃ ⊗≫
            r₁ ◁ θ ▷ r₂ ▷ r₃ ⊗≫ adj₁.counit ▷ h ▷ r₂ ▷ r₃ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj₃.right_triangle]
      bicategory

/-- If the mate of a square is invertible, so is the mate of the square that begins with the counit
of an adjunction `l₃ ⊣ r₃`, up to isomorphisms `g' ≅ r₃ ∘ g` and `l' ≅ l₂ ∘ l₃`. -/
theorem isIso_mateEquiv_counit {x : B} {l₃ : x ⟶ e} {r₃ : e ⟶ x} (adj₃ : l₃ ⊣ r₃)
    {g' : c ⟶ x} {l' : x ⟶ f} {r' : f ⟶ x} (adj' : l' ⊣ r') (i : g' ≅ g ≫ r₃) (j : l' ≅ l₃ ≫ l₂)
    {θ : g ≫ l₂ ⟶ l₁ ≫ h} (hθ : IsIso (mateEquiv adj₁ adj₂ θ)) :
    IsIso (mateEquiv adj₁ adj' (i.hom ▷ l' ≫ (g ≫ r₃) ◁ j.hom ≫ (α_ g r₃ (l₃ ≫ l₂)).hom ≫
      g ◁ ((α_ r₃ l₃ l₂).inv ≫ adj₃.counit ▷ l₂ ≫ (λ_ l₂).hom) ≫ θ)) := by
  rw [mateEquiv_whiskerRight, mateEquiv_whiskerLeft adj₁ (adj₃.comp adj₂), mateEquiv_counit]
  infer_instance

end ComplementaryLemmas.TriDiagram
