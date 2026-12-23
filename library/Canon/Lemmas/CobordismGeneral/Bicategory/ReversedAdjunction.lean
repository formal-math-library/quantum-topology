import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjoints of a unit and a counit

In a 3-category the 2-morphisms of an adjunction may themselves have right adjoints.  In the
homotopy bicategory only the relation of being right adjoint is left of these: it is functional,
turns composites around, commutes with whiskering and sends an invertible 2-morphism to its
inverse.  Under a relation with these properties the adjoints of the unit and the counit of
`f ⊣ g` are the counit and the unit of an adjunction `g ⊣ f`.

## Main definitions and results

* `CobordismGeneral.Values.AdjointRelation`: a relation between opposite 2-morphisms with
  these properties.
* `CobordismGeneral.Values.AdjointRelation.exists_adjunction`: the reversed adjunction.
-/

universe w v u

open CategoryTheory
open scoped CategoryTheory.Bicategory

namespace CobordismGeneral.Values

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

variable (B) in
/-- A relation between 2-morphisms in opposite directions which behaves as that of being the
right adjoint in a hom 2-category. -/
structure AdjointRelation where
  /-- The second 2-morphism is right adjoint to the first. -/
  rel : ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) → (g ⟶ f) → Prop
  /-- Right adjoints are unique. -/
  unique : ∀ {a b : B} {f g : a ⟶ b} {α : f ⟶ g} {β β' : g ⟶ f},
    rel α β → rel α β' → β = β'
  /-- An invertible 2-morphism has its inverse as right adjoint. -/
  iso : ∀ {a b : B} {f g : a ⟶ b} (e : f ≅ g), rel e.hom e.inv
  /-- Right adjoints of a composite compose the other way around. -/
  comp : ∀ {a b : B} {f g h : a ⟶ b} {α : f ⟶ g} {α' : g ⟶ h} {β : g ⟶ f} {β' : h ⟶ g},
    rel α β → rel α' β' → rel (α ≫ α') (β' ≫ β)
  /-- Whiskering on the left keeps right adjoints. -/
  whiskerLeft : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {α : g ⟶ h} {β : h ⟶ g},
    rel α β → rel (f ◁ α) (f ◁ β)
  /-- Whiskering on the right keeps right adjoints. -/
  whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} (h : b ⟶ c) {α : f ⟶ g} {β : g ⟶ f},
    rel α β → rel (α ▷ h) (β ▷ h)

namespace AdjointRelation

variable {R : AdjointRelation B}

/-- A composite with a coherence isomorphism in the middle, turned around. -/
theorem bicategoricalComp {a b : B} {p q q' r : a ⟶ b} (e : q ≅ q') {α : p ⟶ q} {α' : q' ⟶ r}
    {β : q ⟶ p} {β' : r ⟶ q'} (h : R.rel α β) (h' : R.rel α' β') :
    R.rel (α ≫ e.hom ≫ α') (β' ≫ e.inv ≫ β) := by
  simpa only [Category.assoc] using R.comp h (R.comp (R.iso e) h')

/-- **The reversed adjunction.**  If the unit and the counit of `f ⊣ g` have right adjoints, then
these are the counit and the unit of an adjunction `g ⊣ f`. -/
theorem exists_adjunction {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : CategoryTheory.Bicategory.Adjunction f g) {η' : f ≫ g ⟶ 𝟙 a} {ε' : 𝟙 b ⟶ g ≫ f}
    (hη : R.rel adj.unit η') (hε : R.rel adj.counit ε') :
    ∃ adj' : CategoryTheory.Bicategory.Adjunction g f, adj'.unit = ε' ∧ adj'.counit = η' := by
  refine ⟨⟨ε', η', ?_, ?_⟩, rfl, rfl⟩
  · have h₁ := R.bicategoricalComp (α_ g f g).symm (R.whiskerLeft g hη) (R.whiskerRight g hε)
    have h₂ : R.rel (g ◁ adj.unit ≫ (α_ g f g).symm.hom ≫ adj.counit ▷ g)
        ((ρ_ g ≪≫ (λ_ g).symm).inv) := by
      have e := adj.right_triangle
      simp only [CategoryTheory.Bicategory.rightZigzag, CategoryTheory.bicategoricalComp] at e
      have h := R.iso (ρ_ g ≪≫ (λ_ g).symm)
      rw [Iso.trans_hom, Iso.symm_hom, ← e] at h
      simpa using h
    have := R.unique h₁ h₂
    simpa [CategoryTheory.Bicategory.leftZigzag, CategoryTheory.bicategoricalComp] using this
  · have h₁ := R.bicategoricalComp (α_ f g f) (R.whiskerRight f hη) (R.whiskerLeft f hε)
    have h₂ : R.rel (adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit)
        ((λ_ f ≪≫ (ρ_ f).symm).inv) := by
      have e := adj.left_triangle
      simp only [CategoryTheory.Bicategory.leftZigzag, CategoryTheory.bicategoricalComp] at e
      have h := R.iso (λ_ f ≪≫ (ρ_ f).symm)
      rw [Iso.trans_hom, Iso.symm_hom, ← e] at h
      simpa using h
    have := R.unique h₁ h₂
    simpa [CategoryTheory.Bicategory.rightZigzag, CategoryTheory.bicategoricalComp] using this

end AdjointRelation

end CobordismGeneral.Values
