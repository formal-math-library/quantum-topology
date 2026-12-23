import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Morphisms of adjoint equivalences: one compatibility implies the other

For adjunctions `l ⊣ r` and `l' ⊣ r'` between the same objects of a bicategory and 2-cells
`f : l ⟶ l'`, `g : r ⟶ r'`, compatibility with the units says that `g` is a retraction of the
conjugate of `f`, and compatibility with the counits that it is a section.  When the units and
counits are invertible the two conditions are equivalent.
-/

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {l l' : a ⟶ b} {r r' : b ⟶ a}

/-- The adjunction `r ⊣ l` whose unit and counit are the inverses of the counit and unit of an
adjunction `l ⊣ r` in which both are invertible. -/
@[simps]
noncomputable def reverse (adj : l ⊣ r) [IsIso adj.unit] [IsIso adj.counit] : r ⊣ l where
  unit := inv adj.counit
  counit := inv adj.unit
  left_triangle := by
    have h : rightZigzagIso (asIso adj.unit) (asIso adj.counit) = ρ_ r ≪≫ (λ_ r).symm :=
      Iso.ext (by simp)
    have h' := congrArg Iso.inv h
    rw [rightZigzagIso_inv] at h'
    simpa using h'
  right_triangle := by
    have h : leftZigzagIso (asIso adj.unit) (asIso adj.counit) = λ_ l ≪≫ (ρ_ l).symm :=
      Iso.ext (by simp)
    have h' := congrArg Iso.inv h
    rw [leftZigzagIso_inv] at h'
    simpa using h'

variable (adj : l ⊣ r) (adj' : l' ⊣ r') (f : l ⟶ l') (g : r ⟶ r')

/-- Compatibility of `(f, g)` with the units says that `g` is a retraction of the conjugate
of `f`. -/
theorem unit_comp_iff_conjugateEquiv_comp :
    adj.unit ≫ (f ▷ r ≫ l' ◁ g) = adj'.unit ↔ conjugateEquiv adj' adj f ≫ g = 𝟙 r' := by
  have key : conjugateEquiv adj' adj f ≫ g =
      (ρ_ r').inv ≫ adj'.homEquiv₁ (adj.unit ≫ (f ▷ r ≫ l' ◁ g)) := by
    rw [conjugateEquiv_apply', homEquiv₁_apply]
    calc
      _ = 𝟙 _ ⊗≫ r' ◁ adj.unit ⊗≫ r' ◁ f ▷ r ⊗≫ (adj'.counit ▷ r ≫ (𝟙 b) ◁ g) ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [← whisker_exchange]
        bicategory
  have unit' : adj'.homEquiv₁ adj'.unit = (ρ_ r').hom := by
    rw [homEquiv₁_apply]
    have := adj'.right_triangle
    dsimp only [rightZigzag] at this
    calc
      _ = (r' ◁ adj'.unit ⊗≫ adj'.counit ▷ r') ≫ (λ_ r').hom := by bicategory
      _ = _ := by rw [this]; bicategory
  rw [key]
  constructor
  · intro h
    rw [h, unit']
    simp
  · intro h
    apply adj'.homEquiv₁.injective
    rw [unit', ← cancel_epi (ρ_ r').inv, h]
    simp

/-- Compatibility of `(f, g)` with the counits says that `g` is a section of the conjugate
of `f`. -/
theorem comp_counit_iff_comp_conjugateEquiv :
    (g ▷ l ≫ r' ◁ f) ≫ adj'.counit = adj.counit ↔ g ≫ conjugateEquiv adj' adj f = 𝟙 r := by
  have key : g ≫ conjugateEquiv adj' adj f =
      adj.homEquiv₂ ((g ▷ l ≫ r' ◁ f) ≫ adj'.counit) ≫ (λ_ r).hom := by
    rw [conjugateEquiv_apply', homEquiv₂_apply]
    calc
      _ = 𝟙 _ ⊗≫ (g ▷ 𝟙 a ≫ r' ◁ adj.unit) ⊗≫ r' ◁ f ▷ r ⊗≫ adj'.counit ▷ r ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [← whisker_exchange]
        bicategory
  have counit' : adj.homEquiv₂ adj.counit = (λ_ r).inv := by
    rw [homEquiv₂_apply]
    have := adj.right_triangle
    dsimp only [rightZigzag] at this
    calc
      _ = (ρ_ r).inv ≫ (r ◁ adj.unit ⊗≫ adj.counit ▷ r) := by bicategory
      _ = _ := by rw [this]; bicategory
  rw [key]
  constructor
  · intro h
    rw [h, counit']
    simp
  · intro h
    apply adj.homEquiv₂.injective
    rw [counit', ← cancel_mono (λ_ r).hom, h]
    simp

variable [IsIso adj.unit] [IsIso adj.counit] [IsIso adj'.unit] [IsIso adj'.counit]

/-- Compatibility with the units is compatibility with the counits of the reversed
adjunctions. -/
theorem unit_comp_iff_reverse :
    adj.unit ≫ (f ▷ r ≫ l' ◁ g) = adj'.unit ↔
      (f ▷ r ≫ l' ◁ g) ≫ adj'.reverse.counit = adj.reverse.counit := by
  simp only [reverse_counit, IsIso.comp_inv_eq, IsIso.eq_inv_comp]

/-- Compatibility with the counits is compatibility with the units of the reversed
adjunctions. -/
theorem comp_counit_iff_reverse :
    (g ▷ l ≫ r' ◁ f) ≫ adj'.counit = adj.counit ↔
      adj.reverse.unit ≫ (g ▷ l ≫ r' ◁ f) = adj'.reverse.unit := by
  simp only [reverse_unit, IsIso.inv_comp_eq, IsIso.eq_comp_inv]

/-- For adjunctions with invertible units and counits, a pair of 2-cells compatible with the
units is compatible with the counits, and conversely. -/
theorem unit_comp_iff_comp_counit :
    adj.unit ≫ (f ▷ r ≫ l' ◁ g) = adj'.unit ↔
      (g ▷ l ≫ r' ◁ f) ≫ adj'.counit = adj.counit := by
  constructor
  · intro h
    have h₁ := (unit_comp_iff_conjugateEquiv_comp adj adj' f g).1 h
    have h₂ := (comp_counit_iff_comp_conjugateEquiv adj.reverse adj'.reverse g f).1
      ((unit_comp_iff_reverse adj adj' f g).1 h)
    have h₃ : conjugateEquiv adj adj' (conjugateEquiv adj'.reverse adj.reverse g) ≫
        conjugateEquiv adj' adj f = 𝟙 r := by
      rw [conjugateEquiv_comp, h₂, conjugateEquiv_id]
    rw [comp_counit_iff_comp_conjugateEquiv]
    have h₄ : conjugateEquiv adj adj' (conjugateEquiv adj'.reverse adj.reverse g) = g := by
      calc
        _ = conjugateEquiv adj adj' (conjugateEquiv adj'.reverse adj.reverse g) ≫
            (conjugateEquiv adj' adj f ≫ g) := by rw [h₁, Category.comp_id]
        _ = g := by rw [← Category.assoc, h₃, Category.id_comp]
    rw [← h₄]
    exact h₃
  · intro h
    have h₁ := (comp_counit_iff_comp_conjugateEquiv adj adj' f g).1 h
    have h₂ := (unit_comp_iff_conjugateEquiv_comp adj.reverse adj'.reverse g f).1
      ((comp_counit_iff_reverse adj adj' f g).1 h)
    have h₃ : conjugateEquiv adj' adj f ≫
        conjugateEquiv adj adj' (conjugateEquiv adj'.reverse adj.reverse g) = 𝟙 r' := by
      rw [conjugateEquiv_comp, h₂, conjugateEquiv_id]
    rw [unit_comp_iff_conjugateEquiv_comp]
    have h₄ : conjugateEquiv adj adj' (conjugateEquiv adj'.reverse adj.reverse g) = g := by
      calc
        _ = (g ≫ conjugateEquiv adj' adj f) ≫
            conjugateEquiv adj adj' (conjugateEquiv adj'.reverse adj.reverse g) := by
          rw [h₁, Category.id_comp]
        _ = g := by rw [Category.assoc, h₃, Category.comp_id]
    rw [← h₄]
    exact h₃

end CategoryTheory.Bicategory.Adjunction
