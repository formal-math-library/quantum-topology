/-
Exact pairings read through chosen comparisons with tensor products.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Exact pairings read through comparisons of tensor products

Let objects `U`, `T`, `T'`, `P`, `Q` of a monoidal category be compared by isomorphisms with the
unit, with `Y ⊗ X`, `X ⊗ Y` and the two threefold products, compatibly with the associator and
the unitors, and let `r : T ⟶ U` and `s : U ⟶ T'` be morphisms. If `f` and `g` are the morphisms
that `Y ◁ s` and `r ▷ Y` become on `P` and `f ≫ g = 𝟙 Y`, and likewise at `X`, then `r` and `s`
become the evaluation and the coevaluation of an exact pairing of `X` and `Y`.

## Main results

* `FieldTheoryResults.exists_exactPairing_of_comparisons`
-/

open CategoryTheory MonoidalCategory

namespace FieldTheoryResults

universe v u

variable {W : Type u} [Category.{v} W] [MonoidalCategory W] {X Y U T T' P Q : W}
  (e : 𝟙_ W ≅ U) (m : Y ⊗ X ≅ T) (m' : X ⊗ Y ≅ T') (r : T ⟶ U) (s : U ⟶ T')

/-- The zigzag at the second object is the composite on the threefold product. -/
theorem zigzag_second_of_comparisons (ρ : Y ⊗ U ≅ Y) (κ : U ⊗ Y ≅ Y) (π : T ⊗ Y ≅ P)
    (π' : Y ⊗ T' ≅ P) {f : Y ⟶ P} {g : P ⟶ Y}
    (hρ : Y ◁ e.hom ≫ ρ.hom = (ρ_ Y).hom) (hκ : e.hom ▷ Y ≫ κ.hom = (λ_ Y).hom)
    (hα : m.hom ▷ Y ≫ π.hom = (α_ Y X Y).hom ≫ Y ◁ m'.hom ≫ π'.hom)
    (hf : Y ◁ s ≫ π'.hom = ρ.hom ≫ f) (hg : r ▷ Y ≫ κ.hom = π.hom ≫ g) :
    Y ◁ (e.hom ≫ s ≫ m'.inv) ≫ (α_ Y X Y).inv ≫ (m.hom ≫ r ≫ e.inv) ▷ Y =
      (ρ_ Y).hom ≫ (f ≫ g) ≫ (λ_ Y).inv := by
  have h₁ : Y ◁ s ≫ Y ◁ m'.inv ≫ (α_ Y X Y).inv ≫ m.hom ▷ Y = ρ.hom ≫ f ≫ π.inv := by
    have h : m.hom ▷ Y = (α_ Y X Y).hom ≫ Y ◁ m'.hom ≫ π'.hom ≫ π.inv := by
      rw [← reassoc_of% hα, Iso.hom_inv_id, Category.comp_id]
    rw [h]
    simp [reassoc_of% hf]
  have h₂ : r ▷ Y = π.hom ≫ g ≫ κ.inv := by
    rw [← reassoc_of% hg, Iso.hom_inv_id, Category.comp_id]
  have h₃ : κ.inv ≫ e.inv ▷ Y = (λ_ Y).inv := by
    rw [← cancel_epi (λ_ Y).hom, Iso.hom_inv_id, ← hκ]
    simp
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h₁, h₂]
  simp [reassoc_of% hρ, h₃]

/-- The zigzag at the first object is the composite on the threefold product. -/
theorem zigzag_first_of_comparisons (κ : U ⊗ X ≅ X) (ρ : X ⊗ U ≅ X) (π : T' ⊗ X ≅ Q)
    (π' : X ⊗ T ≅ Q) {f : X ⟶ Q} {g : Q ⟶ X}
    (hκ : e.hom ▷ X ≫ κ.hom = (λ_ X).hom) (hρ : X ◁ e.hom ≫ ρ.hom = (ρ_ X).hom)
    (hα : m'.hom ▷ X ≫ π.hom = (α_ X Y X).hom ≫ X ◁ m.hom ≫ π'.hom)
    (hf : s ▷ X ≫ π.hom = κ.hom ≫ f) (hg : X ◁ r ≫ ρ.hom = π'.hom ≫ g) :
    (e.hom ≫ s ≫ m'.inv) ▷ X ≫ (α_ X Y X).hom ≫ X ◁ (m.hom ≫ r ≫ e.inv) =
      (λ_ X).hom ≫ (f ≫ g) ≫ (ρ_ X).inv := by
  have h₁ : s ▷ X ≫ m'.inv ▷ X ≫ (α_ X Y X).hom ≫ X ◁ m.hom = κ.hom ≫ f ≫ π'.inv := by
    have h : (α_ X Y X).hom ≫ X ◁ m.hom = m'.hom ▷ X ≫ π.hom ≫ π'.inv := by
      rw [reassoc_of% hα, Iso.hom_inv_id, Category.comp_id]
    rw [h]
    simp [reassoc_of% hf]
  have h₂ : X ◁ r = π'.hom ≫ g ≫ ρ.inv := by
    rw [← reassoc_of% hg, Iso.hom_inv_id, Category.comp_id]
  have h₃ : ρ.inv ≫ X ◁ e.inv = (ρ_ X).inv := by
    rw [← cancel_epi (ρ_ X).hom, Iso.hom_inv_id, ← hρ]
    simp
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h₁, h₂]
  simp [reassoc_of% hκ, h₃]

/-- **Exact pairings from comparisons.** If both composites on the threefold products are
identities, the two morphisms become the evaluation and the coevaluation of an exact pairing. -/
theorem exists_exactPairing_of_comparisons
    (hY : ∃ (P : W) (ρ : Y ⊗ U ≅ Y) (κ : U ⊗ Y ≅ Y) (π : T ⊗ Y ≅ P) (π' : Y ⊗ T' ≅ P)
      (f : Y ⟶ P) (g : P ⟶ Y), Y ◁ e.hom ≫ ρ.hom = (ρ_ Y).hom ∧
        e.hom ▷ Y ≫ κ.hom = (λ_ Y).hom ∧
        m.hom ▷ Y ≫ π.hom = (α_ Y X Y).hom ≫ Y ◁ m'.hom ≫ π'.hom ∧
        Y ◁ s ≫ π'.hom = ρ.hom ≫ f ∧ r ▷ Y ≫ κ.hom = π.hom ≫ g ∧ f ≫ g = 𝟙 Y)
    (hX : ∃ (Q : W) (κ : U ⊗ X ≅ X) (ρ : X ⊗ U ≅ X) (π : T' ⊗ X ≅ Q) (π' : X ⊗ T ≅ Q)
      (f : X ⟶ Q) (g : Q ⟶ X), e.hom ▷ X ≫ κ.hom = (λ_ X).hom ∧
        X ◁ e.hom ≫ ρ.hom = (ρ_ X).hom ∧
        m'.hom ▷ X ≫ π.hom = (α_ X Y X).hom ≫ X ◁ m.hom ≫ π'.hom ∧
        s ▷ X ≫ π.hom = κ.hom ≫ f ∧ X ◁ r ≫ ρ.hom = π'.hom ≫ g ∧ f ≫ g = 𝟙 X) :
    ∃ p : ExactPairing X Y,
      p.coevaluation' = e.hom ≫ s ≫ m'.inv ∧ p.evaluation' = m.hom ≫ r ≫ e.inv := by
  obtain ⟨P, ρ, κ, π, π', f, g, hρ, hκ, hα, hf, hg, hfg⟩ := hY
  obtain ⟨Q, κ₂, ρ₂, π₂, π₂', f₂, g₂, hκ₂, hρ₂, hα₂, hf₂, hg₂, hfg₂⟩ := hX
  refine ⟨{ coevaluation' := e.hom ≫ s ≫ m'.inv
            evaluation' := m.hom ≫ r ≫ e.inv
            coevaluation_evaluation' := ?_
            evaluation_coevaluation' := ?_ }, rfl, rfl⟩
  · rw [zigzag_second_of_comparisons e m m' r s ρ κ π π' hρ hκ hα hf hg, hfg, Category.id_comp]
  · rw [zigzag_first_of_comparisons e m m' r s κ₂ ρ₂ π₂ π₂' hκ₂ hρ₂ hα₂ hf₂ hg₂, hfg₂,
      Category.id_comp]

end FieldTheoryResults
