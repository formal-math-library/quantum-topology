/-
The cells of two circles along an equivalence of categories of 1-morphisms.
-/
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# The cells of two circles at conjugated labels

When the loops of two circles compose as pairs, span the cells of a slab and those into its cut,
and fix the latter on the first circle, so do their images under an additive full functor which
takes multiples to multiples, at labels isomorphic to the images: as when the marks of the slab are
identified differently.

* `FusionFieldTheory.Handles.Tower.pairCells_map`: **the cells at the images.**
-/

open CategoryTheory

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {k : Type*} [Field k] {C D : Type*} [Category C] [Category D] [Preadditive C]
  [Preadditive D] [Linear k C] [Linear k D] (F : C ⥤ D) [F.Full] [F.Additive]
  (hF : ∃ σ : k → k, ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = σ r • F.map f)
  {G : Type*} [Group G] [Fintype G] {b e₁ : C} {M : G → G → (b ⟶ b)} {L : b ⟶ e₁}

include hF in
/-- **The cells at the images.** The facts on the loops of two circles pass along an additive full
functor which takes multiples to multiples to labels isomorphic to the images. -/
theorem pairCells_map (hM : ∀ g h g' h', M g h ≫ M g' h' = M (g * g') (h * h'))
    (hspan : ∀ φ : b ⟶ e₁, ∃ a : G → G → k, φ = ∑ g, ∑ h, a g h • (M g h ≫ L)) {b' e₁' : D}
    (i : b' ≅ F.obj b) (i₁ : e₁' ≅ F.obj e₁) :
    let M' := fun g h => i.hom ≫ F.map (M g h) ≫ i.inv
    (∀ g h g' h', M' g h ≫ M' g' h' = M' (g * g') (h * h')) ∧
    (∀ φ : b' ⟶ e₁', ∃ a : G → G → k,
      φ = ∑ g, ∑ h, a g h • (M' g h ≫ i.hom ≫ F.map L ≫ i₁.inv)) ∧
    ∀ {e₀ : C}, (∃ Γ : b ⟶ e₀, ∀ φ : b ⟶ e₀, ∃ a : G → k, φ = ∑ h, a h • (M 1 h ≫ Γ)) →
      (∀ g (φ : b ⟶ e₀), M g 1 ≫ φ = φ) → ∀ {e₀' : D}, (e₀' ≅ F.obj e₀) →
        (∃ Γ : b' ⟶ e₀', ∀ φ : b' ⟶ e₀', ∃ a : G → k, φ = ∑ h, a h • (M' 1 h ≫ Γ)) ∧
        ∀ g (φ : b' ⟶ e₀'), M' g 1 ≫ φ = φ := by
  intro M'
  obtain ⟨τ, hτ⟩ := hF
  have lift : ∀ {e : C} {e' : D} (j : e' ≅ F.obj e) (φ : b' ⟶ e'),
      ∃ ψ : b ⟶ e, φ = i.hom ≫ F.map ψ ≫ j.inv := fun j φ =>
    ⟨F.preimage (i.inv ≫ φ ≫ j.hom), by simp⟩
  have step : ∀ {e : C} {e' : D} (j : e' ≅ F.obj e) g h (ψ : b ⟶ e),
      M' g h ≫ i.hom ≫ F.map ψ ≫ j.inv = i.hom ≫ F.map (M g h ≫ ψ) ≫ j.inv := fun j g h ψ => by
    simp [M']
  refine ⟨fun g h g' h' => by simp [M', ← hM g h g' h'], fun φ => ?_, ?_⟩
  · obtain ⟨ψ, rfl⟩ := lift i₁ φ
    obtain ⟨a, rfl⟩ := hspan ψ
    refine ⟨fun g h => τ (a g h), ?_⟩
    simp [step, Preadditive.comp_sum, Preadditive.sum_comp, F.map_sum, hτ]
  · rintro e₀ ⟨Γ, hΓ⟩ hfix e₀' j
    refine ⟨⟨i.hom ≫ F.map Γ ≫ j.inv, fun φ => ?_⟩, fun g φ => ?_⟩
    · obtain ⟨ψ, rfl⟩ := lift j φ
      obtain ⟨a, rfl⟩ := hΓ ψ
      refine ⟨fun h => τ (a h), ?_⟩
      simp [step, Preadditive.comp_sum, Preadditive.sum_comp, F.map_sum, hτ]
    · obtain ⟨ψ, rfl⟩ := lift j φ
      rw [step, hfix]

end FusionFieldTheory.Handles.Tower
