/-
Monoidal structures on a functor with the same tensorators.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Monoidal structures on a functor with the same tensorators

The unit comparison map of a strong monoidal functor is determined by its tensorators, so a
strong monoidal structure, and a braided one, is determined by the maps
`F X ⊗ F Y ⟶ F (X ⊗ Y)`.

## Main results

* `CategoryTheory.Functor.Monoidal.ext_of_μ`, `CategoryTheory.Functor.Braided.ext_of_μ`.
-/

namespace CategoryTheory.Functor

open MonoidalCategory

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

/-- Two strong monoidal structures on a functor with the same tensorators are equal. -/
theorem Monoidal.ext_of_μ {m m' : F.Monoidal}
    (h : ∀ X Y : C, m.toLaxMonoidal.μ X Y = m'.toLaxMonoidal.μ X Y) : m = m' := by
  refine Monoidal.toLaxMonoidal_injective F (LaxMonoidal.ext ?_ (funext₂ h))
  have h₁ := m.toLaxMonoidal.right_unitality (𝟙_ C)
  have h₂ := m'.toLaxMonoidal.right_unitality (𝟙_ C)
  have hi : IsIso (m'.toLaxMonoidal.μ (𝟙_ C) (𝟙_ C)) :=
    ⟨m'.toOplaxMonoidal.δ _ _, m'.μ_δ _ _, m'.δ_μ _ _⟩
  rw [h₁, h, cancel_mono] at h₂
  have hε : IsIso m'.toLaxMonoidal.ε := ⟨m'.toOplaxMonoidal.η, m'.ε_η, m'.η_ε⟩
  have h₃ := congrArg (fun f => m'.toLaxMonoidal.ε ▷ 𝟙_ D ≫ f) h₂
  simp only [← whisker_exchange] at h₃
  have hw : IsIso (m'.toLaxMonoidal.ε ▷ F.obj (𝟙_ C)) := inferInstance
  rw [cancel_mono] at h₃
  simpa only [id_whiskerLeft, cancel_epi, cancel_mono] using h₃

variable [BraidedCategory C] [BraidedCategory D]

/-- Two braided strong monoidal structures on a functor with the same tensorators are equal. -/
theorem Braided.ext_of_μ {m m' : F.Braided}
    (h : ∀ X Y : C, m.toLaxMonoidal.μ X Y = m'.toLaxMonoidal.μ X Y) : m = m' :=
  Braided.toMonoidal_injective F (Monoidal.ext_of_μ h)

end CategoryTheory.Functor
