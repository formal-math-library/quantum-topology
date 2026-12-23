import Canon.Lemmas.CategoryTheory.ZigzagDual

/-!
# A dual from invertible zigzags

Two morphisms whose zigzags are invertible, not necessarily identities, give an exact pairing of
the same two objects: correct the coevaluation on one side, or equally on the other.

## Main results

* `CobordismProgram.HalfDualizableTarget.nonempty_exactPairing_of_isIso_zigzag`
-/

open CategoryTheory MonoidalCategory

namespace CobordismProgram.HalfDualizableTarget

universe v u
variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {X W : D}
  (η : 𝟙_ D ⟶ X ⊗ W) (ε : W ⊗ X ⟶ 𝟙_ D)

/-- The endomorphism of `X` made by the two morphisms. -/
abbrev zigEnd : X ⟶ X :=
  (λ_ X).inv ≫ η ▷ X ≫ (α_ X W X).hom ≫ X ◁ ε ≫ (ρ_ X).hom

/-- An automorphism after the coevaluation comes out of the first zigzag. -/
theorem zigEnd_whiskerRight (c : X ⟶ X) : zigEnd (η ≫ c ▷ W) ε = zigEnd η ε ≫ c :=
  calc zigEnd (η ≫ c ▷ W) ε
      = 𝟙 _ ⊗≫ η ▷ X ⊗≫ (c ▷ (W ⊗ X) ≫ X ◁ ε) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η ▷ X ⊗≫ (X ◁ ε ≫ c ▷ 𝟙_ D) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = zigEnd η ε ≫ c := by monoidal

/-- An automorphism after the coevaluation comes out of the second zigzag. -/
theorem zigzagEnd_whiskerLeft (d : W ⟶ W) :
    zigzagEnd (η ≫ X ◁ d) ε = zigzagEnd η ε ≫ d :=
  calc zigzagEnd (η ≫ X ◁ d) ε
      = 𝟙 _ ⊗≫ W ◁ η ⊗≫ ((W ⊗ X) ◁ d ≫ ε ▷ W) ⊗≫ 𝟙 _ := by rw [zigzagEnd]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ η ⊗≫ (ε ▷ W ≫ 𝟙_ D ◁ d) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = zigzagEnd η ε ≫ d := by rw [zigzagEnd]; monoidal

/-- Either zigzag slides into the other. -/
theorem comp_zigEnd_whiskerRight (η' : 𝟙_ D ⟶ X ⊗ W) :
    η' ≫ zigEnd η ε ▷ W = η ≫ X ◁ zigzagEnd η' ε :=
  calc η' ≫ zigEnd η ε ▷ W
      = 𝟙 _ ⊗≫ (𝟙_ D ◁ η' ≫ η ▷ (X ⊗ W)) ⊗≫ X ◁ ε ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙_ D ≫ (X ⊗ W) ◁ η') ⊗≫ X ◁ ε ▷ W ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = η ≫ X ◁ zigzagEnd η' ε := by rw [zigzagEnd]; monoidal

/-- **Invertible zigzags give a dual.** -/
theorem nonempty_exactPairing_of_isIso_zigzag
    (h₁ : IsIso (η ▷ X ≫ (α_ X W X).hom ≫ X ◁ ε))
    (h₂ : IsIso (W ◁ η ≫ (α_ W X W).inv ≫ ε ▷ W)) : Nonempty (ExactPairing X W) := by
  have ha : IsIso (zigEnd η ε) := by
    rw [show zigEnd η ε = (λ_ X).inv ≫ (η ▷ X ≫ (α_ X W X).hom ≫ X ◁ ε) ≫ (ρ_ X).hom by simp]
    infer_instance
  have hb : IsIso (zigzagEnd η ε) := by
    rw [show zigzagEnd η ε = (ρ_ W).inv ≫ (W ◁ η ≫ (α_ W X W).inv ≫ ε ▷ W) ≫ (λ_ W).hom by
      simp [zigzagEnd]]
    infer_instance
  let η₁ := η ≫ inv (zigEnd η ε) ▷ W
  let η₂ := η ≫ X ◁ inv (zigzagEnd η ε)
  have e₁ : zigEnd η₁ ε = 𝟙 X := (zigEnd_whiskerRight η ε _).trans (IsIso.hom_inv_id _)
  have e₂ : zigzagEnd η₂ ε = 𝟙 W := (zigzagEnd_whiskerLeft η ε _).trans (IsIso.hom_inv_id _)
  have e : η₂ = η₁ := by simpa [e₁, e₂] using comp_zigEnd_whiskerRight η₁ ε η₂
  rw [e] at e₂
  exact ⟨{
    coevaluation' := η₁
    evaluation' := ε
    coevaluation_evaluation' := by
      rw [← cancel_mono (λ_ W).hom, ← cancel_epi (ρ_ W).inv]
      simpa [zigzagEnd] using e₂
    evaluation_coevaluation' := by
      rw [← cancel_mono (ρ_ X).hom, ← cancel_epi (λ_ X).inv]
      simpa using e₁ }⟩

end CobordismProgram.HalfDualizableTarget
