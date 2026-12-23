import Canon.CategoryTheory.Monoidal.Fusion.ProjectiveCentralizer

namespace ProjectiveCentralizerSingleton

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
  CategoryTheory.BraidedCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- For simple `X` and `Y`: `Y` lies in the projective centralizer of `{X}` if and only if
`c_{Y,X} ∘ c_{X,Y} = λ · id_{X ⊗ Y}` for some `λ ∈ kˣ`.
Catalogue: qt-def-projective-centralizer. -/
theorem mem_projectiveCentralizer_singleton_iff {X Y : C} [Simple X] [Simple Y] :
    projectiveCentralizer k (fun Z => Z = X) Y ↔
      ∃ c : kˣ, (β_ X Y).hom ≫ (β_ Y X).hom = (c : k) • 𝟙 (X ⊗ Y) := by
  constructor
  · intro h
    exact h rfl X Y (𝟙 X) (𝟙 Y)
  · rintro ⟨c, hc⟩ X' hX'
    rw [hX']
    intro S T _ _ i _ j _
    have hi : IsIso i := isIso_of_mono_of_nonzero fun h0 =>
      id_nonzero S ((cancel_mono i).1 (by simp [h0]))
    have hj : IsIso j := isIso_of_mono_of_nonzero fun h0 =>
      id_nonzero T ((cancel_mono j).1 (by simp [h0]))
    have hn : (i ⊗ₘ j) ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) =
        ((β_ S T).hom ≫ (β_ T S).hom) ≫ (i ⊗ₘ j) := by
      simp only [braiding_naturality_assoc, braiding_naturality, Category.assoc]
    rw [hc, Linear.comp_smul, Category.comp_id] at hn
    refine ⟨c, ?_⟩
    rw [← cancel_mono (i ⊗ₘ j), Linear.smul_comp, Category.id_comp]
    exact hn.symm

end ProjectiveCentralizerSingleton
