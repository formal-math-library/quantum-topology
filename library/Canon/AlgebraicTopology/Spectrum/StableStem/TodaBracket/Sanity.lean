import Canon.AlgebraicTopology.Spectrum.StableStem.TodaBracket
import Canon.Lemmas.FoundationalLemmas.HigherToda.Composites

/-!
# Tests for the higher Toda brackets

On three arrows the higher bracket is the threefold bracket, and a distinguished triangle gives
`-𝟙`. A bracket of zero arrows contains zero, and a nonempty bracket of any length forces every
composite of two consecutive arrows to vanish.
-/

universe v u

namespace CategoryTheory

open Category Limits

namespace Pretriangulated

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C] [HasZeroObject C]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- On three arrows `X₀ --f--> X₁ --g--> X₂ --h--> X₃`, the higher Toda bracket `⟨f, g, h⟩`
(Hatcher's order) is the 3-fold bracket `todaBracket h g f` (Schwede's order).

Original citation: Hatcher, Algebraic Topology, p. 388.
See more: Christensen, Frankland, Higher Toda brackets and the Adams spectral sequence,
arXiv:1510.09216, Sections 3 and 5.
Catalogue: ht-con-higher-toda-bracket. -/
theorem higherTodaBracket_mk₃ {X₀ X₁ X₂ X₃ : C} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃) :
    higherTodaBracket (ComposableArrows.mk₃ f g h) = todaBracket h g f :=
  rfl

/-- For a distinguished triangle `X --f--> Y --g--> Z --h--> X⟦1⟧`, the higher Toda bracket
`⟨f, g, h⟩ ⊆ (X⟦1⟧ ⟶ X⟦1⟧)` contains `-𝟙`.

Original citation: Hatcher, Algebraic Topology, p. 388.
See more: Christensen, Frankland, Higher Toda brackets and the Adams spectral sequence,
arXiv:1510.09216, Sections 3 and 5.
Catalogue: ht-con-higher-toda-bracket. -/
theorem neg_id_mem_higherTodaBracket_of_distTriang (T : Triangle C) (hT : T ∈ distTriang C) :
    -𝟙 (T.obj₁⟦(1 : ℤ)⟧) ∈ higherTodaBracket (ComposableArrows.mk₃ T.mor₁ T.mor₂ T.mor₃) := by
  refine ⟨_, T.mor₃, -T.mor₁⟦(1 : ℤ)⟧', rot_of_distTriang T hT, 𝟙 _, -𝟙 _, comp_id _, ?_, ?_⟩
  · change (-𝟙 _) ≫ (-T.mor₁⟦(1 : ℤ)⟧') = T.mor₁⟦(1 : ℤ)⟧'
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, id_comp, neg_neg]
  · change -𝟙 (T.obj₁⟦(1 : ℤ)⟧) = (-𝟙 _) ≫ 𝟙 _
    simp only [comp_id]

/-- If the 4-fold bracket `⟨f₁, f₂, f₃, f₄⟩` is nonempty, then `f₁ ≫ f₂ = 0` and `f₃ ≫ f₄ = 0`.

Original citation: Hatcher, Algebraic Topology, p. 388.
See more: Christensen, Frankland, Higher Toda brackets and the Adams spectral sequence,
arXiv:1510.09216, Sections 3 and 5.
Catalogue: ht-con-higher-toda-bracket. -/
theorem comp_eq_zero_of_higherTodaBracket_mk₄_nonempty {X₀ X₁ X₂ X₃ X₄ : C} (f₁ : X₀ ⟶ X₁)
    (f₂ : X₁ ⟶ X₂) (f₃ : X₂ ⟶ X₃) (f₄ : X₃ ⟶ X₄)
    (h : (higherTodaBracket (ComposableArrows.mk₄ f₁ f₂ f₃ f₄)).Nonempty) :
    f₁ ≫ f₂ = 0 ∧ f₃ ≫ f₄ = 0 := by
  obtain ⟨t, E, i, p, hT, a, c, ha, hc, E', i', p', hT', a', c', ha', -, -⟩ := h
  have h₃ : p ≫ f₂⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have h₄ : a ≫ i' = 0 := comp_distTriang_mor_zero₁₂ _ hT'
  change i ≫ a = f₃ at ha
  change c ≫ p = f₁⟦(1 : ℤ)⟧' at hc
  change i' ≫ a' = f₄ at ha'
  refine ⟨?_, ?_⟩
  · apply (shiftFunctor C (1 : ℤ)).map_injective
    rw [Functor.map_comp, Functor.map_zero, ← hc]
    exact (assoc c p _).trans ((congrArg (c ≫ ·) h₃).trans comp_zero)
  · rw [← ha, ← ha']
    exact (assoc i a _).trans ((congrArg (i ≫ ·)
      ((assoc a i' a').symm.trans ((congrArg (· ≫ a') h₄).trans zero_comp))).trans comp_zero)

/-- The 4-fold bracket `⟨0, 0, 0, 0⟩` of four zero maps contains `0`; in particular the 4-fold
bracket is not vacuous.

Original citation: Hatcher, Algebraic Topology, p. 388.
See more: Christensen, Frankland, Higher Toda brackets and the Adams spectral sequence,
arXiv:1510.09216, Sections 3 and 5.
Catalogue: ht-con-higher-toda-bracket. -/
theorem zero_mem_higherTodaBracket_mk₄_zero (X₀ X₁ X₂ X₃ X₄ : C) :
    0 ∈ higherTodaBracket (ComposableArrows.mk₄ (0 : X₀ ⟶ X₁) (0 : X₁ ⟶ X₂) (0 : X₂ ⟶ X₃)
      (0 : X₃ ⟶ X₄)) := by
  obtain ⟨E, i, p, hT⟩ := distinguished_cocone_triangle (0 : X₁ ⟶ X₂)
  obtain ⟨E', i', p', hT'⟩ := distinguished_cocone_triangle (0 : E ⟶ X₃)
  refine ⟨E, i, p, hT, 0, 0, comp_zero, ?_, E', i', p', hT', 0, 0, comp_zero, ?_, ?_⟩
  · change (0 : X₀⟦(1 : ℤ)⟧ ⟶ E) ≫ p = (0 : X₀ ⟶ X₁)⟦(1 : ℤ)⟧'
    simp only [zero_comp, Functor.map_zero]
  · change (0 : X₀⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧ ⟶ E') ≫ p' = (0 : X₀⟦(1 : ℤ)⟧ ⟶ E)⟦(1 : ℤ)⟧'
    simp only [zero_comp, Functor.map_zero]
  · change (0 : X₀⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧ ⟶ X₄) = 0 ≫ 0
    simp only [comp_zero]

/-- A higher Toda bracket of any length is empty unless every two consecutive arrows compose to
zero, the middle composites included. -/
theorem comp_eq_zero_of_higherTodaBracket_nonempty {n : ℕ} (F : ComposableArrows C (n + 3))
    (h : (higherTodaBracket F).Nonempty) (i : ℕ) (hi : i + 2 ≤ n + 3) :
    F.map' i (i + 1) ≫ F.map' (i + 1) (i + 2) = 0 :=
  FoundationalLemmas.HigherToda.comp_eq_zero_of_nonempty F h i hi

/-- The 4-fold bracket is empty when the two middle arrows do not compose to zero. -/
theorem higherTodaBracket_mk₄_eq_empty_of_middle_ne_zero {X₀ X₁ X₂ X₃ X₄ : C} (f₁ : X₀ ⟶ X₁)
    (f₂ : X₁ ⟶ X₂) (f₃ : X₂ ⟶ X₃) (f₄ : X₃ ⟶ X₄) (h : f₂ ≫ f₃ ≠ 0) :
    higherTodaBracket (ComposableArrows.mk₄ f₁ f₂ f₃ f₄) = ∅ :=
  FoundationalLemmas.HigherToda.eq_empty_of_comp_ne_zero _ 1 (by omega) h

end Pretriangulated

end CategoryTheory
