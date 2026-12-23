/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Dots
import Canon.Lemmas.CircleCore.Uniqueness.Products

/-!
# The braided category of states is unique

Two braided categories of states on the bounding circle are equivalent if they belong to the same
strict theory. The products of three pairs of large discs determine the tensor product, and small
discs inside them the associator and the braiding.

## Main results

* `AdditionalLemmas.CircleCore.exists_braided`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- Natural relations that agree on enough pairs of objects are natural together. -/
theorem isNaturalRelation_exists {S B B' : Type*} [Category* S] [Category* B] [MonoidalCategory B]
    [Category* B'] [MonoidalCategory B'] {V : S ⥤ B} {V' : S ⥤ B'} {ι : Type*}
    {Q : ι → ∀ {s₁ s₂ s : S}, (V.obj s₁ ⊗ V.obj s₂ ≅ V.obj s) →
      (V'.obj s₁ ⊗ V'.obj s₂ ≅ V'.obj s) → Prop}
    (hQ : ∀ i, IsNaturalRelation V V' (Q i))
    (h : ∀ i j (s₁ s₂ : S), ∃ (t₁ t₂ t : S) (π : V.obj t₁ ⊗ V.obj t₂ ≅ V.obj t)
      (π' : V'.obj t₁ ⊗ V'.obj t₂ ≅ V'.obj t), Nonempty (s₁ ≅ t₁) ∧ Nonempty (s₂ ≅ t₂) ∧
        Q i π π' ∧ Q j π π') :
    IsNaturalRelation V V' fun π π' => ∃ i, Q i π π' := by
  rintro s₁ s₂ s t₁ t₂ t π π' ρ ρ' ⟨i, h₁⟩ ⟨j, h₂⟩ f₁ f₂
  obtain ⟨u₁, u₂, u, τ, τ', ⟨i₁⟩, ⟨i₂⟩, h₃, h₄⟩ := h i j s₁ s₂
  obtain ⟨f, hf, hf'⟩ := hQ i h₁ h₃ i₁.hom i₂.hom
  obtain ⟨g, hg, hg'⟩ := hQ j h₄ h₂ (i₁.inv ≫ f₁) (i₂.inv ≫ f₂)
  refine ⟨f ≫ g, ?_, ?_⟩
  · rw [Functor.map_comp, ← reassoc_of% hf, ← hg, tensorHom_comp_tensorHom_assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    simp
  · rw [Functor.map_comp, ← reassoc_of% hf', ← hg', tensorHom_comp_tensorHom_assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    simp

open Discs DiscFamily

/-- Three pairs of large discs, two above each other and one side by side. -/
def discPairs : Fin 3 → DiscFamily 2 := ![above, below, beside]

/-- The colours of the five small discs inside these pairs. -/
def dotColours : Fin 3 → Fin 5 → Fin 3 := ![![1, 1, 2, 1, 2], ![1, 2, 2, 1, 2], ![2, 0, 1, 1, 2]]

theorem isInside_discPairs {i : Fin 3} {σ : Fin 5 → Fin 3}
    (hσ : ∀ j, σ j = 0 ∨ σ j = dotColours i j) :
    ∀ β, IsInside ((dots.fold σ).discs β) ((discPairs i).discs β) := by
  fin_cases i
  exacts [isInside_above hσ, isInside_below hσ, isInside_beside hσ]

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
  (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hR' : IsSymmetricMonoidal R)
  {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  {B' : Type*} [Category* B'] [MonoidalCategory B'] [BraidedCategory B']

include h₀ hR hR' in
/-- **The braided category of states is unique**: two of them, for the same strict theory, are
equivalent. -/
theorem exists_braided (C : Comparisons f B) (C' : Comparisons f B') :
    ∃ (H : B ⥤ B') (_ : H.Braided), H.IsEquivalence ∧ Nonempty (C.value ⋙ H ≅ C'.value) := by
  obtain ⟨T⟩ := nonempty_states (f := f) h₀ hR hR'
  have := C.isEquivalence_value h₀ hR hR' T
  have := C'.isEquivalence_value h₀ hR hR' T
  have ho (i : Fin 3) : IsOrdered ((discPairs i).discs 0 : Set ((ℝ × ℝ) × ℝ × ℝ))
      ((discPairs i).discs 1) := by
    fin_cases i
    exacts [.inl isAbove_above, .inl isAbove_below, .inr isLeftOf_beside]
  choose A hA using fun i => exists_surfaces (discPairs i) fun j => by
    fin_cases i <;> fin_cases j <;> exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := (Set.finite_range A).bddBelow
  choose Z hZ hZA using fun i => hA i b (hb ⟨i, rfl⟩)
  obtain ⟨a, ha⟩ := exists_surfaces dots fun j => by fin_cases j <;> exact ⟨_, rfl⟩
  obtain ⟨W, hW, hWA⟩ := ha (min a (b - 7 / 4)) (min_le_left _ _)
  have hab : min a (b - 7 / 4) + 7 / 4 ≤ b := by linarith [min_le_right a (b - 7 / 4)]
  have key (i : Fin 3) (s : (surfaces hW).State f 0) {v : Filled f 2 0 0} {σ : Fin 5 → Fin 3}
      (hv : v = Filled.fold σ ⟨dots.circles _, s.low⟩) (hσ) (γ₁ γ₂ γ : Fin 5 → Fin 2) :=
    exists_isProduct C C' (hZ i) (ho i) h₀ hR hR' s hv (isInside_discPairs hσ) hab (γ₁ := γ₁)
      (γ₂ := γ₂) (γ := γ)
  have isAbove {i : Fin 3} (hi : i ≠ 2) {σ : Fin 5 → Fin 3}
      (hσ : ∀ j, σ j = 0 ∨ σ j = dotColours i j) {γ₁ γ₂ : Fin 5 → Fin 2}
      (h₁ : after σ (Pi.single 0 1) = γ₁) (h₂ : after σ (Pi.single 1 1) = γ₂) :
      IsAbove (W γ₁).discs (W γ₂).discs := by
    rw [(hW γ₁).discs_after h₁, (hW γ₂).discs_after h₂]
    refine isAbove_of_isInside (isInside_discPairs (i := i) hσ 0) (isInside_discPairs hσ 1) ?_
    fin_cases i
    exacts [isAbove_above, isAbove_below, (hi rfl).elim]
  refine exists_braided_of_products (Q := fun π π' => ∃ i, IsProduct C C' (hZ i) (ho i) π π')
    (isNaturalRelation_exists (fun i => isNaturalRelation_isProduct C C' (hZ i) (ho i) h₀ hR hR'
      (hZA i)) fun i j x₁ x₂ => ?_) (fun x₁ x₂ x₃ => ?_) fun x₁ x₂ => ?_
  · obtain ⟨s, hs⟩ := ColouredSurfaces.exists_state (f := f) h₀ hR hR' hWA ![x₁, x₁, x₁, x₁, x₂]
    have h (i : Fin 3) := key i s (σ := ![0, 0, 0, 1, 2]) rfl (by revert i; decide) (Pi.single 3 1)
      (Pi.single 4 1) ![0, 0, 0, 1, 1] (by decide) (by decide) (by decide)
    obtain ⟨hp, hi⟩ := h i
    obtain ⟨_, hj⟩ := h j
    exact ⟨_, _, _, _, _, (hs 3).map Iso.symm, (hs 4).map Iso.symm, hi, hj⟩
  · obtain ⟨s, hs⟩ := ColouredSurfaces.exists_state (f := f) h₀ hR hR' hWA ![x₁, x₂, x₃, x₁, x₁]
    have hv (σ : Fin 3 → Fin 3) :=
      filled_fold_fold (⟨dots.circles _, s.low⟩ : Filled f 5 0 0) ![1, 2, 3, 0, 0] σ
    obtain ⟨h₁₂, q₁₂⟩ := key 1 s (hv ![1, 2, 0]) (by decide) (Pi.single 0 1) (Pi.single 1 1)
      ![1, 1, 0, 0, 0] (by decide) (by decide) (by decide)
    obtain ⟨h₂₃, q₂₃⟩ := key 0 s (hv ![0, 1, 2]) (by decide) (Pi.single 1 1) (Pi.single 2 1)
      ![0, 1, 1, 0, 0] (by decide) (by decide) (by decide)
    obtain ⟨h, q⟩ := key 0 s (hv ![1, 1, 2]) (by decide) ![1, 1, 0, 0, 0] (Pi.single 2 1)
      ![1, 1, 1, 0, 0] (by decide) (by decide) (by decide)
    obtain ⟨h', q'⟩ := key 1 s (hv ![1, 2, 2]) (by decide) (Pi.single 0 1) ![0, 1, 1, 0, 0]
      ![1, 1, 1, 0, 0] (by decide) (by decide) (by decide)
    have i₁₂ := isAbove (i := 1) (by decide) (σ := ![1, 2, 0, 0, 0]) (by decide)
      (γ₁ := Pi.single 0 1) (γ₂ := Pi.single 1 1) (by decide) (by decide)
    have i₂₃ := isAbove (i := 0) (by decide) (σ := ![0, 1, 2, 0, 0]) (by decide)
      (γ₁ := Pi.single 1 1) (γ₂ := Pi.single 2 1) (by decide) (by decide)
    have i := isAbove (i := 0) (by decide) (σ := ![1, 1, 2, 0, 0]) (by decide)
      (γ₁ := ![1, 1, 0, 0, 0]) (γ₂ := Pi.single 2 1) (by decide) (by decide)
    have i' := isAbove (i := 1) (by decide) (σ := ![1, 2, 2, 0, 0]) (by decide)
      (γ₁ := Pi.single 0 1) (γ₂ := ![0, 1, 1, 0, 0]) (by decide) (by decide)
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨(hs 0).map Iso.symm, (hs 1).map Iso.symm, (hs 2).map Iso.symm⟩,
      ⟨⟨1, q₁₂⟩, ⟨0, q⟩, ⟨0, q₂₃⟩, ⟨1, q'⟩⟩, C.products.assoc h₁₂ h₂₃ h h' i₁₂ i₂₃ i i',
      C'.products.assoc h₁₂ h₂₃ h h' i₁₂ i₂₃ i i'⟩
  · obtain ⟨s, hs⟩ := ColouredSurfaces.exists_state (f := f) h₀ hR hR' hWA ![x₁, x₁, x₂, x₁, x₁]
    obtain ⟨h, q⟩ := key 0 s (σ := ![1, 0, 2, 0, 0]) rfl (by decide) (Pi.single 0 1) (Pi.single 2 1)
      ![1, 0, 1, 0, 0] (by decide) (by decide) (by decide)
    obtain ⟨h', q'⟩ := key 2 s (filled_fold_fold _ ![1, 0, 2, 0, 0] ![2, 1]) (by decide)
      (Pi.single 2 1) (Pi.single 0 1) ![1, 0, 1, 0, 0] (by decide) (by decide) (by decide)
    have i := isAbove (i := 0) (by decide) (σ := ![1, 0, 2, 0, 0]) (by decide)
      (γ₁ := Pi.single 0 1) (γ₂ := Pi.single 2 1) (by decide) (by decide)
    have i' : IsLeftOf (W (Pi.single 2 1)).discs (W (Pi.single 0 1)).discs := by
      have hσ := isInside_discPairs (i := 2) (σ := ![2, 0, 1, 0, 0]) (by decide)
      rw [(hW _).discs_after (m' := 2) (σ := ![2, 0, 1, 0, 0]) (j := 0) (by decide),
        (hW _).discs_after (m' := 2) (σ := ![2, 0, 1, 0, 0]) (j := 1) (by decide)]
      exact isLeftOf_of_isInside (hσ 0) (hσ 1) isLeftOf_beside
    exact ⟨_, _, _, _, _, _, _, ⟨(hs 0).map Iso.symm, (hs 2).map Iso.symm⟩, ⟨⟨0, q⟩, ⟨2, q'⟩⟩,
      C.products.braiding h h' i i', C'.products.braiding h h' i i'⟩

end AdditionalLemmas.CircleCore

end
