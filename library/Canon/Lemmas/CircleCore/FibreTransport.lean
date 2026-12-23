/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Maps of fibrations, fibre by fibre

A map between two Kan fibrations over the same base is a weak equivalence on the fibre over a point
exactly when it is one on the fibre over any other point of the same component.

## Main results

* `AdditionalLemmas.CircleCore.isWeakEquivalence_fibre_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits HomotopicalAlgebra
  SSet.modelCategoryQuillen HigherCat

namespace AdditionalLemmas.CircleCore

variable {A B P Q P₀ P₁ Q₀ Q₁ : SSet.{u}} {p : P ⟶ B} {q : Q ⟶ B} {f₀ f₁ : A ⟶ B}

/-- Pullbacks of a fibration along the ends of a homotopy are equivalent to that along the whole
homotopy. -/
theorem exists_pullback_ends [Fibration p] (H : SSet.Homotopy f₀ f₁) {k₀ : P₀ ⟶ P} {r₀ : P₀ ⟶ A}
    {k₁ : P₁ ⟶ P} {r₁ : P₁ ⟶ A} (h₀ : IsPullback k₀ r₀ p f₀) (h₁ : IsPullback k₁ r₁ p f₁) :
    ∃ (a₀ : P₀ ⟶ pullback p H.h) (a₁ : P₁ ⟶ pullback p H.h),
      (IsWeakEquivalence a₀ ∧ a₀ ≫ pullback.fst p H.h = k₀ ∧
        a₀ ≫ pullback.snd p H.h = r₀ ≫ SSet.ι₀) ∧
      IsWeakEquivalence a₁ ∧ a₁ ≫ pullback.fst p H.h = k₁ ∧
        a₁ ≫ pullback.snd p H.h = r₁ ≫ SSet.ι₁ := by
  have sqH := IsPullback.of_hasPullback p H.h
  have : Fibration (pullback.snd p H.h) := fibration_of_isPullback sqH
  refine ⟨pullback.lift k₀ (r₀ ≫ SSet.ι₀) (by rw [h₀.w, Category.assoc, H.h₀]),
    pullback.lift k₁ (r₁ ≫ SSet.ι₁) (by rw [h₁.w, Category.assoc, H.h₁]),
    ⟨?_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩,
    ?_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  · refine isWeakEquivalence_of_isPullback_cylinder_end (p := pullback.snd p H.h) 0 (q := r₀) ?_
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) sqH
    have e : (lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) : A ⟶ A ⊗ Δ[1]) ≫ H.h =
      f₀ := H.h₀
    rw [pullback.lift_fst, e]
    exact h₀
  · refine isWeakEquivalence_of_isPullback_cylinder_end (p := pullback.snd p H.h) 1 (q := r₁) ?_
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) sqH
    have e : (lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) : A ⟶ A ⊗ Δ[1]) ≫ H.h =
      f₁ := H.h₁
    rw [pullback.lift_fst, e]
    exact h₁

/-- **A map of fibrations is an equivalence on one fibre if it is one on another fibre** of the same
component. -/
theorem isWeakEquivalence_fibre_iff [Fibration p] [Fibration q] {φ : P ⟶ Q} (hφ : φ ≫ q = p)
    (H : SSet.Homotopy f₀ f₁) {k₀ : P₀ ⟶ P} {r₀ : P₀ ⟶ A} {k₁ : P₁ ⟶ P} {r₁ : P₁ ⟶ A} {l₀ : Q₀ ⟶ Q}
    {s₀ : Q₀ ⟶ A} {l₁ : Q₁ ⟶ Q} {s₁ : Q₁ ⟶ A} (hP₀ : IsPullback k₀ r₀ p f₀)
    (hP₁ : IsPullback k₁ r₁ p f₁) (hQ₀ : IsPullback l₀ s₀ q f₀) (hQ₁ : IsPullback l₁ s₁ q f₁)
    {ψ₀ : P₀ ⟶ Q₀} {ψ₁ : P₁ ⟶ Q₁} (h₀ : ψ₀ ≫ l₀ = k₀ ≫ φ) (h₀' : ψ₀ ≫ s₀ = r₀)
    (h₁ : ψ₁ ≫ l₁ = k₁ ≫ φ) (h₁' : ψ₁ ≫ s₁ = r₁) :
    IsWeakEquivalence ψ₀ ↔ IsWeakEquivalence ψ₁ := by
  obtain ⟨a₀, a₁, ⟨ha₀, ha₀', ha₀''⟩, ha₁, ha₁', ha₁''⟩ := exists_pullback_ends H hP₀ hP₁
  obtain ⟨b₀, b₁, ⟨hb₀, hb₀', hb₀''⟩, hb₁, hb₁', hb₁''⟩ := exists_pullback_ends H hQ₀ hQ₁
  obtain ⟨Φ, hΦ, hΦ'⟩ : ∃ Φ : pullback p H.h ⟶ pullback q H.h,
      Φ ≫ pullback.fst q H.h = pullback.fst p H.h ≫ φ ∧
        Φ ≫ pullback.snd q H.h = pullback.snd p H.h :=
    ⟨pullback.lift _ _ (by rw [Category.assoc, hφ, pullback.condition]), pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  have e₀ : a₀ ≫ Φ = ψ₀ ≫ b₀ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hΦ, reassoc_of% ha₀', Category.assoc, hb₀', h₀]
    · rw [Category.assoc, hΦ', ha₀'', Category.assoc, hb₀'', reassoc_of% h₀']
  have e₁ : a₁ ≫ Φ = ψ₁ ≫ b₁ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hΦ, reassoc_of% ha₁', Category.assoc, hb₁', h₁]
    · rw [Category.assoc, hΦ', ha₁'', Category.assoc, hb₁'', reassoc_of% h₁']
  have i₀ : IsWeakEquivalence ψ₀ ↔ IsWeakEquivalence Φ :=
    ⟨fun h => ha₀.of_comp_left (e₀ ▸ h.comp hb₀), fun h => hb₀.of_comp_right (e₀ ▸ ha₀.comp h)⟩
  have i₁ : IsWeakEquivalence ψ₁ ↔ IsWeakEquivalence Φ :=
    ⟨fun h => ha₁.of_comp_left (e₁ ▸ h.comp hb₁), fun h => hb₁.of_comp_right (e₁ ▸ ha₁.comp h)⟩
  exact i₀.trans i₁.symm

end AdditionalLemmas.CircleCore
