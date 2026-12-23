/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowFlips

/-!
# The programme of a letter run backwards

The other letter undoes the flips of a crossing from the last to the first.  On the objects of the
window, in the order of the sweep, it does the inverse exchanges and the inverse coupons, in the
inverse order.

## Main definitions

* `DefectTQFT.BookCells.saddleProgrammeBack`, `flipProgrammeBack`: the two halves.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F₃ F₆ G₄ G₉ H₄ H₆ I₀ I₅ J₀ J₃ : C}

/-- The two saddles undone, from the objects before them to those after them. -/
def saddleProgrammeBack (n₀ : A₄ ⊗ A₆ ⟶ C₆ ⊗ C₄) (n₁ : A₃ ⊗ A₅ ⟶ B₅ ⊗ B₃)
    (hᵢ : N.mem Aᵢ) (h₂ : N.mem A₂) (h₄ : N.mem A₄) (hB₃ : N.mem B₃) (R : C) :
    A₀ ⊗ (A₁ ⊗ (A₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ (A₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))))))) ⟶
      A₀ ⊗ (A₁ ⊗ (B₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (C₆ ⊗ (B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (C₄ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))))))) :=
  A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ A₂ ◁ swapFront N h₄ A₅ _ ≫
  A₀ ◁ A₁ ◁ A₃ ◁ Aᵢ ◁ swapFront N h₂ A₅ _ ≫
  A₀ ◁ A₁ ◁ A₃ ◁ swapFront N hᵢ A₅ _ ≫
  A₀ ◁ A₁ ◁ couponFront n₁ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ swapFront N h₄ A₇ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ B₃ ◁ Aᵢ ◁ swapFront N h₂ A₇ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ B₃ ◁ swapFront N hᵢ A₇ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ swapFront N hB₃ A₇ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ swapFront N h₄ Aⱼ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ B₃ ◁ Aᵢ ◁ swapFront N h₂ Aⱼ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ B₃ ◁ swapFront N hᵢ Aⱼ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ swapFront N hB₃ Aⱼ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ B₃ ◁ Aᵢ ◁ swapFront N h₂ C₆ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ B₃ ◁ swapFront N hᵢ C₆ _ ≫
  A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ swapFront N hB₃ C₆ _

/-- The seven other flips undone, from the objects before them to those after them. -/
def flipProgrammeBack (n₂ : A₁ ⊗ B₅ ⟶ D₅ ⊗ D₁) (n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄)
    (n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆) (n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉) (n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆)
    (n₇ : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀) (n₈ : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃)
    (hᵢ : N.mem Aᵢ) (h₂ : N.mem A₂) (hE₈ : N.mem E₈) (hI₀ : N.mem I₀) (R : C) :
    A₀ ⊗ (A₁ ⊗ (B₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (C₆ ⊗ (B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (C₄ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))))))) ⟶
      I₅ ⊗ (D₁ ⊗ (A₇ ⊗ (Aⱼ ⊗ (J₀ ⊗ (J₃ ⊗ (H₄ ⊗ (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R))))))))))) :=
  A₀ ◁ couponFront n₂ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₃ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront n₄ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ A₂ ◁ E₈ ◁ couponFront n₅ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ A₂ ◁ swapFront N hE₈ G₄ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ swapFront N h₂ G₄ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ swapFront N hᵢ G₄ _ ≫
  A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ couponFront n₆ _ ≫
  couponFront n₇ _ ≫
  I₅ ◁ swapFront N hI₀ D₁ _ ≫
  I₅ ◁ D₁ ◁ swapFront N hI₀ A₇ _ ≫
  I₅ ◁ D₁ ◁ A₇ ◁ swapFront N hI₀ Aⱼ _ ≫
  I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront n₈ _

end DefectTQFT.BookCells

end
