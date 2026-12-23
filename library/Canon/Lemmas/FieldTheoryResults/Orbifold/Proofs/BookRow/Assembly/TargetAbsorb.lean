/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.LetterWindow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.NegativeLaws

/-!
# Contractions absorbed by a letter at its target

Each of the three flips of a letter with the left slit above that make the lines of a gap after it
absorbs the contraction of these lines, and the flips behind it carry that contraction to the gap.
So such a letter absorbs, after it, the contraction of the lines of each gap of its window.

## Main results

* `FieldTheoryResults.Orbifold.turnedProgramme_absorb_first`, `turnedProgramme_absorb_middle`,
  `turnedProgramme_absorb_last`: the three gaps.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum DefectTQFT.BookCells

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Flips

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A₀ A₁ A₂ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F₃ F₆ G₄ G₉ H₄ H₆ I₀ I₅ J₀ J₃ : C}
  {n₂ : A₁ ⊗ B₅ ⟶ D₅ ⊗ D₁} {n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄} {n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆}
  {n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉} {n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆} {n₇ : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀}
  {n₈ : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃}

/-- The seven flips by the lines that they make. -/
theorem flipProgrammeBack_eq_tail (R : C) :
    flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
        n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R =
      A₀ ◁ couponFront n₂ _ ≫
      A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ (C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₃ _ ≫ couponFront n₄ _ ≫
        F₃ ◁ (F₆ ◁ Aᵢ ◁ A₂ ◁ (E₈ ◁ couponFront n₅ R ≫ passFront E₈ G₄ _) ≫
          F₆ ◁ pullTwo Aᵢ A₂ G₄ _ ≫ couponFront n₆ _)) ≫
      couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ _ ≫
        I₅ ◁ D₁ ◁ (passFront I₀ A₇ _ ≫ A₇ ◁ (passFront I₀ Aⱼ _ ≫ Aⱼ ◁ couponFront n₈ _)) := by
  simp only [flipProgrammeBack, pullTwo, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- What follows the last flip, at its place. -/
theorem lastFlips_behind {Y Z W : C} (n : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀) (u : I₀ ⊗ Y ⟶ Z) (g : Z ⟶ W) :
    couponFront n _ ≫ I₅ ◁ passFront I₀ D₁ _ ≫
        I₅ ◁ D₁ ◁ (passFront I₀ A₇ _ ≫ A₇ ◁ (passFront I₀ Aⱼ _ ≫ Aⱼ ◁ u)) ≫
          I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ g =
      couponFront n _ ≫ I₅ ◁ passFront I₀ D₁ _ ≫
        I₅ ◁ D₁ ◁ (passFront I₀ A₇ _ ≫ A₇ ◁ (passFront I₀ Aⱼ _ ≫ Aⱼ ◁ (u ≫ g))) := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- What stands behind the fifth object passes the last flips. -/
theorem lastFlips_front {Y Y' Z : C} (n : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀) (f : Y ⟶ Y')
    (u : I₀ ⊗ Y' ⟶ Z) :
    couponFront n _ ≫ I₅ ◁ passFront I₀ D₁ _ ≫
        I₅ ◁ D₁ ◁ (passFront I₀ A₇ _ ≫ A₇ ◁ (passFront I₀ Aⱼ _ ≫ Aⱼ ◁ (I₀ ◁ f ≫ u))) =
      A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ f ≫ couponFront n _ ≫ I₅ ◁ passFront I₀ D₁ _ ≫
        I₅ ◁ D₁ ◁ (passFront I₀ A₇ _ ≫ A₇ ◁ (passFront I₀ Aⱼ _ ≫ Aⱼ ◁ u)) := by
  rw [whisker_couponFront_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc I₅ (I₀ ◁ _),
    whisker_passFront]
  simp only [← MonoidalCategory.whiskerLeft_comp I₅, ← MonoidalCategory.whiskerLeft_comp D₁,
    Category.assoc]
  rw [whisker_passFront_assoc, ← MonoidalCategory.whiskerLeft_comp A₇, whisker_passFront_assoc,
    ← MonoidalCategory.whiskerLeft_comp Aⱼ]

/-- **The flips absorb at the first gap** what their first flip absorbs and carries there. -/
theorem flipProgrammeBack_absorb_first {k : D₅ ⊗ D₁ ⟶ D₅ ⊗ D₁} {k' : I₅ ⊗ D₁ ⟶ I₅ ⊗ D₁}
    (hk : n₂ ≫ k = n₂)
    (h : ∀ R, A₀ ◁ couponFront k R ≫ couponFront (n₇ ≫ (β_ I₀ I₅).inv) (D₁ ⊗ R) =
      couponFront (n₇ ≫ (β_ I₀ I₅).inv) (D₁ ⊗ R) ≫ I₀ ◁ couponFront k' R) (R : C) :
    flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R ≫ couponFront k' _ =
      flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R := by
  rw [flipProgrammeBack_eq_tail]
  simp only [Category.assoc]
  rw [whisker_couponFront k', ← reassoc_of% move_firstGap h,
    ← MonoidalCategory.whiskerLeft_comp_assoc A₀ (D₅ ◁ D₁ ◁ _) (couponFront k _),
    whisker_couponFront k, MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc A₀ (couponFront n₂ _) (couponFront k _),
    couponFront_comp, hk]

/-- **The flips absorb at the middle gap** what their third flip absorbs and carries there. -/
theorem flipProgrammeBack_absorb_middle {k : F₃ ⊗ F₆ ⟶ F₃ ⊗ F₆} {k₁ : F₃ ⊗ H₄ ⟶ F₃ ⊗ H₄}
    {k' : J₃ ⊗ H₄ ⟶ J₃ ⊗ H₄} (hk : n₄ ≫ k = n₄)
    (h : ∀ R, couponFront k (G₄ ⊗ R) ≫ F₃ ◁ couponFront n₆ R =
      F₃ ◁ couponFront n₆ R ≫ couponFront k₁ (H₆ ⊗ R))
    (h' : ∀ R, I₀ ◁ couponFront k₁ R ≫ couponFront n₈ (H₄ ⊗ R) =
      couponFront n₈ (H₄ ⊗ R) ≫ J₀ ◁ couponFront k' R) (R : C) :
    flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R ≫
        I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ J₀ ◁ couponFront k' _ =
      flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R := by
  rw [flipProgrammeBack_eq_tail]
  simp only [Category.assoc]
  rw [lastFlips_behind n₇, ← h', lastFlips_front n₇]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc A₀ (D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ (_ ≫ _)),
    ← MonoidalCategory.whiskerLeft_comp D₅, ← MonoidalCategory.whiskerLeft_comp D₁,
    ← MonoidalCategory.whiskerLeft_comp A₇, ← MonoidalCategory.whiskerLeft_comp Aⱼ]
  simp only [MonoidalCategory.whiskerLeft_comp F₃, Category.assoc]
  rw [← h]
  simp only [whisker_couponFront_assoc k, couponFront_comp_assoc, hk]

/-- **The flips absorb at the last gap** what their second flip absorbs and carries there. -/
theorem flipProgrammeBack_absorb_last {k : E₈ ⊗ E₄ ⟶ E₈ ⊗ E₄} {k' : E₈ ⊗ G₉ ⟶ E₈ ⊗ G₉}
    (hk : n₃ ≫ k = n₃)
    (h : ∀ R, couponFront k (A₉ ⊗ R) ≫ E₈ ◁ couponFront (n₅ ≫ (β_ G₉ G₄).inv) R =
      E₈ ◁ couponFront (n₅ ≫ (β_ G₉ G₄).inv) R ≫ couponFront k' (G₄ ⊗ R)) (R : C) :
    flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R ≫
        I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ J₀ ◁ J₃ ◁ H₄ ◁ H₆ ◁ Aᵢ ◁ A₂ ◁ couponFront k' R =
      flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂) (NeutralBraiding.ofBraided C)
          n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R := by
  rw [flipProgrammeBack_eq_tail]
  simp only [Category.assoc]
  rw [lastFlips_behind n₇, ← whisker_couponFront n₈, lastFlips_front n₇]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc A₀ (D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ (_ ≫ _)),
    ← MonoidalCategory.whiskerLeft_comp D₅, ← MonoidalCategory.whiskerLeft_comp D₁,
    ← MonoidalCategory.whiskerLeft_comp A₇, ← MonoidalCategory.whiskerLeft_comp Aⱼ]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp F₃]
  rw [← whisker_couponFront n₆]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc F₆ (pullTwo _ _ _ _), ← whisker_pullTwo,
    MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc F₆ (Aᵢ ◁ A₂ ◁ (_ ≫ _)),
    ← MonoidalCategory.whiskerLeft_comp Aᵢ, ← MonoidalCategory.whiskerLeft_comp A₂]
  simp only [Category.assoc]
  rw [← move_lastGap h]
  simp only [MonoidalCategory.whiskerLeft_comp A₂, MonoidalCategory.whiskerLeft_comp Aᵢ,
    MonoidalCategory.whiskerLeft_comp F₆, MonoidalCategory.whiskerLeft_comp F₃, Category.assoc]
  rw [← whisker_couponFront_assoc n₄]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    couponFront_comp, hk]

end Flips

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The flip to the right at a gap absorbs the contraction of its lines above it. -/
theorem rightTurn_sideVertexBar_absorb :
    rightTurn θ D.T (sideVertexBar D) ≫ contraction (D.actAt 0) (dualActRight θ (D.actAt 1)) =
      rightTurn θ D.T (sideVertexBar D) :=
  (isCrossing_gapFlip D).comp_above

/-- The flip to the left at a corner absorbs the contraction of its lines below it. -/
theorem leftTurn_sideVertexBar_absorb :
    leftTurn θ D.T (sideVertexBar D) ≫
        contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft =
      leftTurn θ D.T (sideVertexBar D) := by
  obtain ⟨-, hl', -⟩ := turnWeight_linear D
  have hv : dualStrandBar D (D.sheetBimodule 0) D.vertexBar ≫
      contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft =
        dualStrandBar D (D.sheetBimodule 0) D.vertexBar :=
    (isCrossingBar_dualLine D 0).comp_below
  have key : (D.T ◁ ((turnWeight D).hom)ᘁ ≫ dualStrandBar D (D.sheetBimodule 0) D.vertexBar ≫
      ((turnWeight D).inv)ᘁ ▷ D.T) ≫
        contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft =
      D.T ◁ ((turnWeight D).hom)ᘁ ≫ dualStrandBar D (D.sheetBimodule 0) D.vertexBar ≫
        ((turnWeight D).inv)ᘁ ▷ D.T := by
    simp only [Category.assoc]
    rw [whiskerRight_comp_contraction D (whiskerRight_rightAdjointMate D hl'), reassoc_of% hv]
  rw [leftTurn_sideVertexBar_eq]
  exact key

variable (S S' R : C)

/-- **A letter absorbs at its target the contraction of the first gap of its window.** -/
theorem turnedProgramme_absorb_first :
    turnedProgramme D S S' R ≫
        couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) _ =
      turnedProgramme D S S' R := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact flipProgrammeBack_absorb_first (rightTurn_sideVertexBar_absorb D)
    (couponFront_contraction_second _ (vertexBar_passBack D)) R

/-- **A letter absorbs at its target the contraction of the middle gap of its window.** -/
theorem turnedProgramme_absorb_middle :
    turnedProgramme D S S' R ≫ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁
        couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) _ =
      turnedProgramme D S S' R := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact flipProgrammeBack_absorb_middle (leftTurn_sideVertexBar_absorb D)
    (couponFront_contraction_first _ (isCrossingBar_gapFlip D).left)
    (couponFront_contraction_second _ (isCrossingBar_gapFlip D).right) R

/-- **A letter absorbs at its target the contraction of the last gap of its window.** -/
theorem turnedProgramme_absorb_last :
    turnedProgramme D S S' R ≫ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁
        D.T ◁ S ◁ (D.Tᘁ : C) ◁
          couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) R =
      turnedProgramme D S S' R := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact flipProgrammeBack_absorb_last (rightTurn_sideVertexBar_absorb D)
    (couponFront_contraction_first _ (halfTurn_passBack D)) R

end FieldTheoryResults.Orbifold

end
