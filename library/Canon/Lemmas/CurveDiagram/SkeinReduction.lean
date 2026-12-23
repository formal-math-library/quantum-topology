/-
First properties of the skein reductions of a curve diagram.
-/
import Canon.Lemmas.CurveDiagram.Complexity

/-!
# First properties of skein reductions

A skein reduction of a curve diagram `D` on a marked surface replaces a picture in a reduction
disc. Each of the four pictures has a point in the open disc, so `D` is not empty; and the
empty diagram enters a reduction with an even coefficient only.

* `CurveDiagram.zero_mem_crossPicture`, `CurveDiagram.mem_smoothingPicture_one_add_I`,
  `CurveDiagram.mem_smoothingPicture_one_sub_I`, `CurveDiagram.mem_circlePicture`,
  `CurveDiagram.zero_mem_monogonPicture` : a point of each picture in the open unit disc.
* `Kauffman.IsSkeinReduction.support_nonempty`,
  `Kauffman.IsSkeinReduction.ambientClass_ne_empty` : a diagram with a skein reduction is not
  empty, and `Kauffman.not_isSkeinReduction_empty` : the empty diagram has no skein reduction.
* `Kauffman.IsSkeinReduction.even_apply_empty` : in a skein reduction the empty diagram has an
  even coefficient.
-/

open Set

namespace CurveDiagram

/-- The centre of the unit disc lies on the crossing picture. -/
theorem zero_mem_crossPicture : (0 : ℂ) ∈ crossPicture :=
  Or.inl Complex.zero_re

/-- The point `2 / 5 + i / 5` of the open unit disc lies on the resolution picture for
`1 + i`. -/
theorem mem_smoothingPicture_one_add_I :
    ‖(2 / 5 + 1 / 5 * Complex.I : ℂ)‖ < 1 ∧
      (2 / 5 + 1 / 5 * Complex.I : ℂ) ∈ smoothingPicture (1 + Complex.I) := by
  have h1 : ‖(2 / 5 + 1 / 5 * Complex.I : ℂ)‖ ^ 2 = 1 / 5 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  have h2 : ‖(2 / 5 + 1 / 5 * Complex.I : ℂ) - (1 + Complex.I)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  refine ⟨?_, Or.inl ?_⟩
  · nlinarith [norm_nonneg (2 / 5 + 1 / 5 * Complex.I : ℂ)]
  · nlinarith [norm_nonneg ((2 / 5 + 1 / 5 * Complex.I : ℂ) - (1 + Complex.I))]

/-- The point `2 / 5 - i / 5` of the open unit disc lies on the resolution picture for
`1 - i`. -/
theorem mem_smoothingPicture_one_sub_I :
    ‖(2 / 5 - 1 / 5 * Complex.I : ℂ)‖ < 1 ∧
      (2 / 5 - 1 / 5 * Complex.I : ℂ) ∈ smoothingPicture (1 - Complex.I) := by
  have h1 : ‖(2 / 5 - 1 / 5 * Complex.I : ℂ)‖ ^ 2 = 1 / 5 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  have h2 : ‖(2 / 5 - 1 / 5 * Complex.I : ℂ) - (1 - Complex.I)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  refine ⟨?_, Or.inl ?_⟩
  · nlinarith [norm_nonneg (2 / 5 - 1 / 5 * Complex.I : ℂ)]
  · nlinarith [norm_nonneg ((2 / 5 - 1 / 5 * Complex.I : ℂ) - (1 - Complex.I))]

/-- The point `1 / 2` of the open unit disc lies on the circle picture. -/
theorem mem_circlePicture : ‖(2⁻¹ : ℂ)‖ < 1 ∧ (2⁻¹ : ℂ) ∈ circlePicture := by
  have h : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by rw [norm_inv, Complex.norm_two]
  exact ⟨by rw [h]; norm_num, h⟩

/-- The centre of the unit disc lies on the monogon picture. -/
theorem zero_mem_monogonPicture : (0 : ℂ) ∈ monogonPicture := by
  change ‖(0 : ℂ) - 2⁻¹‖ = 2⁻¹
  rw [zero_sub, norm_neg, norm_inv, Complex.norm_two]

end CurveDiagram

namespace Kauffman

open CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P} {z : AmbientClass I S P →₀ ℤ}

/-- A diagram with a skein reduction is not empty: it shows a picture in the reduction disc. -/
theorem IsSkeinReduction.support_nonempty (h : IsSkeinReduction D z) : D.support.Nonempty := by
  obtain ⟨e, ⟨D₁, D₂, h1, -, -⟩ | ⟨D', h1, -⟩ | ⟨D', h1, -⟩ | ⟨D', h1, -⟩⟩ := h
  · exact support_nonempty_of_isPictureIn h1.1 (by simp) zero_mem_crossPicture
  · exact support_nonempty_of_isPictureIn h1.1 mem_circlePicture.1 mem_circlePicture.2
  · exact support_nonempty_of_isPictureIn h1.1 mem_circlePicture.1 mem_circlePicture.2
  · exact support_nonempty_of_isPictureIn h1.1 (by simp) zero_mem_monogonPicture

/-- A diagram with a skein reduction is not in the class of the empty diagram. -/
theorem IsSkeinReduction.ambientClass_ne_empty (h : IsSkeinReduction D z) :
    D.ambientClass ≠ (empty I S P).ambientClass := fun h0 ↦
  h.support_nonempty.ne_empty (support_eq_empty_of_ambientClass_eq h0)

/-- The empty diagram has no skein reduction. -/
theorem not_isSkeinReduction_empty (z : AmbientClass I S P →₀ ℤ) :
    ¬ IsSkeinReduction (empty I S P) z := fun h ↦
  h.support_nonempty.ne_empty support_empty_eq

/-- In a skein reduction the empty diagram has an even coefficient: the two resolutions of a
crossing are not empty, and the moves (U), (P), (M) give the coefficients `-2`, `2` and `0`. -/
theorem IsSkeinReduction.even_apply_empty (h : IsSkeinReduction D z) :
    Even (z (empty I S P).ambientClass) := by
  classical
  obtain ⟨e, ⟨D₁, D₂, h1, h2, rfl⟩ | ⟨D', -, rfl⟩ | ⟨D', -, rfl⟩ | ⟨D', -, rfl⟩⟩ := h
  · have hD₁ : D₁.ambientClass ≠ (empty I S P).ambientClass := fun h0 ↦
      (support_nonempty_of_isPictureIn h1.2.1 mem_smoothingPicture_one_add_I.1
        mem_smoothingPicture_one_add_I.2).ne_empty (support_eq_empty_of_ambientClass_eq h0)
    have hD₂ : D₂.ambientClass ≠ (empty I S P).ambientClass := fun h0 ↦
      (support_nonempty_of_isPictureIn h2.2.1 mem_smoothingPicture_one_sub_I.1
        mem_smoothingPicture_one_sub_I.2).ne_empty (support_eq_empty_of_ambientClass_eq h0)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hD₁.symm, Finsupp.single_eq_of_ne hD₂.symm,
      add_zero]
    exact Even.zero
  · rw [Finsupp.single_apply]
    split_ifs
    · exact ⟨-1, rfl⟩
    · exact Even.zero
  · rw [Finsupp.single_apply]
    split_ifs
    · exact ⟨1, rfl⟩
    · exact Even.zero
  · exact Even.zero

end Kauffman
