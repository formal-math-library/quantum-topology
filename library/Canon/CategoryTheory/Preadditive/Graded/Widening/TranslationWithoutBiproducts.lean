import Canon.CategoryTheory.Preadditive.Graded
import Mathlib.Algebra.MonoidAlgebra.Grading

open CategoryTheory Limits GradedPreadditive

namespace CategoryTheory.PreadditiveGradedWidening.TranslationShift

/-- The one-object preadditive category with endomorphism ring the Laurent polynomials
`ℤ[T, T⁻¹] = AddMonoidAlgebra ℤ ℤ`; composition `f ≫ g` is the product `g * f`.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25 
probed; the category is not printed).
Catalogue: qt-def-category-with-translation-shift. -/
abbrev Laurent : Type := SingleObj (AddMonoidAlgebra ℤ ℤ)

/-- `Laurent` graded by the degree in `T`: `Hom^s(⋆, ⋆)` is the span of `T ^ s`.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25 (for the notion; the category is not printed).
Catalogue: qt-def-category-with-translation-shift. -/
noncomputable instance laurentGradedPreadditive : GradedPreadditive Laurent where
  homDeg _ _ s := (AddMonoidAlgebra.grade ℤ s : Submodule ℤ (AddMonoidAlgebra ℤ ℤ)).toAddSubgroup
  isInternal _ _ := AddMonoidAlgebra.grade.isInternal (R := ℤ) (ι := ℤ)
  id_mem _ := by
    change (1 : AddMonoidAlgebra ℤ ℤ) ∈ AddMonoidAlgebra.grade ℤ (0 : ℤ)
    exact AddMonoidAlgebra.single_mem_grade (0 : ℤ) (1 : ℤ)
  comp_mem {_ _ _ s t f g} hf hg := by
    change (show AddMonoidAlgebra ℤ ℤ from g) * (show AddMonoidAlgebra ℤ ℤ from f) ∈
      AddMonoidAlgebra.grade ℤ (s + t)
    rw [add_comm]
    exact SetLike.GradedMul.mul_mem hg hf

/-- The monomial `T ^ m` as an endomorphism of the object of `Laurent`.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25 (the category is not printed).
Catalogue: qt-def-category-with-translation-shift. -/
noncomputable abbrev monomial (m : ℤ) : (SingleObj.star _ : Laurent) ⟶ SingleObj.star _ :=
  AddMonoidAlgebra.single m 1

/-- `T ^ m` is homogeneous of degree `m`.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25 (the category is not printed).
Catalogue: qt-def-category-with-translation-shift. -/
theorem monomial_mem (m : ℤ) : monomial m ∈ homDeg _ _ m :=
  AddMonoidAlgebra.single_mem_grade m (1 : ℤ)

/-- `T ^ m` is not homogeneous of any degree other than `m`: the grading is not degenerate.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25 (the category is not printed).
Catalogue: qt-def-category-with-translation-shift. -/
theorem monomial_not_mem {m s : ℤ} (h : s ≠ m) : monomial m ∉ homDeg _ _ s := by
  intro hs
  change AddMonoidAlgebra.single m (1 : ℤ) ∈ AddMonoidAlgebra.grade ℤ s at hs
  rw [AddMonoidAlgebra.mem_grade_iff] at hs
  have hm : m ∈ (AddMonoidAlgebra.single m (1 : ℤ)).coeff.support := by
    simp
  exact h (Finset.mem_singleton.mp (hs hm)).symm

/-- `HasTranslation Laurent` holds: `Laurent` admits translation, `⋆{m} = ⋆` by the
isomorphism `T ^ m` of degree `m`, with inverse `T ^ (-m)`.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25.
Catalogue: qt-def-category-with-translation-shift. -/
theorem laurent_hasTranslation : HasTranslation Laurent := by
  intro X m
  refine ⟨X, ⟨monomial m, monomial (-m), ?_, ?_⟩, monomial_mem m⟩
  · change AddMonoidAlgebra.single (-m) (1 : ℤ) * AddMonoidAlgebra.single m 1 =
      (1 : AddMonoidAlgebra ℤ ℤ)
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]
    rfl
  · change AddMonoidAlgebra.single m (1 : ℤ) * AddMonoidAlgebra.single (-m) 1 =
      (1 : AddMonoidAlgebra ℤ ℤ)
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
    rfl

/-- The source's standing assumption fails of the instance: `Laurent` is not graded additive as
printed, having no zero object (its endomorphism ring `ℤ[T, T⁻¹]` is not zero).
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25.
Catalogue: qt-def-category-with-translation-shift. -/
theorem laurent_not_hasHomogeneousBiproducts : ¬ HasHomogeneousBiproducts Laurent := fun h => by
  obtain ⟨Z, hZ⟩ := h.1.zero
  exact (zero_ne_one : (0 : AddMonoidAlgebra ℤ ℤ) ≠ 1) (hZ.eq_of_src 0 (𝟙 Z))

/-- Nor does `Laurent` carry any graded additive structure (`GradedAdditive`).
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25.
Catalogue: qt-def-category-with-translation-shift. -/
theorem laurent_not_gradedAdditive : IsEmpty (GradedAdditive Laurent) :=
  ⟨fun h => by
    obtain ⟨Z, hZ⟩ := h.hasZeroObject.zero
    exact (zero_ne_one : (0 : AddMonoidAlgebra ℤ ℤ) ≠ 1) (hZ.eq_of_src 0 (𝟙 Z))⟩

/-- The two facts together: a graded preadditive category that admits translation and
is not graded additive as printed.
See more: Lauda, A categorification of quantum sl(2), §5.1, unnumbered, pdf p. 25.
Catalogue: qt-def-category-with-translation-shift. -/
theorem hasTranslation_without_homogeneousBiproducts :
    HasTranslation Laurent ∧ ¬ HasHomogeneousBiproducts Laurent :=
  ⟨laurent_hasTranslation, laurent_not_hasHomogeneousBiproducts⟩

end CategoryTheory.PreadditiveGradedWidening.TranslationShift
