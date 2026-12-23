/-
Dual pairs of a monoidal bicategory are the dual pairs of its homotopy category.
-/
import Canon.Lemmas.Bicategory.HomotopyCategoryMonoidal

/-!
# Dual pairs and the homotopy category

Pstrągowski calls an object of a monoidal bicategory dualizable if it has a dual in the homotopy
category, the monoidal category whose morphisms are the isomorphism classes of 1-cells
(Definition 2.1).  Dual pairs are the data behind this property (Proposition 2.4).  Here the cusp
composites are read in the homotopy category, where they are the zigzags of the triangle equations,
and the proposition is proved.

* `Checks.MonoidalBicategory.homMk_leftCuspPath`, `Checks.MonoidalBicategory.homMk_rightCuspPath`:
  the classes of the cusp composites.
* `Checks.MonoidalBicategory.exists_exactPairing_iff`: an evaluation and a coevaluation belong to a
  dual pair exactly when their classes are those of an exact pairing.
* `Checks.MonoidalBicategory.exists_dualPair_iff`: an object is part of a dual pair exactly when it
  has a dual in the homotopy category.
-/

universe w v u

namespace Checks.MonoidalBicategory

open CategoryTheory MonoidalCategory Bicategory.Ho
open Bicategory (Ho)

variable {B : Type u} [Bicategory.{w, v} B] (M : Bicategory.MonoidalBicategory B)

section

variable {L R : B} (e : M.tensorObj L R ⟶ M.tensorUnit.unit)
  (c : M.tensorUnit.unit ⟶ M.tensorObj R L)

/-- The class of the left cusp composite is the zigzag
`L ⟶ L ⊗ I ⟶ L ⊗ (R ⊗ L) ⟶ (L ⊗ R) ⊗ L ⟶ I ⊗ L ⟶ L` of the homotopy category. -/
theorem homMk_leftCuspPath :
    letI := Ho.monoidalCategory M
    homMk (M.leftCuspPath e c) = (ρ_ (⟨L⟩ : Ho B)).inv ≫ (⟨L⟩ : Ho B) ◁ homMk c ≫
      (α_ (⟨L⟩ : Ho B) ⟨R⟩ ⟨L⟩).inv ≫ homMk e ▷ (⟨L⟩ : Ho B) ≫ (λ_ (⟨L⟩ : Ho B)).hom :=
  rfl

/-- The class of the right cusp composite is the zigzag
`R ⟶ I ⊗ R ⟶ (R ⊗ L) ⊗ R ⟶ R ⊗ (L ⊗ R) ⟶ R ⊗ I ⟶ R` of the homotopy category. -/
theorem homMk_rightCuspPath :
    letI := Ho.monoidalCategory M
    homMk (M.rightCuspPath e c) = (λ_ (⟨R⟩ : Ho B)).inv ≫ homMk c ▷ (⟨R⟩ : Ho B) ≫
      (α_ (⟨R⟩ : Ho B) ⟨L⟩ ⟨R⟩).hom ≫ (⟨R⟩ : Ho B) ◁ homMk e ≫ (ρ_ (⟨R⟩ : Ho B)).hom :=
  rfl

/-- An evaluation and a coevaluation belong to a dual pair exactly when their classes are the
evaluation and the coevaluation of an exact pairing of the homotopy category. -/
theorem exists_exactPairing_iff :
    letI := Ho.monoidalCategory M
    (∃ P : ExactPairing (⟨R⟩ : Ho B) ⟨L⟩, P.evaluation' = homMk e ∧ P.coevaluation' = homMk c) ↔
      Nonempty (M.leftCuspPath e c ≅ 𝟙 L) ∧ Nonempty (M.rightCuspPath e c ≅ 𝟙 R) := by
  let _ := Ho.monoidalCategory M
  constructor
  · rintro ⟨P, he, hc⟩
    have h₁ := P.coevaluation_evaluation'
    have h₂ := P.evaluation_coevaluation'
    rw [he, hc] at h₁ h₂
    refine ⟨nonempty_iso_of_homMk_eq ?_, nonempty_iso_of_homMk_eq ?_⟩
    · rw [homMk_leftCuspPath, Iso.inv_comp_eq, homMk_id, Category.comp_id]
      simpa using congr($h₁ ≫ (λ_ _).hom)
    · rw [homMk_rightCuspPath, Iso.inv_comp_eq, homMk_id, Category.comp_id]
      simpa using congr($h₂ ≫ (ρ_ _).hom)
  · rintro ⟨⟨i⟩, ⟨j⟩⟩
    exact ⟨exactPairing ⟨L, R, e, c, i, j⟩, rfl, rfl⟩

end

/-- **Proposition 2.4.** An object is part of a dual pair, as the left one of its objects, exactly
when it is left dualizable in the homotopy category. -/
theorem exists_dualPair_iff (L : B) :
    (∃ P : M.DualPair, P.left = L) ↔
      Nonempty (@HasLeftDual (Ho B) _ (Ho.monoidalCategory M) ⟨L⟩) := by
  let _ := Ho.monoidalCategory M
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨{ leftDual := ⟨P.right⟩, exact := exactPairing P }⟩
  · rintro ⟨h⟩
    obtain ⟨e, he⟩ := exists_homMk_eq h.exact.evaluation'
    obtain ⟨c, hc⟩ := exists_homMk_eq h.exact.coevaluation'
    obtain ⟨⟨i⟩, ⟨j⟩⟩ := (exists_exactPairing_iff M e c).1 ⟨h.exact, he.symm, hc.symm⟩
    exact ⟨⟨L, h.leftDual.as, e, c, i, j⟩, rfl⟩

end Checks.MonoidalBicategory
