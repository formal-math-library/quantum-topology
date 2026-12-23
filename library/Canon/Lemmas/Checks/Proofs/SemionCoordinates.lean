/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LatticeConjectures.Coordinates
import Canon.Models.LatticeConjectures.CategoryWitness

/-!
# Objects and twists without the coordinates of the semions

The semion category has the coordinates of the semion theory.  It has them neither with the vacuum
and the semion exchanged nor with the inverse twist.
-/

open CategoryTheory FusionTheory LatticeConjectures

namespace Checks.SemionCoordinates

/-- **The vacuum and the spin are seen.**  In the semion category the coordinates fail when the
vacuum and the semion change places, and for the inverse twist. -/
theorem exists_not_isCoordinatesOf :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (θ : 𝟭 C ≅ 𝟭 C) (S : ℤˣ → C),
      semionBraiding.IsCoordinatesOf θ S ∧
        (¬ semionBraiding.IsCoordinatesOf θ fun a => S (-a)) ∧
        ¬ semionBraiding.IsCoordinatesOf θ.symm S := by
  obtain ⟨C, _, _, _, _, _, _, _, _, θ, S, -, h⟩ :=
    CategoryWitness.exists_isPremodular_isCoordinatesOf_semion
  refine ⟨C, _, _, _, _, _, θ, S, h, fun h' => ?_, fun h' => ?_⟩
  · obtain ⟨e⟩ := Coordinates.nonempty_vacuum_iso h
    obtain ⟨e'⟩ := Coordinates.nonempty_vacuum_iso h'
    exact absurd (Coordinates.eq_of_iso h _ _ ⟨e ≪≫ e'.symm⟩) (by decide)
  · have := Coordinates.simple h (-1)
    have hI : semion.topologicalSpin semionBraiding (-1) = Complex.I := by
      simp [topologicalSpin_semionBraiding, semionPhase]
    have hc : (Complex.I • 𝟙 (S (-1))) ≫ (Complex.I • 𝟙 (S (-1))) = 𝟙 (S (-1)) :=
      (congrArg₂ (· ≫ ·) (hI ▸ Coordinates.twist_app h (-1)).symm
        (hI ▸ Coordinates.twist_app h' (-1)).symm).trans (θ.hom_inv_id_app _)
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Complex.I_mul_I, Category.comp_id, neg_smul,
      one_smul] at hc
    have : IsAddTorsionFree (S (-1) ⟶ S (-1)) := .of_isTorsionFree ℂ _
    exact id_nonzero (S (-1)) (self_eq_neg.1 hc.symm)

end Checks.SemionCoordinates
