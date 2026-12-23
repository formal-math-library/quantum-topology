import Canon.AlgebraicTopology.Spectrum.StableStem
import Mathlib.LinearAlgebra.BilinearForm.Properties

namespace DegeneratePolar

def radicalForm : LinearMap.BilinForm (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2) :=
  LinearMap.BilinForm.linMulLin (LinearMap.fst _ _ _)
      (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ LinearMap.snd _ _ _) +
    LinearMap.BilinForm.linMulLin
      (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ LinearMap.snd _ _ _) (LinearMap.fst _ _ _)

def radicalQuadratic : QuadraticForm (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2) :=
  QuadraticMap.linMulLin (LinearMap.fst _ _ _)
      (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ LinearMap.snd _ _ _) +
    QuadraticMap.linMulLin (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ LinearMap.snd _ _ _)
      (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2) ∘ₗ LinearMap.snd _ _ _)

def radicalRefinement : radicalForm.QuadraticRefinement where
  toQuadraticForm := radicalQuadratic
  polarBilin_eq := LinearMap.ext₂ fun v w => by revert v w; decide

theorem radicalForm_not_nondegenerate : ¬ radicalForm.Nondegenerate := fun h =>
  absurd (h.1 (0, 0, 1) (by decide)) (by decide)

theorem radicalRefinement_polar_not_nondegenerate :
    ¬ radicalRefinement.toQuadraticForm.polarBilin.Nondegenerate := by
  rw [radicalRefinement.polarBilin_eq]
  exact radicalForm_not_nondegenerate

theorem radicalQuadratic_tie :
    (Finset.univ.filter fun v => radicalQuadratic v = 0).card = 4 ∧
      (Finset.univ.filter fun v => radicalQuadratic v = 1).card = 4 := by
  decide

theorem arf_radicalRefinement : QuadraticMap.arf radicalRefinement.toQuadraticForm = 0 := by
  decide

def torusForm : LinearMap.BilinForm (ZMod 2) (ZMod 2 × ZMod 2) :=
  LinearMap.BilinForm.linMulLin (LinearMap.fst _ _ _) (LinearMap.snd _ _ _) +
    LinearMap.BilinForm.linMulLin (LinearMap.snd _ _ _) (LinearMap.fst _ _ _)

theorem torus_printed_case :
    torusForm.Nondegenerate ∧
      ∃ r : torusForm.QuadraticRefinement, (∀ v, r.toQuadraticForm v = v.1 * v.2) ∧
        QuadraticMap.arf r.toQuadraticForm = 0 :=
  ⟨⟨by unfold LinearMap.SeparatingLeft; decide, by unfold LinearMap.SeparatingRight; decide⟩,
    ⟨⟨QuadraticMap.linMulLin (LinearMap.fst _ _ _) (LinearMap.snd _ _ _),
      LinearMap.ext₂ fun v w => by revert v w; decide⟩, fun _ => rfl, by decide⟩⟩

end DegeneratePolar
