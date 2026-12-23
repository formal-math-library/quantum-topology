import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundDiscsTilt
import Canon.Lemmas.HigherCat.ContractibleDiagonal

/-!
# Round discs retract onto those without tilt

The deformation shrinking the tilts keeps the discs without tilt fixed and ends among them, so
the inclusion of the untilted discs among the round discs is a homotopy equivalence.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_homOfLE_untiltedDiscs`: the inclusion of the
  untilted discs is a weak homotopy equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle
open Canon Canon.Bordism HigherCat HigherBord CobordismLow

noncomputable section

namespace CobordismProgram.Oriented

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- The deformation of the round discs, from the identity to untilting. -/
def untiltHomotopy :
    SSet.Homotopy (𝟙 (roundDiscs E : SSet.{0}))
      (untilt E ≫ SSet.Subcomplex.homOfLE (untiltedDiscs_le E)) :=
  homotopyOfEnds (tiltHomotopy E) tiltHomotopy_zero untilt_homOfLE.symm

/-- **The inclusion of the untilted discs** among the round discs is a weak homotopy
equivalence: untilting is an inverse up to homotopy. -/
theorem isWeakEquivalence_homOfLE_untiltedDiscs :
    HigherCat.IsWeakEquivalence (SSet.Subcomplex.homOfLE (untiltedDiscs_le E)) :=
  isWeakEquivalence_of_homotopyInverse _ (untilt E) (congrArg HomotopyClass.mk homOfLE_untilt)
    (HomotopyClass.mk_eq_of_homotopy (untiltHomotopy E)).symm

end CobordismProgram.Oriented

end
