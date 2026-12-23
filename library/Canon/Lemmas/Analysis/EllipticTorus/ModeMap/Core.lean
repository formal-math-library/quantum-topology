/-
An operator on coefficient families mode by mode, and the kernel of a smoothing operator.
-/
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Operators mode by mode

The series of the image of a mode is a smooth map to the linear maps of the values whose
derivatives grow at most polynomially in the mode, and the series of the image of a family is the
sum over its modes.  For a smoothing operator they decrease rapidly and sum to a smooth kernel.
-/

open Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- The derivatives of a function after a linear map of norm at most one are no larger. -/
theorem norm_iteratedFDeriv_comp_clm_le {A B F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : B → F} (hf : ContDiff ℝ ∞ f) (L : A →L[ℝ] B) (hL : ‖L‖ ≤ 1) (i : ℕ) (z : A) :
    ‖iteratedFDeriv ℝ i (f ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ i f (L z)‖ := by
  rw [L.iteratedFDeriv_comp_right hf z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

end EllipticTorus
