/-
Definitions and first lemmas: symmetric families with a phase symmetry.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symmetric families with a phase symmetry: definitions and first lemmas
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace SymmetricFamilyCount

variable {D H G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [Group G] [MulAction G D]

/-- The derivative of the family in the second variable. -/
noncomputable def spaceDeriv (Φ : ℝ × D → H) (z : ℝ × D) : D →L[ℝ] H :=
  (fderiv ℝ Φ z).comp (.inr ℝ ℝ D)

end SymmetricFamilyCount
