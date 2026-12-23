/-
The kink of the kinked loop, run one period later.
-/
import Canon.Lemmas.CurveDiagram.ChainExamples

/-!
# The kink of the kinked loop, one period later

The kinked loop `CurveDiagram.kinkedLoop` has period `1` and passes through its crossing `-1`
at the parameters `1 / 3` and `2 / 3`, hence also at `4 / 3` and `5 / 3`.  The weak segment
`CurveDiagram.kinkSegShift` runs from the parameter `4 / 3` to the parameter `5 / 3`: it is the
kink `CurveDiagram.kinkSeg` with both parameters moved by one period, and covers the same
interval of the circle.  It serves in the examples of chains, where the parameters of a circle
component count modulo the period.
-/

open Set
open scoped Manifold

namespace CurveDiagram

/-- The kinked loop passes through its crossing `-1` at the parameter `5 / 3`. -/
theorem curve_kinkedLoop_five_thirds (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) :
    kinkedLoop.curve c (5 / 3) = -1 := by
  rw [curve_kinkedLoop, show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, exp_two_pi_I_mul_add_one]
  exact exp_add_exp_sq_two_thirds

/-- The kinked loop lies over its crossing at the parameter `5 / 3`. -/
theorem isSegmentEnd_kinkedLoop_five_thirds (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) :
    kinkedLoop.IsSegmentEnd c (5 / 3) := by
  refine Or.inl ?_
  rw [cross_kinkedLoop, path_kinkedLoop, show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num,
    exp_two_pi_I_mul_add_one]
  exact exp_add_exp_sq_two_thirds

/-- The kink of the kinked loop one period later: the weak segment from the parameter `4 / 3` to
the parameter `5 / 3`, which covers the same interval of the circle as the kink. -/
noncomputable def kinkSegShift : kinkedLoop.WeakSegment :=
  ⟨.inr (0 : Fin 1), 4 / 3, 5 / 3, mem_univ _, mem_univ _, by norm_num,
    isSegmentEnd_kinkedLoop_four_thirds _, isSegmentEnd_kinkedLoop_five_thirds _⟩

end CurveDiagram
