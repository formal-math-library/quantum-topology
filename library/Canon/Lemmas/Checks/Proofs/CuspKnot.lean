import Canon.Lemmas.Knot.TrefoilChiral
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.PlaneCurve.WeightSeries.Proofs.CuspLink

/-!
# Knots that are not the link of the cusp

A singularity has one oriented link, up to equivalence.  That of the cusp `y² = x³` is the
right-handed trefoil, so neither its mirror image nor the unknot is the link of the cusp.

## Main results

* `Checks.PlaneCurve.isSingularityLink_unique`: two links of one singularity are equivalent.
* `Checks.PlaneCurve.not_isSingularityLink_cusp_leftTrefoil`,
  `Checks.PlaneCurve.not_isSingularityLink_cusp_unknot`.
-/

open Knot PlaneCurve Metric
open scoped Manifold

namespace Checks.PlaneCurve

/-- **Two links of one singularity with as many components are equivalent.** -/
theorem isSingularityLink_unique {f : convergentSeries} {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : IsSingularityLink f L)
    (h' : IsSingularityLink f L') : L.Equivalent L' := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨ε', hε', h'⟩ := h'
  have hpos : 0 < min ε ε' / 2 := by positivity
  obtain ⟨K, hK, e⟩ := h _ hpos (by linarith [min_le_left ε ε'])
  obtain ⟨K', hK', e'⟩ := h' _ hpos (by linarith [min_le_right ε ε'])
  exact e.symm.trans ((SkeinStructure.PlaneCurve.equivalent_of_isPositiveCurve K K'
    (hK.1.trans hK'.1.symm) hK.2 hK'.2).trans e')

/-- A knot that is the link of the cusp is isotopic to the right-handed trefoil. -/
theorem isotopic_of_isSingularityLink_cusp
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSingularityLink (X 1 ^ 2 - X 0 ^ 3) K) : K.IsotopicB rightTrefoil.toSphere := by
  obtain ⟨σ, hσ⟩ := isSingularityLink_unique h isSingularityLink_cusp_rightTrefoil
  rwa [Subsingleton.elim σ 1, show K.reindex 1 = K from rfl] at hσ

/-- **The left-handed trefoil is not the link of the cusp.** -/
theorem not_isSingularityLink_cusp_leftTrefoil :
    ¬ IsSingularityLink (X 1 ^ 2 - X 0 ^ 3) leftTrefoil.toSphere := fun h =>
  not_isotopic_toSphere_leftTrefoil_rightTrefoil (isotopic_of_isSingularityLink_cusp h)

/-- **The unknot is not the link of the cusp.** -/
theorem not_isSingularityLink_cusp_unknot :
    ¬ IsSingularityLink (X 1 ^ 2 - X 0 ^ 3) unknot.toSphere := fun h =>
  not_isotopic_rightTrefoil_unknot
    (Link.isotopic_toSphere_iff.1 (isotopic_of_isSingularityLink_cusp h)).symm

end Checks.PlaneCurve
