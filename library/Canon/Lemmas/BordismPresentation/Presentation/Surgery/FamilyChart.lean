/-
Smooth families of functions read in charts.
-/
import Canon.Lemmas.Manifold.MorseGeneric

/-!
# Families of functions in charts

## Main results

* `BordismPresentation.contDiffOn_family_chart`: a smooth family read in a preferred chart is
  smooth.
* `BordismPresentation.contMDiff_member`: the members of a smooth family are smooth.
-/

open scoped Manifold ContDiff
open Set

namespace BordismPresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A family read in a chart is smooth on the interior of its target. -/
theorem contDiffOn_family_chart {K : P → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun q : P × E => K q.1 ((extChartAt I x₀).symm q.2))
      (univ ×ˢ interior (extChartAt I x₀).target) := by
  intro q hq
  have h1 : ContMDiffAt 𝓘(ℝ, P × E) I ∞ (fun q : P × E => (extChartAt I x₀).symm q.2) q :=
    (((contMDiffOn_extChartAt_symm x₀).mono interior_subset).contMDiffAt
      (isOpen_interior.mem_nhds hq.2)).comp q contDiff_snd.contMDiff.contMDiffAt
  exact ((hK.contMDiffAt.comp q
    (contDiff_fst.contMDiff.contMDiffAt.prodMk h1)).contDiffAt).contDiffWithinAt

omit [IsManifold I ∞ M] in
/-- The members of a smooth family are smooth. -/
theorem contMDiff_member {K : P → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2) (a : P) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (K a) :=
  hK.comp (contMDiff_const.prodMk contMDiff_id)

end BordismPresentation
