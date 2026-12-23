/-
Coordinates on a chart of a real analytic manifold.
-/
import Canon.Lemmas.ComplementaryLemmas.DensityOperators.Chart
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Coordinates, the chain rule and derivations

The coordinates of a chart are real analytic functions, partial derivatives change by the chain
rule, and a derivation of the sheaf of real analytic functions is a combination of the partial
derivatives.
-/

universe u

open scoped Manifold Topology ContDiff
open TopologicalSpace Set Module

noncomputable section

namespace ComplementaryLemmas.DensityOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M] [I.Boundaryless]

/-- The partial derivatives of the chart at `q`, computed in the chart at `p`. -/
theorem partialDeriv_eq_fderiv {p q : M} {V : Opens M}
    (hp : (V : Set M) ⊆ (chartAt H p).source) (hq : (V : Set M) ⊆ (chartAt H q).source) (v : E)
    (f : realAnalyticSubalgebra I M V) (y : V) :
    (partialDeriv I q hq v f).1 y =
      fderiv ℝ (chartRep I p f.1) (extChartAt I p y.1) (tangentCoordChange I q p y.1 v) := by
  have hyq : y.1 ∈ (extChartAt I q).source := by rw [extChartAt_source]; exact hq y.2
  have hyp : y.1 ∈ (extChartAt I p).source := by rw [extChartAt_source]; exact hp y.2
  have hτ := hasFDerivWithinAt_tangentCoordChange (I := I) (x := q) (y := p) ⟨hyq, hyp⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at hτ
  have hz : (extChartAt I p ∘ (extChartAt I q).symm) (extChartAt I q y.1) = extChartAt I p y.1 := by
    rw [Function.comp_apply, (extChartAt I q).left_inv hyq]
  have hf := (analyticAt_chartRep I f y.2 (hp y.2)).differentiableAt.hasFDerivAt
  rw [← hz] at hf
  have hc := hf.comp _ hτ
  have he : chartRep I q f.1 =ᶠ[𝓝 (extChartAt I q y.1)]
      chartRep I p f.1 ∘ (extChartAt I p ∘ (extChartAt I q).symm) := by
    filter_upwards [eventually_symm_mem I y.2 (hq y.2)] with z hz
    rw [Function.comp_apply, Function.comp_apply,
      chartRep_extChartAt I f.1 ⟨_, hz⟩ (hp hz), chartRep, dif_pos hz]
  rw [partialDeriv_apply, he.fderiv_eq, hc.fderiv, hz]
  rfl

/-- A linear function of the chart at `p`. -/
def chartFunctional (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source)
    (l : E →L[ℝ] ℂ) : realAnalyticSubalgebra I M V :=
  ⟨fun y => l (extChartAt I p y.1), mem_of_analyticAt I hV (g := l) fun _ _ => l.analyticAt _⟩

/-- The derivative of a coordinate of one chart in a direction of another chart. -/
theorem partialDeriv_chartFunctional {p q : M} {V : Opens M}
    (hp : (V : Set M) ⊆ (chartAt H p).source) (hq : (V : Set M) ⊆ (chartAt H q).source) (v : E)
    (l : E →L[ℝ] ℂ) (y : V) :
    (partialDeriv I q hq v (chartFunctional I p hp l)).1 y =
      l (tangentCoordChange I q p y.1 v) := by
  have he : chartRep I p (chartFunctional I p hp l).1 =ᶠ[𝓝 (extChartAt I p y.1)] l := by
    filter_upwards [eventually_symm_mem I y.2 (hp y.2), (isOpen_extChartAt_target p).mem_nhds
      ((extChartAt I p).map_source (by rw [extChartAt_source]; exact hp y.2))] with z hz hzt
    rw [chartRep, dif_pos hz]
    change l (extChartAt I p ((extChartAt I p).symm z)) = l z
    rw [(extChartAt I p).right_inv hzt]
  rw [partialDeriv_eq_fderiv I hp, he.fderiv_eq, l.fderiv]

variable (E) in
/-- A coordinate function of the model space, with complex values. -/
def coordFunctional (i : Fin (finrank ℝ E)) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i))

/-- The coordinate functionals have the values of the dual basis. -/
theorem coordFunctional_apply (i : Fin (finrank ℝ E)) (v : E) :
    coordFunctional E i v = ((finBasis ℝ E).repr v i : ℂ) :=
  rfl

/-- The coordinate functions of the chart at `p`. -/
abbrev coord (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source)
    (i : Fin (finrank ℝ E)) : realAnalyticSubalgebra I M V :=
  chartFunctional I p hV (coordFunctional E i)

/-- The coordinate derivations of the chart at `p`. -/
abbrev coordDeriv (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source)
    (i : Fin (finrank ℝ E)) :
    Derivation ℂ (realAnalyticSubalgebra I M V) (realAnalyticSubalgebra I M V) :=
  partialDeriv I p hV (finBasis ℝ E i)

/-- The partial derivatives of the coordinates. -/
theorem coordDeriv_coord (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source)
    (i j : Fin (finrank ℝ E)) :
    coordDeriv I p hV i (coord I p hV j) = if i = j then 1 else 0 :=
  Subtype.ext (funext fun y => by
    rw [partialDeriv_chartFunctional I hV,
      tangentCoordChange_self (by rw [extChartAt_source]; exact hV y.2), coordFunctional_apply,
      Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp)

/-- **The chain rule** for two charts. -/
theorem coordDeriv_eq_sum {p q : M} {V : Opens M}
    (hp : (V : Set M) ⊆ (chartAt H p).source) (hq : (V : Set M) ⊆ (chartAt H q).source)
    (i : Fin (finrank ℝ E)) (f : realAnalyticSubalgebra I M V) :
    coordDeriv I q hq i f =
      ∑ j, coordDeriv I q hq i (coord I p hp j) * coordDeriv I p hp j f :=
  Subtype.ext (funext fun y => by
    rw [partialDeriv_eq_fderiv I hp]
    conv_lhs => rw [← (finBasis ℝ E).sum_repr (tangentCoordChange I q p y.1 (finBasis ℝ E i))]
    rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (coordDeriv I q hq i (coord I p hp j)).1 y * (coordDeriv I p hp j f).1 y
    rw [partialDeriv_chartFunctional I hp, coordFunctional_apply, map_smul, partialDeriv_apply,
      Complex.real_smul])

end ComplementaryLemmas.DensityOperators
