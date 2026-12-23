/-
The terms that two merging sheets add to the equation of a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoublePair
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleTerm

/-!
# The terms of two merging sheets

The cut off small terms of a pair of merging sheets add to the equation in the chart of each of
the two discs a term affine in the difference of the readings, supported where the cut-off falls.

## Main definitions

* `BorderedFloer.Strips.East.DoublePair.bump`: the cut-off on the plane.
* `BorderedFloer.Strips.East.DoublePair.sheetTerm`: the term of a sheet.
* `BorderedFloer.Strips.East.DoublePair.chartTerm`: the term of a chart.

## Main results

* `BorderedFloer.Strips.East.DoublePair.chartTerm_chart`: the chart of a sheet has its term.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)

/-- The cut-off of the correction on the plane. -/
def bump (x : ℝ × ℝ) : ℝ :=
  D.cut (edgeCoord t₀ x)

/-- It is smooth and lies in the unit interval. -/
theorem contDiff_bump : ContDiff ℝ ∞ D.bump ∧ ∀ x, D.bump x ∈ Icc (0 : ℝ) 1 :=
  ⟨D.cut.contDiff.comp contDiff_edgeCoord, fun _ => ⟨D.cut.nonneg, D.cut.le_one⟩⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The term that merging adds to the equation of a sheet. -/
def sheetTerm (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) (k : Bool) (x : ℝ × ℝ) :
    ℂ :=
  let w := edgeCoord t₀ x
  let k₁ := sheetCorrection (D.left + D.right - D.lower) D.left D.right s.1 s.2 w
  let k₂ := sheetCorrection D.lower D.right D.left s.1 s.2 w
  let χ := D.bump x
  let μ := sheetMixing s.1 s.2 w
  cutDerivative D.bump x * if k then
    coupledShift χ μ k₁ k₂ + coupledGain χ μ * D.readingDiff η w
  else coupledShift χ μ k₂ k₁ - coupledGain χ μ * D.readingDiff η w

/-- The term that merging adds to the equation of a chart. -/
def chartTerm (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) (i : Fin M.cover.size)
    (x : ℝ × ℝ) : ℂ :=
  ∑ k, if D.chart k = i then D.sheetTerm s η k x else 0

/-- **The chart of a sheet has its term.** -/
theorem chartTerm_chart (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) (k : Bool)
    (x : ℝ × ℝ) : D.chartTerm s η (D.chart k) x = D.sheetTerm s η k x := by
  rw [chartTerm, Fintype.sum_eq_single k fun k' hk' => if_neg (D.injective_chart.ne hk'),
    if_pos rfl]

end BorderedFloer.Strips.East.DoublePair
