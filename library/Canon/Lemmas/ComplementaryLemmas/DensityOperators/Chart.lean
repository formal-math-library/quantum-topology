/-
Real analytic functions on a manifold, read in a chart, and their partial derivatives.
-/
import Canon.Geometry.Manifold.Analytic.Distribution
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Partial derivatives in a chart

On an open set `V` in the domain of the chart at `p`, the real analytic functions have the partial
derivatives of the chart, `ComplementaryLemmas.DensityOperators.partialDeriv`.

-/

universe u

open scoped Manifold Topology ContDiff
open TopologicalSpace Set

noncomputable section

namespace ComplementaryLemmas.DensityOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M]

open Classical in
/-- A function on an open set, read in the chart at `p` and extended by zero. -/
def chartRep (p : M) {V : Opens M} (f : V → ℂ) (z : E) : ℂ :=
  if h : (extChartAt I p).symm z ∈ V then f ⟨_, h⟩ else 0

omit [FiniteDimensional ℝ E] in
/-- The representative in the chart has the values of the function. -/
theorem chartRep_extChartAt {p : M} {V : Opens M} (f : V → ℂ) (y : V)
    (hy : y.1 ∈ (chartAt H p).source) : chartRep I p f (extChartAt I p y.1) = f y := by
  have h : (extChartAt I p).symm (extChartAt I p y.1) = y.1 :=
    (extChartAt I p).left_inv (by rwa [extChartAt_source])
  have h' : (extChartAt I p).symm (extChartAt I p y.1) ∈ V := h.symm ▸ y.2
  rw [chartRep, dif_pos h']
  exact congrArg f (Subtype.ext h)

omit [FiniteDimensional ℝ E] in
/-- The representative of a sum. -/
theorem chartRep_add (p : M) {V : Opens M} (f g : V → ℂ) :
    chartRep I p (f + g) = chartRep I p f + chartRep I p g :=
  funext fun z => by
    by_cases hz : (extChartAt I p).symm z ∈ V
    · simp only [chartRep, dif_pos hz, Pi.add_apply]
    · simp only [chartRep, dif_neg hz, Pi.add_apply, add_zero]

omit [FiniteDimensional ℝ E] in
/-- The representative of a product. -/
theorem chartRep_mul (p : M) {V : Opens M} (f g : V → ℂ) :
    chartRep I p (f * g) = chartRep I p f * chartRep I p g :=
  funext fun z => by
    by_cases hz : (extChartAt I p).symm z ∈ V
    · simp only [chartRep, dif_pos hz, Pi.mul_apply]
    · simp only [chartRep, dif_neg hz, Pi.mul_apply, mul_zero]

omit [FiniteDimensional ℝ E] in
/-- The representative of a multiple. -/
theorem chartRep_smul (p : M) {V : Opens M} (c : ℂ) (f : V → ℂ) :
    chartRep I p (c • f) = c • chartRep I p f :=
  funext fun z => by
    by_cases hz : (extChartAt I p).symm z ∈ V
    · simp only [chartRep, dif_pos hz, Pi.smul_apply]
    · simp only [chartRep, dif_neg hz, Pi.smul_apply, smul_zero]

variable [IsManifold I ω M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [IsManifold I ω M] [I.Boundaryless] in
/-- Near a point of the chart, the inverse of the chart takes values in a given neighbourhood. -/
theorem eventually_symm_mem {p : M} {V : Opens M} {y : M} (hV : y ∈ V)
    (hy : y ∈ (chartAt H p).source) :
    ∀ᶠ z in 𝓝 (extChartAt I p y), (extChartAt I p).symm z ∈ V := by
  have hys : y ∈ (extChartAt I p).source := by rwa [extChartAt_source]
  have hc := (continuousAt_extChartAt_symm'' ((extChartAt I p).map_source hys)).tendsto
  rw [(extChartAt I p).left_inv hys] at hc
  exact hc.eventually (V.isOpen.mem_nhds hV)

omit [FiniteDimensional ℝ E] [IsManifold I ω M] [I.Boundaryless] in
/-- The representative of a restriction is the same near the point. -/
theorem chartRep_restrict_eventuallyEq {p : M} {V W : Opens M} (hWV : W ≤ V) (f : V → ℂ) {y : M}
    (hW : y ∈ W) (hy : y ∈ (chartAt H p).source) :
    chartRep I p (fun x : W => f ⟨x.1, hWV x.2⟩) =ᶠ[𝓝 (extChartAt I p y)] chartRep I p f := by
  filter_upwards [eventually_symm_mem I hW hy] with z hz
  rw [chartRep, chartRep, dif_pos hz, dif_pos (hWV hz)]

/-- The representative of a real analytic function is analytic. -/
theorem analyticAt_chartRep {p : M} {V : Opens M} (f : realAnalyticSubalgebra I M V) {y : M}
    (hV : y ∈ V) (hy : y ∈ (chartAt H p).source) :
    AnalyticAt ℝ (chartRep I p f.1) (extChartAt I p y) := by
  classical
  let a' : M → ℂ := fun x => if hx : x ∈ V then f.1 ⟨x, hx⟩ else 0
  have ea : (fun x : V => a' x) = f.1 := funext fun x => dif_pos x.2
  have ha : ContMDiffAt I 𝓘(ℝ, ℂ) ω a' y :=
    contMDiffAt_subtype_iff.1 (ea ▸ (f.2 ⟨y, hV⟩ : ContMDiffAt I 𝓘(ℝ, ℂ) ω f.1 ⟨y, hV⟩))
  have h := contMDiffWithinAt_iff_contDiffWithinAt.1
    ((contMDiffAt_iff_source_of_mem_source (x := p) hy).1 ha)
  rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at h
  exact h.analyticAt

omit [I.Boundaryless] in
/-- A function that is analytic in the chart is a real analytic function. -/
theorem mem_of_analyticAt {p : M} {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source)
    {g : E → ℂ} (hg : ∀ y ∈ V, AnalyticAt ℝ g (extChartAt I p y)) :
    (fun y : V => g (extChartAt I p y.1)) ∈ realAnalyticSubalgebra I M V := by
  show ContMDiff I 𝓘(ℝ, ℂ) ω _
  intro y
  exact contMDiffAt_subtype_iff.2 ((hg y.1 y.2).contDiffAt.contMDiffAt.comp y.1
    (contMDiffAt_extChartAt' (hV y.2)))

/-- The partial derivative of real analytic functions in the direction `v` of the chart at `p`. -/
def partialDeriv (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source) (v : E) :
    Derivation ℂ (realAnalyticSubalgebra I M V) (realAnalyticSubalgebra I M V) :=
  have hd (f : realAnalyticSubalgebra I M V) (y : V) :
      DifferentiableAt ℝ (chartRep I p f.1) (extChartAt I p y.1) :=
    (analyticAt_chartRep I f y.2 (hV y.2)).differentiableAt
  Derivation.mk'
    { toFun := fun f => ⟨fun y => fderiv ℝ (chartRep I p f.1) (extChartAt I p y.1) v,
        mem_of_analyticAt I hV (g := fun z => fderiv ℝ (chartRep I p f.1) z v) fun y hy =>
          ((ContinuousLinearMap.apply ℝ ℂ v).analyticAt _).comp
            (analyticAt_chartRep I f hy (hV hy)).fderiv⟩
      map_add' := fun f g => Subtype.ext (funext fun y => by
        have h : chartRep I p (f + g).1 = chartRep I p f.1 + chartRep I p g.1 :=
          chartRep_add I p f.1 g.1
        change fderiv ℝ (chartRep I p (f + g).1) _ v = _
        rw [h, fderiv_add (hd f y) (hd g y)]
        rfl)
      map_smul' := fun c f => Subtype.ext (funext fun y => by
        have h : chartRep I p (c • f).1 = c • chartRep I p f.1 := chartRep_smul I p c f.1
        change fderiv ℝ (chartRep I p (c • f).1) _ v = _
        rw [h, fderiv_const_smul (hd f y)]
        rfl) }
    fun f g => Subtype.ext (funext fun y => by
      have h : chartRep I p (f * g).1 = chartRep I p f.1 * chartRep I p g.1 :=
        chartRep_mul I p f.1 g.1
      change fderiv ℝ (chartRep I p (f * g).1) _ v = f.1 y * _ + g.1 y * _
      rw [h, fderiv_mul (hd f y) (hd g y), ← chartRep_extChartAt I f.1 y (hV y.2),
        ← chartRep_extChartAt I g.1 y (hV y.2)]
      rfl)

/-- The value of a directional derivative. -/
@[simp]
theorem partialDeriv_apply (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source) (v : E)
    (f : realAnalyticSubalgebra I M V) (y : V) :
    (partialDeriv I p hV v f).1 y = fderiv ℝ (chartRep I p f.1) (extChartAt I p y.1) v :=
  rfl

/-- The partial derivative commutes with restriction. -/
theorem partialDeriv_restrict (p : M) {V W : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source)
    (hWV : W ≤ V) (v : E) (f : realAnalyticSubalgebra I M V) :
    partialDeriv I p ((SetLike.coe_subset_coe.2 hWV).trans hV) v (realAnalyticRestrict hWV f) =
      realAnalyticRestrict hWV (partialDeriv I p hV v f) :=
  Subtype.ext (funext fun y => by
    rw [partialDeriv_apply]
    exact congrArg (fun L : E →L[ℝ] ℂ => L v)
      (chartRep_restrict_eventuallyEq I hWV f.1 y.2 (hV (hWV y.2))).fderiv_eq)

/-- The representative of a partial derivative. -/
theorem chartRep_partialDeriv (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source)
    (v : E) (f : realAnalyticSubalgebra I M V) {y : M} (hy : y ∈ V) :
    chartRep I p (partialDeriv I p hV v f).1 =ᶠ[𝓝 (extChartAt I p y)]
      fun z => fderiv ℝ (chartRep I p f.1) z v := by
  filter_upwards [eventually_symm_mem I hy (hV hy), (isOpen_extChartAt_target p).mem_nhds
    ((extChartAt I p).map_source (by rw [extChartAt_source]; exact hV hy))] with z hz hzt
  have := chartRep_extChartAt I (p := p) (partialDeriv I p hV v f).1 ⟨_, hz⟩ (hV hz)
  rw [(extChartAt I p).right_inv hzt] at this
  rw [this, partialDeriv_apply, (extChartAt I p).right_inv hzt]

/-- Partial derivatives commute. -/
theorem partialDeriv_comm (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source)
    (v w : E) (f : realAnalyticSubalgebra I M V) :
    partialDeriv I p hV v (partialDeriv I p hV w f) =
      partialDeriv I p hV w (partialDeriv I p hV v f) :=
  Subtype.ext (funext fun y => by
    have ha := analyticAt_chartRep I f y.2 (hV y.2)
    have hs := ha.contDiffAt.isSymmSndFDerivAt_of_omega
    have h (v w : E) : fderiv ℝ (fun z => fderiv ℝ (chartRep I p f.1) z w) (extChartAt I p y.1) v =
        fderiv ℝ (fderiv ℝ (chartRep I p f.1)) (extChartAt I p y.1) v w := by
      rw [fderiv_clm_apply ha.fderiv.differentiableAt (differentiableAt_const w)]
      simp
    rw [partialDeriv_apply, partialDeriv_apply, (chartRep_partialDeriv I p hV w f y.2).fderiv_eq,
      (chartRep_partialDeriv I p hV v f y.2).fderiv_eq, h, h]
    exact hs v w)

end ComplementaryLemmas.DensityOperators
