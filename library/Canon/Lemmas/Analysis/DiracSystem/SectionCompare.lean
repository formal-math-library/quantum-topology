/-
Comparison of inner products of sections through their integrands.
-/
import Canon.Lemmas.Analysis.DiracSystem.Sections

/-!
# Comparing inner products of sections

Two systems of readings on one manifold, possibly with different fibres, whose integrands are
proportional or ordered give proportional or ordered inner products.

## Main results

* `DiracSystem.SectionCharts.sectionInner_eq_mul`: proportional integrands.
* `DiracSystem.SectionCharts.sectionInner_le_mul`: ordered integrands.
-/

open Module Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace DiracSystem.SectionCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {W W' : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
  {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  (X : SectionCharts I M W F) (Y : SectionCharts I M W' F') (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] [I.Boundaryless] [μ.IsAddHaarMeasure] in
/-- Proportional integrands give proportional inner products. -/
theorem sectionInner_eq_mul {p q : ∀ x, W x} {p' q' : ∀ x, W' x} (c : ℝ)
    (h : ∀ x, Y.innerDensity p' q' x = c * X.innerDensity p q x) :
    Y.sectionInner μ p' q' = c * X.sectionInner μ p q := by
  simp only [sectionInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Manifold.chartIntegral, Manifold.chartIntegral, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [h, smul_eq_mul]
  ring

omit [I.Boundaryless] in
/-- An integrand at most a multiple of another gives an inner product at most that multiple. -/
theorem sectionInner_le_mul (p : X.sections) (p' : Y.sections) (c : ℝ)
    (h : ∀ x, Y.innerDensity p'.1 p'.1 x ≤ c * X.innerDensity p.1 p.1 x) :
    Y.sectionInner μ p'.1 p'.1 ≤ c * X.sectionInner μ p.1 p.1 := by
  simp only [sectionInner, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Manifold.chartIntegral, Manifold.chartIntegral, ← integral_const_mul]
  refine setIntegral_mono_on
    (Y.integrableOn_innerDensity μ p' p' d
      ((Manifold.chartPartition I M).1 d).contMDiff.continuous (tsupport_chartPartition d))
    ((X.integrableOn_innerDensity μ p p d
      ((Manifold.chartPartition I M).1 d).contMDiff.continuous (tsupport_chartPartition d)).const_mul c)
    (Manifold.measurableSet_extChartAt_target I d) fun y _ => ?_
  simp only [smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (h _) ?_).trans (le_of_eq (by ring))
  exact mul_nonneg ((Manifold.chartPartition I M).1.nonneg d _) (abs_nonneg _)

end DiracSystem.SectionCharts

end
