/-
Comparing inner products of sections of two bundles point by point.
-/
import Canon.Lemmas.Analysis.DiracSystem.Sections

/-!
# Inner products of sections from the pointwise ones

The inner product of families of vectors of a bundle only depends on the density and on the inner
products in the charts at the points.

## Main results

* `DiracSystem.SectionCharts.sectionInner_congr`, `sectionInner_eq_zero`.
-/

open MeasureTheory Filter
open scoped RealInnerProductSpace Manifold ContDiff

noncomputable section

namespace DiracSystem.SectionCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  {W' : M → Type*} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  (X : SectionCharts I M W F) (μ : Measure E)

omit [BorelSpace E] [I.Boundaryless] in
/-- Equal densities and equal inner products at the points give equal inner products. -/
theorem sectionInner_congr (Y : SectionCharts I M W' F') (hden : X.density = Y.density)
    {p q : ∀ x, W x} {p' q' : ∀ x, W' x}
    (h : ∀ x, ⟪X.coord x x (p x), X.coord x x (q x)⟫ = ⟪Y.coord x x (p' x), Y.coord x x (q' x)⟫) :
    X.sectionInner μ p q = Y.sectionInner μ p' q' := by
  have he : X.innerDensity p q = Y.innerDensity p' q' := funext fun x => by
    simp only [innerDensity, hden, h]
  simp only [sectionInner, he]

omit [BorelSpace E] [I.Boundaryless] in
/-- Families orthogonal at all points are orthogonal. -/
theorem sectionInner_eq_zero {p q : ∀ x, W x}
    (h : ∀ x, ⟪X.coord x x (p x), X.coord x x (q x)⟫ = 0) : X.sectionInner μ p q = 0 := by
  have he : X.innerDensity p q = 0 := funext fun x => by simp [innerDensity, h x]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp [he, Manifold.chartIntegral]

end DiracSystem.SectionCharts
