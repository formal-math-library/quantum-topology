/-
Bordered Heegaard diagrams on compact surfaces with one boundary circle.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Manifold.OrientedBoundary
import Canon.Surface.Basic
import Canon.Surface.Torus

/-!
# Bordered Heegaard diagrams on compact surfaces

A bordered Heegaard diagram is drawn on a compact oriented surface with one boundary circle; the
ends of the arcs and the basepoint make that circle a pointed matched circle.  The diagrams with a
complex structure of `BorderedFloer.AnalyticBorderedDiagram` are drawn on the surface with a disc
glued in, whose centre is the puncture.

## Main definitions

* `BorderedFloer.CompactBorderedDiagram Z`: the diagrams on compact surfaces with boundary `Z`.
* `BorderedFloer.CompactBorderedDiagram.IsComplementOfDisc`: such a diagram is what is left of a
  diagram with a complex structure when a round disc about the puncture is taken out.
-/

open scoped Manifold ContDiff Real
open Set

namespace BorderedFloer

/-- A bordered Heegaard diagram on a compact surface, with boundary the pointed matched circle `Z`:
an oriented surface of genus `g ≥ k` with one boundary circle; `g` circles `β` and `g - k` circles
`α` in its interior, and `2k` arcs `α` that run from boundary to boundary, transversely to it; a
basepoint on the boundary.  The curves of each family are disjoint, the two families cross
transversely, and neither separates the surface.  Along the oriented boundary the ends of the arcs
follow the basepoint as the points of `Z` do. -/
structure CompactBorderedDiagram {k : ℕ} (Z : PointedMatchedCircle k) : Type 1 where
  /-- The surface. -/
  Surface : Type
  [topology : TopologicalSpace Surface]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) Surface]
  [isManifold : IsManifold (𝓡∂ 2) ∞ Surface]
  /-- The orientation of the surface. -/
  orientation : Manifold.Orientation (𝓡∂ 2) Surface
  /-- The number `g - k` of α-circles. -/
  alphaCount : ℕ
  /-- The surface is compact of genus `g` with one boundary circle. -/
  isOfType : _root_.Surface.IsOfType Surface (k + alphaCount) 1 0
  /-- The β-circles. -/
  beta : Fin (k + alphaCount) → Circle → Surface
  /-- The α-circles. -/
  alpha : Fin alphaCount → Circle → Surface
  /-- The α-arcs, parametrised by the unit interval. -/
  arc : Fin (2 * k) → ℝ → Surface
  /-- The basepoint. -/
  basepoint : Surface
  /-- The circles are smooth, lie in the interior and are pairwise disjoint in each family. -/
  circle_spec : (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡∂ 2) ∞ (beta j) ∧
      range (beta j) ⊆ (𝓡∂ 2).interior Surface) ∧
    (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡∂ 2) ∞ (alpha i) ∧
      range (alpha i) ⊆ (𝓡∂ 2).interior Surface) ∧
    (Pairwise fun j j' => Disjoint (range (beta j)) (range (beta j'))) ∧
    Pairwise fun i i' => Disjoint (range (alpha i)) (range (alpha i'))
  /-- The arcs are simple and smooth, meet the boundary exactly in their ends, transversely, and
  are disjoint from one another and from the α-circles. -/
  arc_spec : (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (arc i) (Icc 0 1) ∧ InjOn (arc i) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arc i) (Icc 0 1) t ≠ 0 ∧
        ((𝓡∂ 2).IsBoundaryPoint (arc i t) ↔ t = 0 ∨ t = 1)) ∧
      Manifold.IsOutwardPointing (𝓡∂ 2) (arc i 0)
        (-mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arc i) (Icc 0 1) 0 (1 : ℝ)) ∧
      Manifold.IsOutwardPointing (𝓡∂ 2) (arc i 1)
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arc i) (Icc 0 1) 1 (1 : ℝ)) ∧
      ∀ i', Disjoint (arc i '' Icc 0 1) (range (alpha i'))) ∧
    Pairwise fun i i' => Disjoint (arc i '' Icc 0 1) (arc i' '' Icc 0 1)
  /-- The boundary circle, run through from the basepoint in its direction, meets the ends of the
  arcs in the order of the points of `Z`. -/
  boundary_spec : ∃ (rim : Circle → Surface) (foot : Fin (4 * k) → ℝ),
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ rim ∧
    _root_.Surface.circleOrientation.IsBoundary rim orientation ∧ rim 1 = basepoint ∧
    StrictMono foot ∧ (∀ q, foot q ∈ Ioo 0 (2 * π)) ∧
    ∀ i, ∀ s ∈ Ico 0 (2 * π), rim (Circle.exp s) ∈ arc i '' Icc 0 1 ↔
      ∃ q, Z.matching q = i ∧ s = foot q
  /-- β-circles cross α-circles and arcs transversely. -/
  transverse : (∀ i j s t, alpha i s = beta j t →
      LinearMap.range (mfderiv (𝓡 1) (𝓡∂ 2) (alpha i) s).toLinearMap ⊔
        LinearMap.range (mfderiv (𝓡 1) (𝓡∂ 2) (beta j) t).toLinearMap = ⊤) ∧
    ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, arc i s = beta j t →
      LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arc i) (Icc 0 1) s).toLinearMap ⊔
        LinearMap.range (mfderiv (𝓡 1) (𝓡∂ 2) (beta j) t).toLinearMap = ⊤
  /-- The complements of the two families are connected. -/
  connected : IsConnected ((⋃ i, range (alpha i)) ∪ ⋃ i, arc i '' Icc 0 1)ᶜ ∧
    IsConnected (⋃ j, range (beta j))ᶜ

namespace CompactBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (D : CompactBorderedDiagram Z)

instance : TopologicalSpace D.Surface := D.topology

instance : ChartedSpace (EuclideanHalfSpace 2) D.Surface := D.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ D.Surface := D.isManifold

/-- The map `Φ` identifies the diagram `D` with what is left of the diagram `H` when the open disc
of radius `r` about the puncture is taken out: it is a smooth embedding that preserves orientation,
it carries the circles to those of `H` and the arcs to the parts of the arcs of `H` outside the
disc, and the basepoint lies in the direction of that of `H`. -/
structure IsComplementOfDisc (H : AnalyticBorderedDiagram Z) (r : ℝ) (Φ : D.Surface → H.Surface) :
    Prop where
  /-- The map is smooth and injective, and its differentials take positive frames to positive
  frames. -/
  smooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ Φ ∧ Function.Injective Φ ∧
    ∀ (x : D.Surface) (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡∂ 2) x)), b.orientation = D.orientation.toFun x →
      let v : Fin 2 → ℂ := fun i =>
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ x (b (i.cast finrank_euclideanSpace_fin.symm))
      0 < ((starRingEnd ℂ) (v 0) * v 1).im
  /-- Its image is the complement of the disc. -/
  range_eq : range Φ = (H.endChart.symm '' Metric.ball 0 r)ᶜ
  /-- The two diagrams have the same number of circles. -/
  alphaCount_eq : D.alphaCount = H.alphaCount
  /-- The β-circles correspond. -/
  beta_eq : ∀ j t, Φ (D.beta j t) = H.beta (j.cast (by rw [alphaCount_eq])) t
  /-- The α-circles correspond. -/
  alpha_eq : ∀ i t, Φ (D.alpha i t) = H.alpha (i.cast alphaCount_eq) t
  /-- The arcs correspond. -/
  arc_eq : ∀ i, Φ '' (D.arc i '' Icc 0 1) = range (H.arc i) \ H.endChart.symm '' Metric.ball 0 r
  /-- The basepoints correspond. -/
  basepoint_eq : Φ D.basepoint = H.endChart.symm r

end CompactBorderedDiagram

end BorderedFloer
