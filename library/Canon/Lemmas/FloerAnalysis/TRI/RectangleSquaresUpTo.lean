/-
Sequences of rectangles of bounded multiplicity at the basepoints and their small squares.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndsOfRegular
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFlippedSquares

/-!
# Rectangles up to a multiplicity

The rectangles of index at most zero that wind at most `β` times about the basepoints are those
counted at the truncation `β`.  Their compactness needs little energy on small squares in three
regimes of the heights: converging in a regular family, growing in a family plumbed from two
families over triangles, and tending to zero in a flipped one (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.MultiDiagram.IsSequenceUpTo`: sequences of such rectangles.
* `FloerAnalysis.MultiDiagram.HasRegularRectanglesUpTo`: regular rectangles up to `β`.
* `FloerAnalysis.MultiAnalyticData.HasSmallSquaresUpTo`: the small squares.

## Main results

* `FloerAnalysis.MultiDiagram.neg_one_le_rectangleIndex_upTo`: the bound on the index.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis

namespace MultiDiagram

variable {N : ℕ} (D : MultiDiagram N) {i j l o : Fin N}

/-- A sequence of rectangles between four generators, each in a class of index at most zero that
winds at most `β` times about the basepoints. -/
def IsSequenceUpTo (Jr : RectangleFields D.Surface D.d) (β : ℤ) (x : D.Generator i j)
    (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
    (q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ n, ∃ R : D.RectClass x y z v, q n ∈ rectangleModuli Jr R ∧
    (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ β) ∧ ∃ μ, μ ≤ 0 ∧
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ

/-- The rectangles of the classes of index at most `0` that wind at most `β` times about the
basepoints are regular in their frame or in the turned one. -/
def HasRegularRectanglesUpTo (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j l o : Fin N)
    (Jr : RectangleFields D.Surface D.d) (β : ℤ) : Prop :=
  ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
    (R : D.RectClass x y z v), (∀ m r, HasRectangleWinding (D.w m) R r → r ≤ β) → ∀ μ, μ ≤ 0 →
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
    ∀ q ∈ rectangleModuli Jr R,
      (1 / 5 ≤ q.1 ∧ IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q) ∨
        IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
          (turnPair q)

variable {D} in
/-- **No rectangle of a regular family has a class of index less than `-1`.** -/
theorem neg_one_le_rectangleIndex_upTo {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Jr : RectangleFields D.Surface D.d} {β : ℤ} (hij : i ≠ j) (hio : i ≠ o)
    (hreg : D.HasRegularRectanglesUpTo p i j l o Jr β) {x : D.Generator i j}
    {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o} {R : D.RectClass x y z v}
    (hR : ∀ m r, HasRectangleWinding (D.w m) R r → r ≤ β)
    (hne : Nonempty ↥(rectangleModuli Jr R)) {ν : ℤ}
    (hν : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R ν) :
    -1 ≤ ν := by
  by_contra! hlt
  exact hlt.not_ge (index_add_one_nonneg_of_family (hreg x y z v R hR ν (by omega) hν) hν
    (hν.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve o)
      (D.pair i j hij).crosses (D.pair i o hio).crosses) (nonempty_coe_sort.1 hne))

end MultiDiagram

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- Sequences of rectangles of index at most zero that wind at most `β` times about the
basepoints, of bounded energy, have little of it on small squares: at converging heights in every
regular family, at growing ones in every family plumbed from `K₁` and `K₂`, and at heights tending
to zero in every family flipped from `K₃` and `K₄`. -/
structure HasSmallSquaresUpTo (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : Fin N → Fin N → D.PathOn)
    (i j l o : Fin N) (K₁ K₂ K₃ K₄ : D.FamilyOn)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : SymmetricProductSpace D.Surface D.d → W) (β : ℕ) : Prop where
  /-- At converging heights. -/
  converging : ∀ (σ : ℝ → ℝ) (Jr : RectangleFields D.Surface D.d),
    IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr →
    D.HasRegularRectanglesUpTo p i j l o Jr β →
    ∀ x y z v (E : ℝ≥0) q h₀, D.IsSequenceUpTo (i := i) (j := j) (l := l) (o := o) Jr β x y z v q →
      Tendsto (fun n => (q n).1) atTop (𝓝 h₀) → 0 < h₀ →
      (∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E) →
      HasSmallRectangleSquares e (fun n => (q n).1) (fun n => σ (q n).1) fun n => (q n).2
  /-- At growing heights. -/
  growing : ∀ (T TJ : ℝ) (Jr : RectangleFields D.Surface D.d),
    IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁ →
    IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂ →
    (∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain → Jr (2 * S, z) = rectangleFamily S K₁ K₂ z) →
    ∀ x y z v (E : ℝ≥0) q, D.IsSequenceUpTo (i := i) (j := j) (l := l) (o := o) Jr β x y z v q →
      Tendsto (fun n => (q n).1) atTop atTop →
      (∀ n, max (2 * TJ + 1) (2 * |T| + 10) ≤ (q n).1) →
      (∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E) →
      HasSmallRectangleSquares e (fun n => (q n).1) (fun _ => 0) fun n => (q n).2
  /-- At heights tending to zero. -/
  vanishing : ∀ (T lo : ℝ) (Jr : RectangleFields D.Surface D.d),
    IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃ →
    IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄ →
    0 < lo →
    (∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
      Jr (h, z) = flippedFamily h K₃ K₄ z) →
    ∀ x y z v (E : ℝ≥0) q, D.IsSequenceUpTo (i := i) (j := j) (l := l) (o := o) Jr β x y z v q →
      Tendsto (fun n => (q n).1) atTop (𝓝 0) →
      (∀ n, 2 * |T| + 10 ≤ 2 * dualModulus ((q n).1 / 2) ∧ (q n).1 ≤ min lo 1) →
      (∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E) →
      HasSmallFlippedSquares e (fun n => (q n).1) (fun n => 2 * dualModulus ((q n).1 / 2))
        fun n => (q n).2

end MultiAnalyticData

end FloerAnalysis
