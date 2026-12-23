/-
Regularity of a disk at its boundary and its convergence at the two ends of the strip.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.HeegaardFloer.StripMap

/-!
# Smoothness up to the boundary and exponential decay

A Whitney disk is a map of the closed unit disk, which without the points `±i` is the strip
`[0, 1] × ℝ` through `HeegaardFloer.stripMap`.  Two properties of such a map are defined here:
smoothness on the closed disk without `±i`, and convergence at the two ends of the strip,
exponentially fast together with all derivatives.

## Main definitions

* `FloerAnalysis.IsSmoothUpToBoundary I u`: the map `u` is smooth up to the boundary away
  from `±i`.
* `FloerAnalysis.ConvergesExponentially I f x`: the map `f` of a half-infinite strip converges
  to `x` exponentially fast with all derivatives as `t → +∞`.
* `FloerAnalysis.HasExponentialEnds I u x y`: read on the strip, the map `u` converges in this
  way to `x` as `t → -∞` and to `y` as `t → +∞`.
-/

open scoped Manifold ContDiff
open Set

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The map `u` of the closed unit disk into the manifold `X` is *smooth up to the boundary away
from `±i`*: on the closed disk without the two points `i` and `-i` it is smooth, at a point of
the circle in the sense of maps of a set with boundary, so that in charts all derivatives exist
within the closed disk and are continuous up to the circle.

See more: standard textbooks -/
def IsSmoothUpToBoundary [IsManifold I ∞ X] (u : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (HeegaardFloer.diskExtension u)
    (Metric.closedBall (0 : ℂ) 1 \ {Complex.I, -Complex.I})

/-- The half-infinite strip `[0, 1] × [R, ∞)`, with the coordinates `(s, t)`. -/
def halfStrip (R : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Ici R

/-- The map `f` of a half-infinite strip into the manifold `X` *converges to the point `x`
exponentially fast with all derivatives* as `t → +∞`: for some `δ > 0` and some `R`, the part
`[0, 1] × [R, ∞)` of the strip is mapped smoothly into the domain of the chart of `X` at `x`, and
there, for every `n`, the derivative of order `n` of the coordinates of `f` less those of `x` is
at most a constant times `e^{-δ t}` in norm.

See more: standard textbooks
Convention: one rate `δ` serves all orders of differentiation, the constant depending on the order; derivatives are taken in the preferred chart at `x`, whose choice does not matter, and within the closed half strip, so up to its edges. -/
def ConvergesExponentially [IsManifold I ∞ X] (f : ℝ × ℝ → X) (x : X) : Prop :=
  ∃ δ > 0, ∃ R : ℝ,
    MapsTo f (halfStrip R) (extChartAt I x).source ∧
    ContDiffOn ℝ ∞ (fun p => extChartAt I x (f p)) (halfStrip R) ∧
    ∀ n : ℕ, ∃ C : ℝ, ∀ p ∈ halfStrip R,
      ‖iteratedFDerivWithin ℝ n (fun q => extChartAt I x (f q) - extChartAt I x x)
        (halfStrip R) p‖ ≤ C * Real.exp (-δ * p.2)

/-- The map `u` of the closed unit disk, read in the coordinates `(s, t)` of the strip: its value
at the point of the disk that corresponds to `s + i t`. -/
noncomputable def stripForm (u : C(Metric.closedBall (0 : ℂ) 1, X)) (p : ℝ × ℝ) : X :=
  HeegaardFloer.diskExtension u (HeegaardFloer.stripMap (p.1 + p.2 * Complex.I))

/-- The map `u` of the closed unit disk *converges exponentially fast with all derivatives to `x`
and `y` at the ends of the strip*: in the coordinates `s + i t` of the strip `[0, 1] × ℝ`, with
which the disk without `±i` is identified, `-i` being the end `t = -∞`, it converges to `x` as
`t → -∞` and to `y` as `t → +∞`, each exponentially fast with all derivatives.

See more: standard textbooks
Convention: the point `s + i t` of the strip corresponds to the point `-i (e^{iπ(s + it)} - i) / (e^{iπ(s + it)} + i)` of the disk, as in `HeegaardFloer.moduliSpace`. -/
def HasExponentialEnds [IsManifold I ∞ X] (u : C(Metric.closedBall (0 : ℂ) 1, X)) (x y : X) :
    Prop :=
  ConvergesExponentially I (fun p => stripForm u (p.1, -p.2)) x ∧
    ConvergesExponentially I (stripForm u) y

end FloerAnalysis
