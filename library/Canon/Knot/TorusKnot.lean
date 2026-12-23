/-
Torus knots in the 3-sphere, as a class of subsets.
-/
import Canon.Knot.Ambient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle

/-!
# Torus knots

A knot in the 3-sphere is a torus knot when it can be moved, by an ambient isotopy, onto the
standard unknotted torus.  In this file the 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`, a knot is a
subset of it, and the standard torus is the Clifford torus `|z₁| = |z₂|`.

* `Knot.IsTorusKnot K`: the subset `K` of the 3-sphere is ambient isotopic to a simple closed
  curve lying on the Clifford torus.

The class defined here contains the unknot.
-/

namespace Knot

/-- The Clifford torus in the unit sphere of `ℝ⁴`: the points `(x₀, x₁, x₂, x₃)` with
`x₀² + x₁² = x₂² + x₃²`, that is, the points `(z₁, z₂)` of the unit sphere of `ℂ²` with
`|z₁| = |z₂|`. -/
def cliffordTorus : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 0 ^ 2 + x.1 1 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2}

/-- A subset `K` of the 3-sphere (the unit sphere of `ℝ⁴`) is a *torus knot* if it is ambient
isotopic to a simple closed curve lying on the Clifford torus: there is a topological embedding
of the circle into the 3-sphere whose image is contained in the Clifford torus and is ambient
isotopic to `K`.

See more: purcell-hyperbolic-knot-theory p.19
Convention: the unknotted torus is the Clifford torus x₀² + x₁² = x₂² + x₃² in the unit sphere of ℝ⁴; a knot that can be embedded on it is read as a subset ambient isotopic to a simple closed curve on it, so the unknot is a torus knot, as a curve bounding a disc on the torus. -/
def IsTorusKnot (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ γ : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    Topology.IsEmbedding γ ∧ Set.range γ ⊆ cliffordTorus ∧ AmbientIsotopic K (Set.range γ)

end Knot
