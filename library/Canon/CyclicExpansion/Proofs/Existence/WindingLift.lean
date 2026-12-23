import Canon.CyclicExpansion.Proofs.Existence.ColourRule
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Curve systems lifted with windings, and their colour assignments

A lift of a family of disjoint curves to the product of the surface with the circle runs over each
curve and is framed along the circle; in the circle it winds a given number of times. A colouring
by the colours `1, …, r - 1` weighs a curve by a power of the two colours on its sides.

## Main definitions

* `Canon.CurveSystem.IsLift`: the lifts with given windings.
* `Canon.CurveSystem.colourings`: the colourings inside the range of the level.
* `Canon.CurveSystem.IsSideColours`: the colours to the left and to the right of a curve.
* `Canon.windingPhase`: the weight of a curve.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace Canon

/-- The circle run once round by the unit interval is smooth. -/
theorem contMDiff_circleTurn :
    ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun s : ℝ => Circle.exp (2 * π * s) :=
  contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

namespace CurveSystem

/-- The framed link `L` lies over the curves of `C`, in their order and with their parameters, is
framed by the velocity of the circle and winds `b i` times round it along the `i`-th curve. -/
def IsLift (C : CurveSystem X) (b : Fin C.numCurves → ℤ)
    (L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)) : Prop :=
  ∃ (h : L.numComponents = C.numCurves) (θ : Fin C.numCurves → ℝ → ℝ),
    (∀ i, ContDiff ℝ ∞ (θ i)) ∧ (∀ i t, θ i (t + 1) = θ i t + b i) ∧
      ∀ i t, L.band (Fin.cast h.symm i) t =
        tangentMap 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 1))
          (fun s : ℝ => (C.curve i t, Circle.exp (2 * π * s))) ⟨θ i t, (1 : ℝ)⟩

/-- The colourings by the colours `1, …, r - 1`, zero on the curves. -/
def colourings (C : CurveSystem X) (r : ℕ) : Set (X → ℤ) :=
  {σ | C.IsColouring σ ∧ (∀ x ∈ C.support, σ x = 0) ∧
    ∀ x ∉ C.support, σ x ∈ Ioo 0 (r : ℤ)}

/-- The colouring has the colour `l` to the left of the `i`-th curve and `r` to its right, next to
the curve. -/
def IsSideColours (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X) (σ : X → ℤ)
    (i : Fin C.numCurves) (l r : ℤ) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin 2) → X, ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
    (∀ p, PreservesOrientationAt (standardOrientation 2) o e p) ∧
    (∀ t : ℝ, e !₂[t, 0] = C.curve i t) ∧
    ∀ p, p 1 ∈ Ioo (0 : ℝ) 1 → σ (e p) = l ∧ σ (e !₂[p 0, -(p 1)]) = r

end CurveSystem

/-- The weight of a curve winding `b` times between the colours `l` and `r`, which differ by one:
`(-A ^ ±(2 s + 1)) ^ b` for `{l, r} = {s, s + 1}`. -/
def windingPhase (A : ℂˣ) (b l r : ℤ) : ℂ := (((-1 : ℂˣ) ^ b * A ^ (b * (l * l - r * r)) : ℂˣ) : ℂ)

end Canon

end
