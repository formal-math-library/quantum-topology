/-
The Lagrangian of a torus knot in the resolved conifold.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The brane of a torus knot

The resolved conifold `xs = wt`, `ys = zt` lies over the conifold `xz = yw`, which is the cotangent
bundle of the three-sphere with the zero section collapsed to a point.  A torus knot lifts to a
circle in this bundle away from the zero section, and the conormal bundle of the knot, translated in
each fibre so that it contains the circle, is the image of a Lagrangian of the resolved conifold.
This is the brane.  It lies in the chart with the coordinates `x`, `y` and `ζ = s / t`.

## Main definitions

* `GromovWitten.TorusKnotBrane.toCotangent`: the map from the conifold to the cotangent bundle.
* `GromovWitten.TorusKnotBrane.radialMap`: the radial map.
* `GromovWitten.TorusKnotBrane.shiftedConormal`: the translated conormal bundle of a path.
* `GromovWitten.TorusKnotBrane.discMap`: the disc and its coverings.
* `GromovWitten.TorusKnotBrane.brane`: the Lagrangian of a torus knot.
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane

open Complex ComplexConjugate

/-- The symplectomorphism `φ₀` from the conifold `xz = yw` without its vertex to the cotangent
bundle of the three-sphere without its zero section.  The bundle consists of the pairs `(u, v)` of
orthogonal vectors of `ℝ⁴` with `|u| = 1`.  In the coordinates `x = z₁ + i z₂`, `z = z₁ - i z₂`,
`y = -z₃ - i z₄`, `w = z₃ - i z₄` the real part `X` and the imaginary part `Y` of `(z₁, …, z₄)` are
sent to `(X / |X|, -|X| Y)`.  Here `ℝ⁴` is written as `ℂ²`, by `(u₁ + i u₂, u₃ + i u₄)`. -/
def toCotangent (p : Fin 4 → ℂ) : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) :=
  let X : EuclideanSpace ℂ (Fin 2) := !₂[(p 0 + conj (p 2)) / 2, (conj (p 3) - p 1) / 2]
  let Y : EuclideanSpace ℂ (Fin 2) :=
    !₂[(p 0 - conj (p 2)) / (2 * I), -(conj (p 3) + p 1) / (2 * I)]
  ((‖X‖⁻¹ : ℂ) • X, (-‖X‖ : ℂ) • Y)

/-- The radial map `ϱ_ε`, which moves the coordinates `(y, z)` away from the ball of radius `ε`. -/
def radialMap (ε : ℝ) (p : Fin 4 → ℂ) : Fin 4 → ℂ :=
  let r : ℝ := √(‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 + ε ^ 2) / √(‖p 1‖ ^ 2 + ‖p 2‖ ^ 2)
  ![p 0, r * p 1, r * p 2, p 3]

/-- The image in the cotangent bundle of the point of the resolved conifold with the coordinates
`x`, `y` and `ζ = s / t`, for which `z = yζ` and `w = xζ`. -/
def cotangentPoint (ε : ℝ) (p : Fin 3 → ℂ) : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) :=
  toCotangent (radialMap ε ![p 0, p 1, p 1 * p 2, p 0 * p 2])

/-- The conormal bundle of the path `u(t)` in the three-sphere, translated in each fibre to contain
`(u(t), v(t))`: the covectors at `u(t)` whose difference from `v(t)` annihilates the velocity. -/
def shiftedConormal (γ : ℝ → EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :
    Set (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  {q | ∃ t, q.1 = (γ t).1 ∧ (inner ℂ q.1 q.2).re = 0 ∧
    (inner ℂ (q.2 - (γ t).2) (deriv (fun t => (γ t).1) t)).re = 0}

/-- The holomorphic disc `t ↦ (t^(Qμ), t^(Pμ), 0)`, `|t| ≤ 1`, in the coordinates `x`, `y`, `ζ`: the
covering of degree `μ` of the disc bounded by the `(P, Q)` torus knot. -/
def discMap (P Q μ : ℕ) (t : ℂ) : Fin 3 → ℂ :=
  ![t ^ (Q * μ), t ^ (P * μ), 0]

/-- The **brane** `L_(P,Q)` of the `(P, Q)` torus knot in the resolved conifold, in the coordinates
`x`, `y` and `ζ = s / t`.  The knot is lifted to the path `(e^(iQθ), e^(iPθ), 0)`.  A point of the
brane is one whose image in the cotangent bundle of the three-sphere lies in the conormal bundle of
the knot, translated in each fibre so that it contains the image of the path.  The brane meets the
surface `x = 0` if `Q < P (1 + ε²)`, although p.39 of dsv-large-n-duality says that it does not.  It
is the preimage of the translated conormal bundle in the whole resolved conifold:
`FurtherNotions.TorusKnotBrane.toCotangent_mem_shiftedConormal_iff_mem_brane`.  It is Lagrangian at each
of its points: the tangent space has dimension three
(`Supplements.TorusKnotBrane.finrank_braneTangent`), and the Kähler form of parameter `ε` vanishes
on it (`Supplements.TorusKnotBrane.kahlerForm_eq_zero`).

See more: fang-zong-topological-recursion-conifold p.8
See more: fang-zong-topological-recursion-conifold p.7
Convention: the chart `t ≠ 0` contains the brane, and `y ≠ 0` is the domain of the map to the cotangent bundle in it; `φ₀` is written out as on p.6 of dsv-large-n-duality; the covectors have the length `a = 1/2`, so that the brane bounds the disc `|t| ≤ 1` of p.16; for `ε > 0` and coprime positive `P`, `Q`. -/
def brane (P Q : ℕ) (ε : ℝ) : Set (Fin 3 → ℂ) :=
  {p | p 1 ≠ 0 ∧ cotangentPoint ε p ∈
    shiftedConormal fun θ => cotangentPoint ε (discMap P Q 1 (exp (θ * I)))}

/-- The tangent space of the brane at a point, spanned by the directions of its tangent cone. -/
def braneTangent (P Q : ℕ) (ε : ℝ) (p : Fin 3 → ℂ) : Submodule ℝ (Fin 3 → ℂ) :=
  Submodule.span ℝ (tangentConeAt ℝ (brane P Q ε) p)

/-- The action of the circle on the chart, with the weights `Q` on `x`, `P` on `y` and `-(P + Q)` on
`ζ`. -/
def rotation (P Q : ℕ) (c : Circle) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => c ^ ((![Q, P, -(P + Q)] : Fin 3 → ℤ) i) • p i

end GromovWitten.TorusKnotBrane
