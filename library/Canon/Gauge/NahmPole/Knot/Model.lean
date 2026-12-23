/-
Model solutions of the Kapustin–Witten equations along a straight knot in the boundary.
-/
import Canon.Gauge.NahmPole
import Canon.Gauge.PrincipalTriple
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Model knot solutions

In the half space with coordinates `(x⁰, x¹, x², y)` the knot is the axis `x¹ = x² = y = 0` and
`ζ = x¹ + i x²`.  For a group `G` with principal triple `t` the centraliser of `t₀` is a maximal
torus, and a label is a dominant cocharacter `H` of this torus, that is a dominant weight of the
Langlands dual group.  The model solution of label `H` is invariant along the knot, under
rotations about it and under scaling, and is a Nahm pole away from the knot.

## Main definitions

* `KapustinWitten.IsKnotLabel G t H`: `H` is a dominant weight of the dual
  group, as a cocharacter of `G`.
* `KapustinWitten.IsModelKnotSolution G t H A Φ`: the fields are the model solution of label `H`.
-/

open Set Filter
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff

noncomputable section

namespace KapustinWitten

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The element `H` of the Lie algebra of `G` is a **label of a knot**: a dominant weight of the
Langlands dual group `G^∨`, given as a dominant cocharacter `s ↦ exp(s H)` of the maximal torus
that centralises `t₀`.  It commutes with `t₀`, `exp(2π H) = 1`, and on the vectors of `𝔤_ℂ` that
`ad t₀` multiplies by `i` its eigenvalues are `i m` with `m ≥ 0`.

See more: mazzeo-witten-nahm-pole-boundary p.5
Convention: an irreducible representation of `G^∨` is given by its highest weight, which is a dominant cocharacter of `G`; dominant for the Weyl chamber of `-i ad t₀` (`t₁ - i t₂` has degree 1); the zero weight, the trivial representation, is allowed; meant for principal `t`, stated for any. -/
def IsKnotLabel (G : Submonoid (Matrix n n ℂ)) (t : Fin 3 → Matrix n n ℂ) (H : Matrix n n ℂ) :
    Prop :=
  H ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧ H * t 0 = t 0 * H ∧
    NormedSpace.exp ((2 * Real.pi) • H) = 1 ∧
    ∀ X ∈ Submodule.span ℂ (Gauge.lieAlgebra G), X ≠ 0 →
      t 0 * X - X * t 0 = Complex.I • X →
        ∀ m : ℝ, H * X - X * H = ((m : ℂ) * Complex.I) • X → 0 ≤ m

/-- The fields `(A, Φ)` on the half space are the **model knot solution** of the label `H`, for a
principal triple `t` and a dominant weight `H` of the dual group: they solve the Kapustin–Witten
equations at `t = 1` for `y > 0` and have the form fixed by a potential `Q`
with values in the Lie algebra that commutes with `t₀`, depends only on `r = |ζ|` and `y`, gains
`log c (t₀ + H)` under scaling by `c` and tends to `log y t₀ + log r H` at the boundary off the
knot: `A₀ = A_y = Φ_y = 0`, `A₁ = ∂₂Q`, `A₂ = -∂₁Q`, `Φ₀ = ∂_y Q` and, at `ζ ≠ 0`,
`Φ₁ - i Φ₂ = Ad(exp(iQ) exp(-i log ζ H)) (t₁ - i t₂)`.

See more: mazzeo-witten-nahm-pole-boundary p.5
Convention: the symmetric ansatz in its real gauge, knot along `x⁰`; orientation `(x⁰, x¹, x², y)`; the solution's smoothness up to the axis for `y > 0` is part of it; for `H = 0` and `Q = log y t₀` this is the Nahm pole. -/
def IsModelKnotSolution (G : Submonoid (Matrix n n ℂ)) (t : Fin 3 → Matrix n n ℂ)
    (H : Matrix n n ℂ) (A Φ : Coord → Fin 4 → Matrix n n ℂ) : Prop :=
  (Gauge.IsPrincipalTriple G t ∧ IsKnotLabel G t H) ∧
  ContDiffOn ℝ ∞ A {z | 0 < z 3} ∧ ContDiffOn ℝ ∞ Φ {z | 0 < z 3} ∧
  (∀ z : Coord, 0 < z 3 → (∀ μ, A z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      Φ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
    jetEquations 1 0 (jet A z) (jet Φ z) = 0) ∧
  ∃ Q : Coord → Matrix n n ℂ, ContDiffOn ℝ ∞ Q {z | 0 < z 3} ∧
    (∀ z : Coord, 0 < z 3 → Q z ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      Q z * t 0 = t 0 * Q z ∧
      (∀ w : Coord, w 3 = z 3 → w 1 ^ 2 + w 2 ^ 2 = z 1 ^ 2 + z 2 ^ 2 → Q w = Q z) ∧
      ∀ c : ℝ, 0 < c → Q (c • z) = Q z + Real.log c • (t 0 + H)) ∧
    (∀ z : Coord, z 3 = 0 → z 1 ^ 2 + z 2 ^ 2 ≠ 0 →
      Tendsto (fun w => Q w - Real.log (w 3) • t 0 -
          Real.log (Real.sqrt (w 1 ^ 2 + w 2 ^ 2)) • H) (𝓝[{w | 0 < w 3}] z) (𝓝 0)) ∧
    ∀ z : Coord, 0 < z 3 →
      (A z 0 = 0 ∧ A z 3 = 0 ∧ Φ z 3 = 0 ∧ A z 1 = fderiv ℝ Q z (Pi.single 2 1) ∧
        A z 2 = -fderiv ℝ Q z (Pi.single 1 1) ∧ Φ z 0 = fderiv ℝ Q z (Pi.single 3 1)) ∧
      (z 1 ^ 2 + z 2 ^ 2 ≠ 0 → Φ z 1 - Complex.I • Φ z 2 =
        NormedSpace.exp (Complex.I • Q z) *
          NormedSpace.exp ((-Complex.I * Complex.log ⟨z 1, z 2⟩) • H) *
          (t 1 - Complex.I • t 2) *
          (NormedSpace.exp ((Complex.I * Complex.log ⟨z 1, z 2⟩) • H) *
            NormedSpace.exp (-(Complex.I • Q z))))

end KapustinWitten

end
