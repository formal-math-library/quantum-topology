/-
Skein modules of the torus knots T(2, 2p + 1) and of the figure-eight knot under the rank-one
double affine Hecke algebra with two parameters.
-/
import Canon.DAHA.RankOne.InducedModule
import Canon.DAHA.RankOne.Operators
import Canon.Knot.FigureEight
import Canon.Knot.Torus
import Canon.Skein.PeripheralAction
import Mathlib.Analysis.Complex.Basic

/-!
# Two-parameter deformations for torus knots and the figure-eight knot

The nonsymmetric skein module of a knot is a module over `A_q ⋊ ℤ/2`. For the torus knots
`T(2, 2p + 1)` and for the figure-eight knot it lies in its localisation at the nonzero polynomials
in `X`, and there every double affine Hecke algebra with parameters `(t₁, t₂, 1, 1)` maps it into
itself.

## Main statements

* `FurtherTheorems.BerestSamuelson.torusKnot_deformed_action`: the torus knots.
* `FurtherTheorems.BerestSamuelson.figureEight_deformed_action`: the figure-eight knot.
-/

open scoped Manifold
open Metric

noncomputable section

namespace FurtherTheorems.BerestSamuelson

open DAHA.RankOne Skein

/-- Let `q = A` be a nonzero complex number that is not a root of unity, `K` the torus knot
`T(2, 2p + 1)` and `M` its nonsymmetric skein module, the boundary torus acting on the skein module
of the complement in exactly one way. Then `M` embeds in its localisation `M^loc`, and for all
nonzero `t₁`, `t₂` the algebra `H_{q,t₁,t₂,1,1}` inside `D_q` maps `M` into itself. The operator
`U₀ = (1 - q² X²)⁻¹ (1 - s Y)` does so too, and for every module over `A_q ⋊ ℤ/2` that is the same
as being preserved by all these algebras.

Convention: q = A is a complex number and no root of unity, the case for which the source defines the nonsymmetric skein module; p is any integer; s is the operator T₁ at t₃ = t₄ = 1.

Catalogue: qt-thm-w-part-berest-samuelson-daha-skein-1 -/
theorem torusKnot_deformed_action (A : ℂˣ) (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1) (p : ℤ) :
    let K := Knot.torusKnot 2 (2 * p + 1)
      (Int.isCoprime_iff_gcd_eq_one.1 (Int.isCoprime_two_left.2 (odd_two_mul_add_one p)))
    (∃! ρ, IsKnotPeripheralAction (R := ℂ) K A ρ) ∧
    ∃ u : (DifferenceAlgebra ℂ A)ˣ,
      (u : DifferenceAlgebra ℂ A) = toDifferenceAlgebra A
        (1 - (A : ℂ) ^ 2 • ofTorus A (QuantumTorus.e A detForm (2, 0))) ∧
      let U₀ : DifferenceAlgebra ℂ A := ↑u⁻¹ * (1 - demazureLusztigOperator A 1 1 *
        toDifferenceAlgebra A (ofTorus A (QuantumTorus.e A detForm (0, 1))))
      (∀ ρ, IsKnotPeripheralAction (R := ℂ) K A ρ →
        Function.Injective (β := LocalizedInducedModule ρ) (localizationMap A (InducedModule ρ)) ∧
        (∀ t₁ t₂ : ℂˣ, ∀ a ∈ deformedAlgebra A t₁ t₂, ∀ x : InducedModule ρ, ∃ y,
          a • localizationMap A (InducedModule ρ) x = localizationMap A (InducedModule ρ) y) ∧
        ∀ x : InducedModule ρ, ∃ y,
          U₀ • localizationMap A (InducedModule ρ) x = localizationMap A (InducedModule ρ) y) ∧
      ∀ (N : Type) [AddCommGroup N] [Module (CrossedProduct ℂ A) N] [Module ℂ N]
        [IsScalarTower ℂ (CrossedProduct ℂ A) N],
        (∀ t₁ t₂ : ℂˣ, ∀ a ∈ deformedAlgebra A t₁ t₂, ∀ x : N, ∃ y,
          a • localizationMap A N x = localizationMap A N y) ↔
        ∀ x : N, ∃ y, U₀ • localizationMap A N x = localizationMap A N y :=
  sorry

/-- Let `q = A` be a nonzero complex number that is not a root of unity, `K` a figure-eight knot
and `M` its nonsymmetric skein module, the boundary torus acting on the skein module of the
complement in exactly one way. Then `M` embeds in its localisation `M^loc`, and for all nonzero
`t₁`, `t₂` the algebra `H_{q,t₁,t₂,1,1}`, which `X^{±1}`, `T₁ = s` and `T₀` generate inside `D_q`,
maps `M` into itself.

Convention: q = A is a complex number and no root of unity, the case for which the source defines the nonsymmetric skein module.

Catalogue: qt-thm-w-part-berest-samuelson-daha-skein-2 -/
theorem figureEight_deformed_action (A : ℂˣ) (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    (∃! ρ, IsKnotPeripheralAction (R := ℂ) K A ρ) ∧
    ∀ ρ, IsKnotPeripheralAction (R := ℂ) K A ρ →
      Function.Injective (β := LocalizedInducedModule ρ) (localizationMap A (InducedModule ρ)) ∧
      ∀ t₁ t₂ : ℂˣ, ∀ a ∈ deformedAlgebra A t₁ t₂, ∀ x : InducedModule ρ, ∃ y,
        a • localizationMap A (InducedModule ρ) x = localizationMap A (InducedModule ρ) y :=
  sorry

end FurtherTheorems.BerestSamuelson
