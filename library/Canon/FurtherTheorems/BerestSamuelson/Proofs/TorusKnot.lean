/-
Proof of the deformation theorem for the skein modules of the torus knots T(2, 2p + 1).
-/
import Canon.Lemmas.FurtherTheorems.BerestSamuelson.Proofs.TorusKnotModule
import Canon.Lemmas.FurtherProofs.BerestSamuelson.LocalizationInjective
import Canon.FurtherTheorems.BerestSamuelson.Statements

/-!
# The deformed algebras and the torus knots `T(2, 2p + 1)`

The double affine Hecke algebras with parameters `(t₁, t₂, 1, 1)` and the operator `U₀` preserve the
nonsymmetric skein module of `T(2, 2p + 1)`.

## Main results

* `FurtherTheorems.BerestSamuelson.torusKnot_deformed_action_proved`
-/

open scoped Manifold
open Metric

noncomputable section

namespace FurtherTheorems.BerestSamuelson

open DAHA.RankOne Skein

/-- **The deformed algebras and the torus knots `T(2, 2p + 1)`**: the proof.

Route: departs from the paper, which reads the divisibility by `1 - q² X²` off matrices of `s` and
`Y` that rest on computations of Gelca and Sain. Here the knot is a plat of full twists
(`Knot.exists_diffeomorph_torusKnot_plat_even`), on which the longitude is computed modulo the
meridian (`Skein.exists_longitude_of_plat`), and that gives the divisibility
(`Skein.exists_denominator_of_plat`). The skein module is finite over the meridian, so its
nonsymmetric module embeds in the localisation
(`DAHA.RankOne.injective_localizationMap_of_finite`). As in the paper, `T₀` is a combination of
`s Y` and `U₀` whose coefficients are polynomials in `X` (`forall_mem_deformedAlgebra_iff`). -/
theorem torusKnot_deformed_action_proved (A : ℂˣ) (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1) (p : ℤ) :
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
        ∀ x : N, ∃ y, U₀ • localizationMap A N x = localizationMap A N y := by
  obtain ⟨u, hu, hU⟩ := exists_unit_denominator A
  refine ⟨existsUnique_isKnotPeripheralAction _ ℂ A, u, hu, fun ρ hρ => ?_,
    fun N _ _ _ _ => forall_mem_deformedAlgebra_iff hU⟩
  have h := fun t₁ t₂ a ha => exists_smul_torusKnot hρ hA t₁ t₂ (a := a) ha
  exact ⟨injective_localizationMap_of_finite ρ hA (finite_peripheralAction_torusKnot hρ), h,
    (forall_mem_deformedAlgebra_iff hU).1 h⟩

end FurtherTheorems.BerestSamuelson
