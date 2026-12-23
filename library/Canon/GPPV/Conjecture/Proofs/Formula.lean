/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.Opposite
import Canon.GPPV.Conjecture.Proofs.OrbitSum

/-!
# The GPPV formula at one level

The formula of Gukov, Pei, Putrov and Vafa relates the `SU(2)` invariant of level `k` of a rational
homology sphere to the radial limits at `1/k` of its series.  It is a sum over orbits of signs.

## Main definitions

* `Supplements.GPPV.Formula lk ι k τ R`: the limits `R` give the invariant `τ` of level `k`.

## Main results

* `Supplements.GPPV.formula_of_sum_eq`: the formula in terms of a sum over all elements.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GPPV

open ConjectureProofs.GPPV Manifold3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace.MetrizableSpace M]

open Classical in
/-- The formula for the value `τ` of the invariant of level `k` and the radial limits `R σ` of the
series: the summands `w x σ`, which come from the linking form `lk` and the classes `ι σ` of the
spinᶜ structures, are the same for all elements of an orbit of the signs, these orbits have
representatives, and the sum over any representatives is a multiple of `τ`. -/
def Formula (lk : H1 M → H1 M → ℚ) (ι : Euler M ≃ H1 M) (k : ℕ) (τ : ℂ) (R : Euler M → ℂ) : Prop :=
  ∀ w : H1 M → Euler M → ℂ,
    (∀ x σ, w x σ = Complex.exp (2 * Real.pi * Complex.I * k * (lk x x : ℂ)) *
      ((∑ y ∈ {x, -x}, Complex.exp (2 * Real.pi * Complex.I * (lk y (ι σ) : ℂ))) /
        (√(firstHomologyOrder M : ℝ) : ℝ)) /
      (if σ = σ.conj then 2 else 1) * R σ) →
    (∀ x σ, w (-x) σ = w x σ ∧ w x σ.conj = w x σ) ∧
    (∃ (A : Finset (H1 M)) (B : Finset (Euler M)),
      (∀ x, ∃! y, y ∈ A ∧ (x = y ∨ x = -y)) ∧ ∀ σ : Euler M, ∃! b, b ∈ B ∧ (σ = b ∨ σ = b.conj)) ∧
    ∀ (A : Finset (H1 M)) (B : Finset (Euler M)),
      (∀ x, ∃! y, y ∈ A ∧ (x = y ∨ x = -y)) →
      (∀ σ, ∃! b, b ∈ B ∧ (σ = b ∨ σ = b.conj)) →
      ((√(2 / k) * Real.sin (Real.pi / k) : ℝ) : ℂ) * τ =
        (Complex.I * (√(2 * k) : ℝ))⁻¹ * ∑ x ∈ A, ∑ σ ∈ B, w x σ

/-- **The formula as a sum over all elements.**  For limits that are the same at conjugate
structures the sum over the orbits is half the sum over the group and over all structures. -/
theorem formula_of_sum_eq [Fintype (H1 M)] [Fintype (Euler M)] {lk : H1 M → H1 M → ℚ}
    (hadd : ∀ x y z, (lk (x + y) z : AddCircle (1 : ℚ)) = lk x z + lk y z)
    (hsymm : ∀ x y, (lk x y : AddCircle (1 : ℚ)) = lk y x) {ι : Euler M ≃ H1 M}
    (hι : ∀ σ, ι σ.conj = -ι σ) {k : ℕ} {τ : ℂ} {R : Euler M → ℂ} (hR : ∀ σ, R σ.conj = R σ)
    (h : ((√(2 / k) * Real.sin (Real.pi / k) : ℝ) : ℂ) * τ =
      (Complex.I * (√(2 * k) : ℝ))⁻¹ * ((∑ σ, (∑ x, Complex.exp (2 * Real.pi * Complex.I *
        ((k * lk x x + lk x (ι σ) : ℚ) : ℂ))) * R σ) / (2 * (√(firstHomologyOrder M : ℝ) : ℝ)))) :
    Formula lk ι k τ R := fun _ hw => by
  obtain ⟨h1, h2, h3⟩ := exists_orbits_sum_eq hadd
    (fun x y z => by rw [hsymm, hadd, hsymm x y, hsymm x z]) conj_conj hι hR k _ hw
  exact ⟨h1, h2, fun A B hA hB => h.trans (congrArg _ (h3 A B hA hB).symm)⟩

end Supplements.GPPV

end
