/-
The torsion half-density with a formal Planck constant, by its order and its coefficient.
-/
import Canon.Lemmas.FieldTheory.BVBFV.RelativeTorsion
import Canon.FieldTheoryResults.BVBFV.TorsionFactor
import Canon.FieldTheoryResults.BVBFV.TorsionMonomial

/-!
# The torsion monomial by its order and its coefficient

The monomial with the values of the torsion half-density has the order of the phase.  Its powers are
the torsion factors of theories with several components.

## Main results

* `FieldTheoryResults.BVBFV.isTorsionMonomial_iff`: the order and the coefficient.
* `FieldTheoryResults.BVBFV.isTorsionFactor_iff`: torsion factors are powers of the monomial.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-- Two monomials with the same values at all `ħ > 0` are equal, unless they vanish. -/
theorem single_eq_of_values {m m' : ℤ} {z z' : ℂ} (hz : z ≠ 0)
    (h : ∀ ħ : ℝ, 0 < ħ → z * (ħ : ℂ) ^ m = z' * (ħ : ℂ) ^ m') :
    HahnSeries.single m z = HahnSeries.single m' z' := by
  obtain rfl : z = z' := by simpa using h 1 one_pos
  have h2 := mul_left_cancel₀ hz (h 2 two_pos)
  obtain rfl : m = m' := zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num)
    (by exact_mod_cast h2)
  rfl

variable {n : ℕ} {P : PolarisedManifold n} {r : Fin (n + 2) → ℕ}
  {b : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p)}

/-- **The monomial by its order and its coefficient.** -/
theorem isTorsionMonomial_iff {T : LaurentSeries ℂ} : IsTorsionMonomial b T ↔
    ∃ (β : ℕ → ℕ) (h : ∀ p, Basis (Fin (β p)) ℝ (P.cohomologyA p)) (t : ℝ),
      (∀ p : Fin (n + 2), ∃ e : β p = r p, ∀ j, h p j = b p (Fin.cast e j)) ∧
      IsRelativeTorsion P h t ∧
      T = HahnSeries.single (∑ j ∈ Finset.range (n + 1 + 1), (j : ℤ) * (-1) ^ (j + 1) * (β j : ℤ))
        (phase (n + 1) 1 β * (t : ℂ)) := by
  constructor
  · rintro ⟨β, h, t, m, z, hb, ht, rfl, hv⟩
    refine ⟨β, h, t, hb, ht, (single_eq_of_values ?_ fun ħ hħ => ?_).symm⟩
    · exact mul_ne_zero (phase_ne_zero _ one_pos _) (Complex.ofReal_ne_zero.2 ht.pos.ne')
    · rw [hv ħ hħ, phase_eq_mul_zpow _ hħ.ne']
      ring
  · rintro ⟨β, h, t, hb, ht, rfl⟩
    refine ⟨β, h, t, _, _, hb, ht, rfl, fun ħ hħ => ?_⟩
    rw [phase_eq_mul_zpow _ hħ.ne']
    ring

variable {gf : GaugeFixing P} {c : ResidualBases gf} {N : ℕ} {κ : LaurentSeries ℂ}

/-- **The powers of the monomial are the torsion factors** of theories with several components. -/
theorem isTorsionFactor_iff :
    IsTorsionFactor c N κ ↔ ∃ T, IsTorsionMonomial c.basisA T ∧ κ = T ^ N := by
  constructor
  · rintro ⟨k, h, t, hk, ht, rfl⟩
    exact ⟨_, isTorsionMonomial_iff.2 ⟨k, h, t, hk, ht, rfl⟩,
      by rw [HahnSeries.single_pow, nsmul_eq_mul, torsionOrder]⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨k, h, t, hk, ht, rfl⟩ := isTorsionMonomial_iff.1 hT
    exact ⟨k, h, t, hk, ht, by rw [HahnSeries.single_pow, nsmul_eq_mul, torsionOrder]⟩

/-- A torsion factor is a monomial and not zero. -/
theorem exists_single_of_isTorsionFactor (h : IsTorsionFactor c N κ) :
    ∃ (e : ℤ) (z : ℂ), z ≠ 0 ∧ κ = HahnSeries.single e z := by
  obtain ⟨k, b, t, -, ht, rfl⟩ := h
  exact ⟨_, _, pow_ne_zero _ (mul_ne_zero (phase_ne_zero _ one_pos _)
    (Complex.ofReal_ne_zero.2 ht.pos.ne')), rfl⟩

end FieldTheoryResults.BVBFV
