import Canon.Lemmas.ComplementaryLemmas.CompactBoson.Correlator

/-!
# Two-point functions of the free boson on a circle

The product of the two currents keeps its two-point function at every radius, while that of an
electric vertex operator changes.
-/

open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.CompactBoson

variable {z w : ℂ}

/-- **The two-point function of the product of the currents.** -/
theorem correlator_none_none (R : ℝ) (hzw : z ≠ w) :
    correlator R [(none, z), (none, w)] = ((‖z - w‖ ^ 4 : ℝ) : ℂ)⁻¹ := by
  have h1 : ∀ p : Label → ℝ, p none = 0 → currentPart p [(none, z), (none, w)] = propagator z w :=
    fun p hp => by
      have h2 : current p [(none, w)] = 0 := funext fun a => by simp [current, hp]
      have h3 : marginalPoints [(none, w)] = {w} := by
        ext a
        simp [mem_marginalPoints]
      rw [currentPart_cons_none hp (by simpa using hzw), h2, h3]
      simp
  rw [correlator_cons_none R z (by simp [charge]), h1 _ (by simp [momenta, charge]),
    h1 _ (by simp [momenta, charge]), propagator, map_inv₀, ← mul_inv, map_pow, ← mul_pow,
    Complex.mul_conj']
  simp [pairProd, ← pow_mul]

/-- **The two-point function of an electric vertex operator.** -/
theorem correlator_electric (R : ℝ) (n : ℤ) (z w : ℂ) :
    correlator R [(some (n, 0), z), (some (-n, 0), w)] =
      ((‖z - w‖ ^ (-2 * (n / R) ^ 2) : ℝ) : ℂ) := by
  have h : marginalPoints [(some (n, 0), z), (some (-n, 0), w)] = ∅ := by
    ext a
    simp [mem_marginalPoints]
  simp [correlator, currentPart, h, charge, pairProd, pairFactor, momenta,
    FreeBoson.momentumWinding]
  congr 1
  ring

end ComplementaryLemmas.CompactBoson
