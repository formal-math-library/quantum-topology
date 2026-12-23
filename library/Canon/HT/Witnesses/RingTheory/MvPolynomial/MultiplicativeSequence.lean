import Canon.RingTheory.MvPolynomial.MultiplicativeSequence

open MvPolynomial

namespace HT.Witnesses.RingTheory.MvPolynomial.MultiplicativeSequence

universe u

variable {Λ : Type u} [CommRing Λ]

/-- The polynomials `K₀ = 1`, `K_n = λⁿ x_n` (`x_n` is `X (Fin.last (n - 1))`). -/
noncomputable def scaledPoly (c : Λ) : (n : ℕ) → MvPolynomial (Fin n) Λ
  | 0 => 1
  | n + 1 => monomial (Finsupp.single (Fin.last n) 1) (c ^ (n + 1))

/-- On an element with leading term `1`, the sequence `K_n = λⁿ x_n` is the rescaling
`a(t) ↦ a(λ t)`. -/
theorem evalPolySeq_scaledPoly (c : Λ) {A : Type*} [CommRing A] [Algebra Λ A]
    (a : PowerSeries A) (ha : PowerSeries.constantCoeff a = 1) :
    PowerSeries.evalPolySeq (scaledPoly c) a = PowerSeries.rescale (algebraMap Λ A c) a := by
  ext n
  rw [PowerSeries.evalPolySeq, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ha, pow_zero, mul_one]
    exact map_one _
  · simp [scaledPoly, aeval_monomial, map_pow]

/-- Milnor–Stasheff §19, Example 1: the multiplicative sequence `K_n = λⁿ x_n` belonging to
`f(t) = 1 + λ t`, with `K(a) = a(λ t)`. -/
noncomputable def scaledSeq (c : Λ) : MultiplicativeSequence Λ where
  poly := scaledPoly c
  poly_zero := rfl
  isWeightedHomogeneous n := by
    rcases n with _ | n
    · exact isWeightedHomogeneous_of_isEmpty Λ (fun i : Fin 0 => (i : ℕ) + 1) (scaledPoly c 0)
    · refine isWeightedHomogeneous_monomial _ _ _ ?_
      simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  evalPolySeq_mul A _ _ a b ha hb := by
    rw [evalPolySeq_scaledPoly c _ (by rw [map_mul, ha, hb, one_mul]),
      evalPolySeq_scaledPoly c _ ha, evalPolySeq_scaledPoly c _ hb, map_mul]

/-- The concrete instance over `ℚ` with `λ = 2`: `K_n = 2ⁿ x_n`, the multiplicative sequence
belonging to `f(t) = 1 + 2t` (Milnor–Stasheff §19, Example 1, p. 221), `K(a) = a(2t)`. -/
noncomputable def scaledSeqTwo : MultiplicativeSequence ℚ :=
  scaledSeq 2

end HT.Witnesses.RingTheory.MvPolynomial.MultiplicativeSequence
