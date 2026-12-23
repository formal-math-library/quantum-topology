/-
Further asymptotics of the coloured Jones polynomials of a knot: statements.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.ColoredJones.OfLink
import Canon.Knot.Complement
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Further asymptotics of the coloured Jones polynomials of a knot

For a knot `K` of the 3-sphere and `n ≥ 1`, the coloured Jones polynomial `J_{K,n}(q)` of the
`n`-dimensional representation, with zero framing and value `1` on the unknot, is
`LaurentPolynomial.invert (ColoredJones.ofLink K n)`, written in `T = q^{1/4}`.  Both statements
include that only powers `T^{4k}`, the integral powers of `q`, occur in it, so that its value at
`q = e^z` is its value at `T = e^{z/4}`.

* `FurtherTheorems.ColouredJonesAsymptotics.exists_tendstoUniformlyOn_expansion`: the values
  `J_{K,n}(e^{z/n})` have an expansion in powers of `z/n`, uniform for `z` near `0`, with
  Rozansky's rational functions of `e^z` as coefficients.
* `FurtherTheorems.ColouredJonesAsymptotics.exists_forall_sum_abs_coeff_le_pow`: the `ℓ¹`-norm of
  `J_{K,n}` grows at most exponentially in `n`.
-/

open scoped Manifold Topology

open Filter LaurentPolynomial ColoredJones

namespace FurtherTheorems.ColouredJonesAsymptotics

/-- **Strong expansion of the coloured Jones polynomials with Rozansky's rational coefficients**
(Rozansky; Garoufalidis and Lê).  Let `K` be a knot in the 3-sphere, `f n z = J_{K,n}(e^{z/n})`,
and `Δ` the Alexander polynomial of `K` with `Δ(t⁻¹) = Δ(t)` and `Δ(1) = 1`; there is exactly one.
There are Laurent polynomials `P 0 = 1, P 1, P 2, …` with rational coefficients and an open set
`U` of complex numbers with `0 ∈ U`, on which `Δ(e^z)` has no zero, such that the functions
`R k z = P_k(e^z) / Δ(e^z)^{2k+1}` are the coefficients of an expansion of `f n` in powers of
`z/n`.  That is, for every `N ≥ 0` there are holomorphic functions `g n` on `U`, with
`g n z = (n/z)^N (f n z - ∑_{k < N} R k z (z/n)^k)` for `z ≠ 0`, that converge to `R N` as
`n → ∞`, uniformly on every compact subset of `U` (the strong expansion).  In particular each
Taylor coefficient of `g n` at `0` converges to that of `R N` (Rozansky's weak expansion).

Catalogue: qt-thm-w-part-garoufalidis-le-coloured-jones-asymptotics-1
Convention: `J_{K,n}` is `invert (ColoredJones.ofLink K n)`, written in `T = q^{1/4}` and containing only powers `T^{4k}`, so `q = e^{z/n}` is `T = e^{z/(4n)}`; at `z = 0`, where `(n/z)^N` has no value, the functions are extended holomorphically; `K` is a smooth knot in the unit sphere of `ℝ⁴`. -/
theorem exists_tendstoUniformlyOn_expansion
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 → 4 ∣ j) ∧
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      let e : ℂ → ℂˣ := fun z => Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)
      let f : ℕ → ℂ → ℂ := fun n z =>
        eval₂ (Int.castRingHom ℂ) (e (z / (4 * n))) (invert (ofLink K n))
      ∃ (P : ℕ → ℚ[T;T⁻¹]) (U : Set ℂ), P 0 = 1 ∧ IsOpen U ∧ 0 ∈ U ∧
        (∀ z ∈ U, eval₂ (Int.castRingHom ℂ) (e z) Δ ≠ 0) ∧
        let R : ℕ → ℂ → ℂ := fun k z =>
          eval₂ (Rat.castHom ℂ) (e z) (P k) / eval₂ (Int.castRingHom ℂ) (e z) Δ ^ (2 * k + 1)
        ∀ N : ℕ, ∃ g : ℕ → ℂ → ℂ,
          (∀ n : ℕ, 1 ≤ n → DifferentiableOn ℂ (g n) U ∧ ∀ z ∈ U, z ≠ 0 →
            g n z = (n / z) ^ N * (f n z - ∑ k ∈ Finset.range N, R k z * (z / n) ^ k)) ∧
          (∀ S ⊆ U, IsCompact S → TendstoUniformlyOn g (R N) atTop S) ∧
          ∀ j : ℕ, Tendsto (fun n => iteratedDeriv j (g n) 0) atTop (𝓝 (iteratedDeriv j (R N) 0)) :=
  sorry

/-- **Exponential bound on the `ℓ¹`-norm of the coloured Jones polynomials** (Garoufalidis and
Lê).  For every knot `K` in the 3-sphere there is a constant `A` such that for every `n ≥ 1` the
sum of the absolute values of all coefficients of `J_{K,n}(q)`, a Laurent polynomial in `q`, is at
most `A^n`.

Catalogue: qt-thm-w-part-garoufalidis-le-coloured-jones-asymptotics-2
Convention: `J_{K,n}` is `invert (ColoredJones.ofLink K n)`, written in `T = q^{1/4}` and containing only powers `T^{4k}`; `K` is a smooth knot in the unit sphere of `ℝ⁴`. -/
theorem exists_forall_sum_abs_coeff_le_pow
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n →
      (∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 → 4 ∣ j) ∧
      ∑ j ∈ (invert (ofLink K n)).coeff.support, |((invert (ofLink K n)).coeff j : ℝ)| ≤ A ^ n :=
  sorry

end FurtherTheorems.ColouredJonesAsymptotics
