/-
One-dimensional state integrals at rational points, for all exponents.
-/
import Canon.StateIntegral.Basic

/-!
# State integrals at rational points as sums over saddles

The evaluation of the state integral `I_{A,B}(b)` at `b ^ 2 = M / N`, for all `0 < A < B`.
-/

open Complex MeasureTheory StateIntegral

namespace FurtherTheorems.StateIntegralSum

/-- **Garoufalidis and Kashaev.**  At `b = √(M/N)` the state integral `I_{A,B}(b)`, `0 < A < B`,
converges absolutely and is a finite sum over the points `w` with `g (exp (2πsw)) = 1`, `s = √(MN)`,
in the band at any generic height `h` between `-(M + N)/2` and `0`.  The summand is made of the
Rogers dilogarithm at `z = exp (2πsw)` on the sheet of the logarithm `2πsw`, a power of `1 - z`, the
cyclic dilogarithms at the roots `exp (2πbw)` and `exp (2πw/b)` of `z`, and the state sum `G_{M,N}`
at these roots.

Catalogue: qt-thm-w-part-state-integrals-rational-points-1
Convention: the source leaves the branches in the summands open (p.5). Here powers and logarithms are principal, with the values from below at a root `z > 1`, and the factor `exp ((A (2πsw - πi) - B log (1 - z)) (1 + 2 (M + N) - 2isw) / (4MN))`, a power of `g (z) = 1`, carries `B log (1 - z)` to the branch `A (2πsw - πi)` that belongs to the lift `2πsw` of `log z`; without it the sum varies with `h` and the formula is false. Generic `h`: no root has a lift on an edge of a translate of the band. -/
theorem value_eq_finsum_saddles (A B : ℕ) (hA : 0 < A) (hAB : A < B) (M N : ℕ) (hM : 0 < M)
    (hN : 0 < N) (hMN : M.Coprime N) (P Q : ℤ) (hPQ : (M : ℤ) * P + N * Q = 1) :
    let b : ℝ := √((M : ℝ) / N)
    let s : ℝ := √((M : ℝ) * N)
    ∀ h : ℝ, -(((M : ℝ) + N) / 2) < h → h < 0 →
      (∀ w : ℂ, gluingFunction A B (exp (2 * Real.pi * s * w)) = 1 →
        ∀ k : ℤ, s * w.im - h ≠ k) →
      (saddles A B s h).Finite ∧
      (∀ w ∈ saddles A B s h,
        exp (2 * Real.pi * b * w) ^ N = exp (2 * Real.pi * s * w) ∧
          exp (2 * Real.pi * w / b) ^ M = exp (2 * Real.pi * s * w)) ∧
      ∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
        Integrable (integrand A B b ε) ∧
        value A B b ε =
          exp (Real.pi * I * (B + 3 * A * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
            (s : ℂ)⁻¹ *
            ∑ᶠ w ∈ saddles A B s h,
              let z : ℂ := exp (2 * Real.pi * s * w)
              let θp : ℂ := exp (2 * Real.pi * b * w)
              let θm : ℂ := exp (2 * Real.pi * w / b)
              exp (I * B * rogersDilogAt z (2 * Real.pi * s * w) / (2 * Real.pi * M * N)) *
                  (1 - z) ^ ((B : ℂ) * (2 * N + 1) * (2 * M + 1) / (4 * M * N)) *
                  exp ((A * (2 * Real.pi * s * w - Real.pi * I) - B * log (1 - z)) *
                    (1 + 2 * ((M : ℂ) + N) - 2 * I * s * w) / (4 * M * N)) /
                ((A + B * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ B *
                  cyclicDilogFull M θm (rootOfUnity N M) ^ B) *
                stateSum A B M N P Q θp θm :=
  sorry

end FurtherTheorems.StateIntegralSum
