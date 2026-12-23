import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum.Widening.Agreement

noncomputable section

namespace HoneycombSpectrumFurtherChecks3

open Complex Matrix

/-- The source's basis (Eq. (32), p. 17) `n₁ = (1/2, √3/2)`, `n₂ = (-1/2, √3/2)` of the honeycomb
is positive:
`det(n₁, n₂) = (1/2)(√3/2) - (-1/2)(√3/2) = √3/2 > 0`, so that the map `q ↦ θ = ((q, n₁), (q, n₂))`
to the angle coordinates of `spectralChernNumber` in the module
`Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum` has positive determinant.
Catalogue: qt-def-first-chern-number-of-the-occupied-band. -/
theorem honeycomb_basis_det_pos : (0 : ℝ) < (1 / 2) * (√3 / 2) - (-1 / 2) * (√3 / 2) := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  linarith

/-- The honeycomb dictionary of the module
`Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum`, stated whole. For the
source's basis (Eq. (32), p. 17) `n₁ = (1/2, √3/2)`, `n₂ = (-1/2, √3/2)`: `det(n₁, n₂) > 0`,
and for every family `P` with continuously differentiable entries, given in the angle coordinates
`θ(q) = ((q, n₁), (q, n₂)) = (q_x/2 + (√3/2) q_y, -q_x/2 + (√3/2) q_y)`, oriented as
`(q_x, q_y)`, `spectralChernNumber P` equals the printed
`(2πi)⁻¹ ∫ Tr(P̂ (∂ₓP̂ ∂ᵧP̂ - ∂ᵧP̂ ∂ₓP̂)) dq_x dq_y` of `P̂(q) = P(θ(q))` over the Brillouin zone
`{q | 0 ≤ (q, n₁) ≤ 2π, 0 ≤ (q, n₂) ≤ 2π}` (prefactor and integrand of Eq. (54), p. 26;
the page prints no domain of integration, and this period cell is the library's choice;
Eq. (55) is not touched here). The same content as
`HoneycombSpectrumAgreement.spectralChernNumber_eq_honeycomb_brillouinZone_integral`, with
`n₁`, `n₂` and `θ` written out.
Catalogue: qt-def-first-chern-number-of-the-occupied-band. -/
theorem spectralChernNumber_eq_honeycomb_brillouinZone_integral_whole {m : Type*} [Fintype m]
    (P : ℝ × ℝ → Matrix m m ℂ) (hP : ∀ i j, ContDiff ℝ 1 fun θ => P θ i j) :
    (0 : ℝ) < (1 / 2) * (√3 / 2) - (-1 / 2) * (√3 / 2) ∧
      spectralChernNumber P = (2 * Real.pi * I)⁻¹ *
        ∫ q in (fun q : ℝ × ℝ =>
              (q.1 * (1 / 2) + q.2 * (√3 / 2), q.1 * (-1 / 2) + q.2 * (√3 / 2))) ⁻¹'
            (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)),
          trace (P (q.1 * (1 / 2) + q.2 * (√3 / 2), q.1 * (-1 / 2) + q.2 * (√3 / 2)) *
            ((of fun i j => deriv (fun x =>
                  P (x * (1 / 2) + q.2 * (√3 / 2), x * (-1 / 2) + q.2 * (√3 / 2)) i j) q.1) *
                (of fun i j => deriv (fun y =>
                  P (q.1 * (1 / 2) + y * (√3 / 2), q.1 * (-1 / 2) + y * (√3 / 2)) i j) q.2) -
              (of fun i j => deriv (fun y =>
                  P (q.1 * (1 / 2) + y * (√3 / 2), q.1 * (-1 / 2) + y * (√3 / 2)) i j) q.2) *
                (of fun i j => deriv (fun x =>
                  P (x * (1 / 2) + q.2 * (√3 / 2), x * (-1 / 2) + q.2 * (√3 / 2)) i j) q.1))) := by
  obtain ⟨-, h⟩ :=
    HoneycombSpectrumAgreement.spectralChernNumber_eq_honeycomb_brillouinZone_integral P hP
  exact ⟨honeycomb_basis_det_pos, h⟩

end HoneycombSpectrumFurtherChecks3

end
