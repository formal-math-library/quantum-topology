/-
The rational surgery formula with the pairing as the source prints it.
-/
import Canon.Aarhus.Proofs.RationalSurgery.Final
import Canon.Lemmas.Aarhus.SurgeryKernel

/-!
# The rational surgery formula with the printed pairing

The statement of the surgery formula is written with the formal Gaussian integral
`Aarhus.surgeryPairing`. This integral differs from the pairing of `σ Z(K⁰)` with
`Ω_x⁻¹ Ω_{x/p} exp (-q x² / 2p)` by a factor that does not see the knot, so the formula holds in
the same words for that pairing.

## Main results

* `Aarhus.surgeryPairing_knotOpenIntegral`: the integral of a knot is `exp (-θ / 48pq)` times the
  printed pairing.
* `Aarhus.surgeryPairing_mul_seriesPairing_eq`: the two forms have the same ratios.
* `Aarhus.mul_seriesPairing_kernel_eq`: the surgery formula with the printed pairing.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi GradedCompletion

/-- `σ Z(K⁰)` has no strut. -/
theorem knotOpenIntegral_mem_strutlessSeries
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    knotOpenIntegral K ∈ FullOpenSpace.strutlessSeries ℂ :=
  component_fullSeries_mem_strutlessSpan (atColour_symmetricKnotSeries_mem_strutFreePart K)

/-- **The surgery pairing of a knot** is `exp (-θ / 48pq)` times the pairing of `σ Z(K⁰)` with
`Ω_x⁻¹ Ω_{x/p} exp (-q x² / 2p)`. -/
theorem surgeryPairing_knotOpenIntegral (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (p : ℕ) {q : ℤ} (hq : q ≠ 0) :
    surgeryPairing (knotOpenIntegral K) p q = thetaExp (-1 / (48 * p * q)) *
      seriesPairing (knotOpenIntegral K) (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) *
        scaledWheels p * strutExponential (-(q : ℂ) / (2 * p))) :=
  surgeryPairing_eq_thetaExp_mul_seriesPairing (knotOpenIntegral_mem_strutlessSeries K) p hq

/-- **The two forms of the pairing have the same ratios**: what the integral gives for two knots
is in the ratio of what the printed pairing gives for them. -/
theorem surgeryPairing_mul_seriesPairing_eq (K U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (p : ℕ) {q : ℤ} (hq : q ≠ 0) :
    surgeryPairing (knotOpenIntegral K) p q *
        seriesPairing (knotOpenIntegral U) (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) *
          scaledWheels p * strutExponential (-(q : ℂ) / (2 * p))) =
      surgeryPairing (knotOpenIntegral U) p q *
        seriesPairing (knotOpenIntegral K) (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) *
          scaledWheels p * strutExponential (-(q : ℂ) / (2 * p))) := by
  rw [surgeryPairing_knotOpenIntegral K p hq, surgeryPairing_knotOpenIntegral U p hq]
  ring

/-- **The rational surgery formula with the printed pairing.** For surgery on a knot `K` with
coefficient `p / q`, the value of the Århus integral is the pairing of `σ Z(K⁰)` with
`Ω_x⁻¹ Ω_{x/p} exp (-q x² / 2p)`, divided by that of the unknot and multiplied by the value of the
lens space. -/
theorem mul_seriesPairing_kernel_eq (K U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (T : Knot.Tube K.toSphere) (M : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ)
    (z : Space.Completed ℂ) (hU : U.IsUnknot) (hp : 1 ≤ p) (hq : q ≠ 0)
    (hpq : IsCoprime (p : ℤ) q) (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
      (fun _ => q) M.orientation)
    (hz : IsValue M z) :
    IsUnit (seriesPairing (knotOpenIntegral U)
        (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
          strutExponential (-(q : ℂ) / (2 * p)))) ∧
      z * seriesPairing (knotOpenIntegral U)
          (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
            strutExponential (-(q : ℂ) / (2 * p))) =
        seriesPairing (knotOpenIntegral K)
            (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
              strutExponential (-(q : ℂ) / (2 * p))) *
          (lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4)) := by
  obtain ⟨-, -, -, h, -⟩ := integral_rationalSurgery_proved
  obtain ⟨hu, h⟩ := h K U T M p q z hU hp hq hpq hT hM hz
  rw [surgeryPairing_knotOpenIntegral U p hq] at hu h
  rw [surgeryPairing_knotOpenIntegral K p hq] at h
  exact ⟨isUnit_of_mul_isUnit_right hu, (isUnit_of_mul_isUnit_left hu).mul_left_cancel
    ((mul_left_comm _ _ _).trans (h.trans (mul_assoc _ _ _)))⟩

end Aarhus

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
