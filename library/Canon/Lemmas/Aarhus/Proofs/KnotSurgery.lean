/-
The Århus integral of a rational surgery on a knot as one formal Gaussian integral.
-/
import Canon.Aarhus.Proofs.RationalSurgery.PrintedPairing
import Canon.Lemmas.Aarhus.UnknotSurgeryPairing
import Canon.Lemmas.NumberTheory.DedekindReciprocity

/-!
# The value of a surgery on a knot

The surgery formula compares the pairing of a knot with that of the unknot. The pairing of the
unknot is that of a lens space times an exponential of the theta graph. So the value of a surgery on
a knot is the formal Gaussian integral of the knot itself, times an exponential of the theta graph.

## Main results

* `Aarhus.surgeryPairing_of_isUnknot`: the integral of the unknot.
* `Aarhus.isValue_iff_eq_thetaExp_mul_surgeryPairing`: the value of a surgery on a knot.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi

/-- **The surgery pairing of the unknot** is the pairing of the lens space times an exponential of
the theta graph. -/
theorem surgeryPairing_of_isUnknot {U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hU : U.IsUnknot) {p : ℕ} (hp : 1 ≤ p) {q : ℤ} (hq : q ≠ 0) :
    surgeryPairing (knotOpenIntegral U) p q =
      thetaExp (-((q : ℂ) ^ 2 + 1) / (48 * p * q)) * lensPairing p := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq' : (q : ℂ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [surgeryPairing_knotOpenIntegral U p hq, knotOpenIntegral_of_isUnknot U hU,
    seriesPairing_wheels_surgeryKernel, ← mul_assoc, ← thetaExp_add]
  congr 2
  field_simp
  ring

/-- **The value of a surgery on a knot.** A closed oriented 3-manifold that is surgery on a knot `K`
with coefficient `p / q` along a zero-framed tube has as its only value the formal Gaussian integral
of `K` times `exp (c θ / 48)`, where `c = 3 sign q + 12 s(sign q · p, |q|) - p / q`. -/
theorem isValue_iff_eq_thetaExp_mul_surgeryPairing
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {T : Knot.Tube K.toSphere}
    {M : BordismB.ClosedOrientedManifold 3} {p : ℕ} {q : ℤ} (hp : 1 ≤ p) (hq : q ≠ 0)
    (hpq : IsCoprime (p : ℤ) q) (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
      (fun _ => q) M.orientation) {z : Space.Completed ℂ} :
    IsValue M z ↔ z = thetaExp ((3 * (Int.sign q : ℂ) +
      12 * (dedekindSum (Int.sign q * p) q.natAbs : ℂ) - p / q) / 48) *
        surgeryPairing (knotOpenIntegral K) p q := by
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (by omega)
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq' : (q : ℂ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hU : Knot.unknot.IsUnknot := Knot.Link.IsotopicB.refl _
  have key : ∀ w, IsValue M w → w = thetaExp ((3 * (Int.sign q : ℂ) +
      12 * (dedekindSum (Int.sign q * p) q.natAbs : ℂ) - p / q) / 48) *
        surgeryPairing (knotOpenIntegral K) p q := fun w hw => by
    obtain ⟨-, -, -, h, -⟩ := integral_rationalSurgery_proved
    obtain ⟨hu, h⟩ := h K Knot.unknot T M p q w hU hp hq hpq hT hM hw
    have hrec := congrArg (fun x : ℚ => (x : ℂ)) (dedekindSum_sign_reciprocity hp0 hq hpq)
    rw [Int.sign_mul, Int.sign_natCast_of_ne_zero (by omega), one_mul, one_mul, Int.natAbs_natCast]
      at hrec
    push_cast at hrec
    have hsum : (3 * (Int.sign q : ℂ) + 12 * (dedekindSum (Int.sign q * p) q.natAbs : ℂ) -
        p / q) / 48 + -((q : ℂ) ^ 2 + 1) / (48 * p * q) = -(dedekindSum q p : ℂ) / 4 := by
      linear_combination (norm := skip) (1 / 48 : ℂ) * hrec
      field_simp
      ring
    refine hu.mul_right_cancel (h.trans ?_)
    rw [surgeryPairing_of_isUnknot hU hp hq, mul_mul_mul_comm, ← thetaExp_add, hsum]
    ring
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  refine ⟨key z, ?_⟩
  rintro rfl
  obtain ⟨w, hw⟩ := exists_isValue M (hM.isRationalHomologySphere hT hp0)
  exact key w hw ▸ hw

end Aarhus

end
