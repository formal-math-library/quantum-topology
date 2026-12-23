/-
The prenormalised Århus integral reads its matrix off the series that it integrates.
-/
import Canon.Aarhus.Proofs.Assembly.Closings
import Canon.Aarhus.Proofs.IntegralTruncated
import Canon.Aarhus.Proofs.ReducedClosure
import Canon.Lemmas.Aarhus.GaussianCovariance

/-!
# The covariance matrix of the integrand of the Århus integral

The series `σ Ž(T)` of a Morse string link is Gaussian for exactly one matrix, the linking matrix of
the link to which `T` closes. So the prenormalised Århus integral is the formal Gaussian integral of
this series alone: the matrix need not be given beside it.

## Main results

* `Aarhus.isGaussian_symmetrizedIntegral_iff`: the covariance matrix is the linking matrix.
* `Aarhus.preIntegral_eq_iff`: the prenormalised integral is the integral of `σ Ž(T)`.
-/

open scoped Manifold

namespace Aarhus

open Jacobi

variable {m : ℕ} {T : TangleB m 0} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- The series `σ Ž(T)` is not zero. -/
theorem symmetrizedIntegral_ne_zero (T : TangleB m 0) (w : Fin m → ℤ) :
    symmetrizedIntegral T w ≠ 0 := fun h => by
  have h1 := congrArg (TangleSpace.legCount ℂ (colourKinds m) fun _ => 1)
    (component_zero_symmetrizedIntegral T w)
  rw [h, map_zero, map_zero] at h1
  exact zero_ne_one (h1.trans ((TangleSpace.legCount_of ..).trans (if_pos Fintype.card_empty)))

/-- **The covariance matrix of `σ Ž(T)` is the linking matrix** of the closure. -/
theorem isGaussian_symmetrizedIntegral_iff (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink)
    {Λ : Matrix (Colour m) (Colour m) ℂ} :
    IsGaussian Λ (symmetrizedIntegral T L.framing) ↔ Λ = matrixOf L := by
  have h := isGaussian_of_closesTo isReducedClosure_of_closesTo hT hTL
  exact ⟨h.unique (symmetrizedIntegral_ne_zero T _), fun h' => h' ▸ h⟩

/-- **The prenormalised integral is the formal Gaussian integral of `σ Ž(T)`**, for whichever matrix
makes the series a non-degenerate Gaussian. -/
theorem preIntegral_eq_iff (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0)
    (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink) {z : Space.Completed ℂ} :
    preIntegral T L = z ↔ ∃ Λ, GaussianIntegralConverges Λ (symmetrizedIntegral T L.framing) ∧
      gaussianIntegral Λ (symmetrizedIntegral T L.framing) = z := by
  have h {Λ} := isGaussian_symmetrizedIntegral_iff hT hTL (Λ := Λ)
  refine ⟨fun hz => ⟨matrixOf L, gaussianIntegralConverges_of_isGaussian (h.2 rfl) ?_, hz⟩, ?_⟩
  · have h1 := RingHom.map_det (Int.castRingHom ℂ) (L.toSphere.toLink.linkingMatrix L.framing)
    exact isUnit_iff_ne_zero.2 fun h0 => hdet (Int.cast_eq_zero.1 (h1.trans h0))
  · rintro ⟨Λ, hΛ, rfl⟩
    rw [h.1 hΛ.1, preIntegral]

end Aarhus
