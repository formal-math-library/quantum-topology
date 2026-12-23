import Canon.Aarhus.LensPairing
import Canon.Aarhus.Proofs.Assembly.Invariance
import Canon.Aarhus.Proofs.ValueExistence.Surgery
import Canon.LMO.ZInvariant
import Canon.Lemmas.Tangle.Closure.Existence
import Canon.Jacobi.BaseChange
import Canon.Kontsevich.FramedLink
import Canon.Knot.Standard
import Canon.Manifold3.FiniteType
import Canon.Manifold3.OrientedSurgery
import Canon.NumberTheory.ArithmeticFunction.DedekindSum

/-!
# The LMO invariant, given the closing theorem

The closing theorem says that the closure of `Δν · Z(T)`, for a Morse string link `T` that closes
to a link, is the final integral of this link among unframed chord diagrams. From it follows the
agreement of the Århus integral with the LMO invariant.

## Main results

* `Aarhus.integral_eq_lmo_of`: agreement with the LMO invariant.
-/

open scoped Manifold
open Metric

namespace Aarhus

open Jacobi

/-- The Århus integral and the LMO invariant, given the closing theorem. -/
theorem integral_eq_lmo_of
    (hC : ∀ {k : ℕ} {S : TangleB k 0} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k},
    S.IsMorse → S.ClosesTo K → IsReducedClosure S K)
    (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∃ z, IsValue M z) ∧ (∃ w, LMO.IsValue M w) ∧
      ∀ z w : Space.Completed ℂ, IsValue M z → LMO.IsValue M w → ∀ n : ℕ,
        GradedCompletion.component _ n z =
          (Manifold3.firstHomologyOrder M.carrier : ℂ)⁻¹ ^ n • GradedCompletion.component _ n w := by
  obtain ⟨z₀, hz₀⟩ := exists_isValue M hM
  refine ⟨⟨z₀, hz₀⟩, ?_, fun z w hz hw n => ?_⟩
  · obtain ⟨m, L, T, hdet, hL, hT, hTL, -⟩ := hz₀
    obtain ⟨D, hD, hS, -⟩ := exists_omegaSeries_component_eq hC hdet hL hT hTL
    exact ⟨LMO.omegaSeries M D hD hS, m, D, hD, hS, rfl⟩
  · obtain ⟨m, L, T, hdet, hL, hT, hTL, rfl⟩ := hz
    obtain ⟨k, E, hE, hES, rfl⟩ := hw
    obtain ⟨D, hD, hS, h⟩ := exists_omegaSeries_component_eq hC hdet hL hT hTL
    rw [h, LMO.component_omegaSeries, LMO.component_omegaSeries]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hn, if_neg hn, (LMO.omega_eq_of_homeomorphPreserves_proved n
        (Nat.pos_of_ne_zero hn)).2 _ _ D.toSphere E.toSphere D E hD hE
          (isotopicB_refl _) (isotopicB_refl _) M.carrier M.orientation M.carrier M.orientation
          hS hES ⟨Homeomorph.refl _, Manifold.Orientation.homeomorphPreserves_id M.orientation⟩]

end Aarhus
