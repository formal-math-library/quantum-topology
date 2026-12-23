import Canon.Aarhus.Proofs.Assembly.KirbyInvariance
import Canon.Aarhus.Proofs.ReducedClosure
import Canon.Aarhus.Statements

/-!
# The Århus integral: invariance

Kirby invariance of the Århus integral, after Bar-Natan, Garoufalidis, Rozansky and Thurston.

## Main results

* `Aarhus.integral_invariant_proved`
-/

open scoped Manifold
open Metric

namespace Aarhus

open Jacobi

/-- Kirby invariance of the Århus integral.

Route: the source proves Kirby invariance by integration by parts (part II) and shows in part III
that the integral equals the LMO invariant. Departure: invariance is deduced from part III and
from the invariance of the LMO invariant (`LMO.omega_eq_of_homeomorphPreserves_proved`), the proof
of which uses the hard half of Kirby's theorem
(`Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`);
the easy half gives the invariance under the moves
(`Aarhus.exists_homeomorphPreserves_of_equivalent`). The inputs are the main proposition of part III
(p. 43; `Jacobi.sum_closedValue_eq_integral`: `j_n ∘ χ` of a Gaussian is `det(-Λ)^n` times its
integral), the Gaussianity of `σ Ž(T)` (`Aarhus.isGaussian_of_isReducedClosure`, by removal of
chords in place of group-likeness) and the closing theorem (`Aarhus.isReducedClosure_of_closesTo`),
proved for the analytic integral by moving the returning strands far away. Every link is a closure
by `TangleB.exists_isMorse_closesTo`, rationality is that of the LMO series. The cited formula of
Le, Murakami, Murakami and Ohtsuki for the value of a slid link enters on closed braids, as
`Canon.FiniteType.LMO.iotaSeries_glue_slide_word`, in the invariance of the LMO invariant under
slides (`Canon.FiniteType.LMO.IsIotaValue.of_isBandSlide`). The source's cyclic invariance lemma,
iterated integration, change of variables and divergence formula for the formal integral are not
used. -/
theorem integral_invariant_proved :
    ((∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        ∃ T : TangleB m 0, T.IsMorse ∧ T.ClosesTo L.toLink) ∧
      ∀ (M : BordismB.ClosedOrientedManifold 3),
        Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
        ∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
          Kirby.IsSurgery L.toSphere M.carrier M.orientation →
            (L.toSphere.toLink.linkingMatrix L.framing).det.natAbs =
                Manifold3.firstHomologyOrder M.carrier ∧
              (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0) ∧
    (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T : TangleB m 0),
      T.IsMorse → T.ClosesTo L.toLink →
        (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 →
          IsGaussian ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℂ))
              (symmetrizedIntegral T L.framing) ∧
          GaussianIntegralConverges ((L.toSphere.toLink.linkingMatrix L.framing).map
              (Int.cast : ℤ → ℂ)) (symmetrizedIntegral T L.framing) ∧
          GradedCompletion.component _ 0 (preIntegral T L) = 1) ∧
    (∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      IsGaussian (Matrix.of fun _ _ => (ε : ℂ) : Matrix (Fin 1) (Fin 1) ℂ)
          (symmetrizedIntegral straightStrand fun _ => ε) ∧
        GaussianIntegralConverges (Matrix.of fun _ _ => (ε : ℂ) : Matrix (Fin 1) (Fin 1) ℂ)
          (symmetrizedIntegral straightStrand fun _ => ε) ∧
        GradedCompletion.component _ 0 (unknotIntegral ε) = 1) ∧
    (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
        (T T' : TangleB m 0),
      (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 →
        T.IsMorse → T.ClosesTo L.toLink → T'.IsMorse → T'.ClosesTo L.toLink →
          integral T L = integral T' L) ∧
    (∀ (m m' : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
        (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m')
        (T : TangleB m 0) (T' : TangleB m' 0),
      (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 →
        (L'.toSphere.toLink.linkingMatrix L'.framing).det ≠ 0 →
          T.IsMorse → T.ClosesTo L.toLink → T'.IsMorse → T'.ClosesTo L'.toLink →
            Kirby.Equivalent L.toSphere L'.toSphere → integral T L = integral T' L') ∧
    (∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      ∃ z, IsValue M z ∧
        ∃ x : Space.Completed ℚ, Space.Completed.baseChange (algebraMap ℚ ℂ) x = z) ∧
    ∀ (M M' : BordismB.ClosedOrientedManifold 3) (z z' : Space.Completed ℂ),
      (∃ h : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation h) →
        IsValue M z → IsValue M' z' → z = z' :=
  integral_invariant_of isReducedClosure_of_closesTo

end Aarhus
