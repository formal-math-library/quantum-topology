/-
For an admissible diagram the differential on the torsion generators squares to zero.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DifferentialSquare
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.RegularLevel
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.ReducedMap

/-!
# The square of the differential for an admissible diagram

The homology in which `FarFloer.ContactIndependence.IsIntegralTopGenerator` picks a generator is
defined for every admissible diagram with one basepoint.

## Main results

* `FarFloer.ContactIndependence.signedNonPositiveDifferential_sq_eq_zero`: the differential squares
  to zero on the torsion generators, at every path for which there is a top generator.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.ContactIndependence

/-- For an admissible diagram with one basepoint the square of the differential is zero on the
torsion generators, at every path for which there is a top generator. -/
theorem signedNonPositiveDifferential_sq_eq_zero {P : PointedDiagram} {A : AnalyticData P}
    (hk : P.k = 1) (hadm : P.IsAdmissible) (m : Fin P.k)
    {o : CoherentOrientation (nearlySymmetricFor A.nearDiagonal A.metric)
      (torus (range ∘ P.lower)) (torus (range ∘ P.upper))}
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    {θ v : ↥(torus (range ∘ P.lower) ∩ torus (range ∘ P.upper)) × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (h : IsIntegralTopGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) A.marked o J θ)
    (hv : ∀ p ∈ v.support, IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) p.1) :
    signedNonPositiveDifferential (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J
      (signedNonPositiveDifferential (range ∘ P.lower) (range ∘ P.upper) (P.w m) o J v) = 0 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact signedNonPositiveDifferential_sq_eq_zero_of_convolve m
    (FurtherProofs.OpenBook.convolve_discCount_self hk
      (Published2.Links.FloerAnalysis.isRegularPath_iff.1 h.1) m
      (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ) o) h hv

end FarFloer.ContactIndependence
