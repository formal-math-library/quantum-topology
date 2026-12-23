/-
Lemmas only: the signed count of broken pairs of a pointed diagram, with the sign of each end.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.GluedSigns
import Canon.Lemmas.FloerApplications.Signs.OrbitEndSign
import Canon.Lemmas.FloerApplications.Signs.Proofs.OrbitEvalPair
import Canon.Lemmas.FloerApplications.Signs.Proofs.OrbitSquare
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerApplications.Signs.Proofs.OrbitSquare.IsWFreeAnd
import Canon.Lemmas.FloerApplications.Signs.Proofs.OrbitEndDiagram.Basic

/-!
# The ends of the orbit space of a pointed diagram

Let every disc of index one and of index two of a path of the data be regular.  In the orbit space
of a class of index two a half line that breaks into two rigid orbits runs, far out, in the
direction of minus the product of their signs, so the products over the broken pairs add up to
zero (Ozsváth and Szabó, proof of Theorem 4.1).

## Main results

* `FarFloer.Signs.finsum_diskSign_mul_eq_zero_of_isWFree`,
  `FarFloer.Signs.finsum_diskSign_mul_eq_zero_of_ne`: away from the basepoints, off the diagonal.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.TR
open FloerAnalysis.MinusDifferential (BrokenPair)

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x z : D.Generator} {χ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 z.1}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}

/-- **The signed square away from the basepoints.**  At a path with regular discs the products of
the signs of the broken pairs over a class of index two that avoids the basepoints add up to
zero. -/
theorem finsum_diskSign_mul_eq_zero_of_isWFree (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J)
    (hreg : ∀ (a b : D.Generator) (u : C(closedBall (0 : ℂ) 1,
        SymmetricProductSpace D.Surface D.d)), IsDisc A ⟨J, hJ⟩ a b u → (∃ q q', u q ≠ u q') →
      IsRegularDisc p J (lowerTorus D) (upperTorus D) a.1 b.1 u)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ) :
    ∑ᶠ b : BrokenPair D J χ, o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
      o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1 = 0 := by
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  exact finsum_diskSign_mul_diskSign_eq_zero_of_isWFree A T h𝒥 o hp hp' hJ hreg hμ hfree
    (eventually_isDirectedAt_of_isRegularDisc A T.isClosedEmbedding.isEmbedding h𝒥 o hp hp' hJ
      hreg hμ)

/-- **The signed square off the diagonal.**  On an admissible diagram with a grading the products
of the signs of the broken pairs over a class of index two between different generators add up to
zero at a path with regular discs. -/
theorem finsum_diskSign_mul_eq_zero_of_ne (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J) (hreg : D.IsMinusRegular p J) (hadm : D.IsAdmissible)
    {M : D.Generator → ℤ}
    (hM : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
      (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) →
          M x - M y = maslovDifference μ nw)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2) (hxz : x ≠ z) :
    ∑ᶠ b : BrokenPair D J χ, o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
      o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1 = 0 := by
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  exact finsum_diskSign_mul_diskSign_eq_zero_of_ne A T h𝒥 o hp hp' hJ hreg hadm hM hμ hxz
    (eventually_isDirectedAt_of_isRegularDisc A T.isClosedEmbedding.isEmbedding h𝒥 o hp hp' hJ
      (fun _ _ _ hu hne => A.isRegularDisc_of_isMinusRegular hJ hreg hu hne) hμ)

end FarFloer.Signs

end
