/-
The half lines at the broken pairs of a based diagram have their directions.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.OrbitEnd
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.BasedBalance

/-!
# The end directions of based diagrams

Far out on the half line of discs of index two near a broken pair of a based diagram the
orientation runs as the signs of the pair prescribe.

## Main definitions

* `FarFloer.Signs.HasEndDirections`: the direction of the half lines at broken pairs.

## Main results

* `FarFloer.Signs.hasEndDirections`: based diagrams.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis SymmetricProductSpace
open FarFloer.Based

noncomputable section

namespace FarFloer.Signs

/-- Far out on the half line of discs of index two near each broken pair of a regular path the
orientation runs in the direction of minus the product of the signs of the pair. -/
def HasEndDirections (B : BasedDiagram) : Prop :=
  ∀ (A : Based.AnalyticData B) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)),
    2 < p → p ≠ ⊤ → A.IsPath J → B.IsHatRegular p J →
  ∀ (N : ℕ) (e : SymmetricProductSpace B.Surface B.d → EuclideanSpace ℝ (Fin N))
    (Tg : IsStripTarget (E := Fin B.d → ℂ) (Based.TR.upperTorus B) (Based.TR.lowerTorus B) e)
    (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)))
    (_h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus B) (Based.TR.upperTorus B))
    (x v : B.Generator)
    (χ : WhitneyClass (Based.TR.lowerTorus B) (Based.TR.upperTorus B) x.1 v.1),
    letI := Tg.isClosedEmbedding.isEmbedding.comapMetricSpace e
    Avoids 2 χ → ∀ (b : Based.GLUB.BrokenPair B J χ) (w₁ w₂ : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace B.Surface B.d)), w₁ ∈ b.2.2.2.1.1 → w₂ ∈ b.2.2.2.2.1 →
    ∀ γ : ℝ → UnparametrizedModuliSpace 𝓘(ℝ, Fin B.d → ℂ) J (Based.TR.lowerTorus B)
      (Based.TR.upperTorus B) x.1 v.1 χ, ContinuousOn γ (Ioi 0) → InjOn γ (Ioi 0) →
    (∀ ε > 0, ∀ᶠ t in atTop, ∃ u : moduliSpace 𝓘(ℝ, Fin B.d → ℂ) J (Based.TR.lowerTorus B)
        (Based.TR.upperTorus B) x.1 v.1 χ,
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin B.d → ℂ) J (Based.TR.lowerTorus B)
        (Based.TR.upperTorus B) x.1 v.1 χ u = γ t ∧
      FloerAnalysis.GLUB.IsNearBroken (FloerAnalysis.GLUB.stripCurve e w₁)
        (FloerAnalysis.GLUB.stripCurve e w₂) ε (FloerAnalysis.GLUB.stripCurve e u.1)) →
    ∀ᶠ t in atTop, FloerAnalysis.GLUB.IsDirectedAt
      {c | IsPositiveCoordinate (x := x) (y := v) o J χ c} γ
      (-(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
        o.diskSign (x := b.1) (y := v) J b.2.2.1.1 b.2.2.2.2.1)) t

/-- **Every based diagram has the end directions.** -/
theorem hasEndDirections (B : BasedDiagram) : HasEndDirections B :=
  fun A _ _ _ hp hp' hJ hreg _ _ Tg _ h𝒥 o _ _ _ hχ =>
    eventually_isDirectedAt_of_isHatRegular A Tg.isClosedEmbedding.isEmbedding h𝒥 o hp hp'
      hJ hreg hχ.1 hχ.2

end FarFloer.Signs

end
