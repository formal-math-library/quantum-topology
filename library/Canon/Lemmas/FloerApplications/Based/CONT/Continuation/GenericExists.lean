/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.FamilyDensity
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists

/-!
# Generic joining families exist, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FarFloer.Based.Continuation

open FloerAnalysis
open FloerAnalysis.Continuation

open TR

variable {D : BasedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A generic joining family**: nothing is asked of the two ends but to be paths of the
data. -/
theorem exists_genericFamily (hp : 2 < p) (hp' : p ≠ ⊤)
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h₀ : A.IsPath J₀) (h₁ : A.IsPath J₁) :
    ∃ K, IsPathJoining K J₀ J₁ 1 ∧ (∀ t, A.IsPath (K t)) ∧
      ∀ (x y : D.Generator) (φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1),
        ∀ u ∈ discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ, (∃ z z', u z ≠ u z') →
          IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u := by
  obtain ⟨J, hJ, hbot, htop, hsm⟩ := A.toNearlySymmetricData.exists_joiningFamily h₀ h₁
  have hjoin : IsPathJoining J J₀ J₁ 1 := ⟨fun t => (hJ t).1, hbot, htop, hsm⟩
  obtain ⟨m, Y, δ, h, O, H⟩ := exists_isPerturbation zero_lt_one hJ hjoin
  obtain ⟨c, hc⟩ := (H.dense_regularParameters hp hp' (H.hasFredholmMembers hp hp')
    (H.hasNullSingularMoves hp hp')).nonempty
  refine ⟨member J Y h c, ?_, H.isPath_member c, hc⟩
  have hK := H.isPathJoining_member c
  rwa [hbot (-1) le_rfl, htop 1 le_rfl] at hK

end FarFloer.Based.Continuation
