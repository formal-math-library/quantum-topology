/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantMember

/-!
# Constant members, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantMember`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Function Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Based.Continuation

open FloerAnalysis
open FloerAnalysis.Continuation

variable {D : BasedDiagram}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- **Regularity at every disc.**  When the family is regular at the constant disc at each
generator, it is regular at a disc as soon as it is so in case the disc is not constant. -/
theorem isRegularMember_of_nonconstant {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hconst : IsRegularMember p K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1
      (ContinuousMap.const _ x.1))
    (hu : u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hne : (∃ c c', u c ≠ u c') →
      IsRegularMember p K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) :
    IsRegularMember p K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u := by
  by_cases h : ∃ c c', u c ≠ u c'
  · exact hne h
  simp only [not_exists, not_not] at h
  obtain ⟨-, hW, -⟩ := hu
  have hux : ∀ c, u c = x.1 := fun c =>
    (h c StripPath.bottomPoint).trans (hW.1 StripPath.bottomPoint rfl)
  obtain rfl : y = x := Subtype.ext ((hW.2.1 StripPath.topPoint rfl).symm.trans (hux _))
  rwa [show u = ContinuousMap.const _ y.1 from ContinuousMap.ext hux]

end FarFloer.Based.Continuation
