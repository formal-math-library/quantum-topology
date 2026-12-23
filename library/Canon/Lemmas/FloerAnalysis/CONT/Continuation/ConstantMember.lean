/-
Regularity and index at the constant members of a continuation family.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRegular
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction

/-!
# Constant members

A Whitney disc between generators is either non-constant or the constant disc at one generator,
whose class has index zero.  So a family is regular at all its discs when it is regular at the
constant discs and at the non-constant ones (Ozsváth and Szabó, p.48).

## Main results

* `FloerAnalysis.Continuation.isMaslovIndex_zero_of_forall_eq`: constant discs have index zero.
* `FloerAnalysis.Continuation.isRegularMember_of_nonconstant`: regularity at every disc.
-/

open Set Function Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.Continuation

variable {D : PointedDiagram}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- The class of a constant continuation disc has index zero. -/
theorem isMaslovIndex_zero_of_forall_eq
    (hu : u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hc : ∀ c c', u c = u c') :
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 := by
  obtain ⟨-, hW, hφ, -⟩ := hu
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses φ
  rcases eq_or_ne μ 0 with rfl | h0
  · exact hμ
  obtain ⟨c, c', hne⟩ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses x.2 hμ h0 hW hφ
  exact absurd (hc c c') hne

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

end FloerAnalysis.Continuation
