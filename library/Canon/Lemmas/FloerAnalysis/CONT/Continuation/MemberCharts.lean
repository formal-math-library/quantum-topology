/-
Charts and Fredholm linearisations at the discs of the members.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericFamily
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberIndex
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartExists

/-!
# The discs of the members in chart families

Every disc of a member is a section of some chart family, and the linearised equation of the
member at every section of a disc is Fredholm.

## Main results

* `FloerAnalysis.Continuation.exists_sectionChart_disc`: a chart family along a disc.
* `FloerAnalysis.Continuation.IsPerturbation.hasFredholmMembers`: Fredholm linearisations.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.Continuation

open TR

variable {D : PointedDiagram} {A : AnalyticData D}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A disc of a joining family of paths of the data is a section of a chart family. -/
theorem exists_sectionChart_disc
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
    (hjoin : IsPathJoining J J₀ J₁ T) (hJ : ∀ t, A.IsPath (J t)) {x y : D.Generator}
    {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs J (lowerTorus D) (upperTorus D) x.1 y.1 φ) :
    ∃ Φ Ψ V W ρ R, IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R ∧
      ∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ u := by
  obtain ⟨hsm, hends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds A hjoin hJ hu
  obtain ⟨hW, -⟩ := (mem_discs_iff hjoin).1 hu
  exact GLUA.exists_sectionChart_diagram A p ⟨J 0, hJ 0⟩ x y hW hsm hends

/-- **The linearised equations of the members are Fredholm.** -/
theorem IsPerturbation.hasFredholmMembers {m : ℕ} {T δ : ℝ}
    {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {h : ℕ → ℝ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
    (H : IsPerturbation A.toNearlySymmetricData J T Y δ h O) (hp : 2 < p) (hp' : p ≠ ⊤) :
    HasFredholmMembers J Y h p :=
  fun _ _ c _ _ hu _ _ _ _ _ _ hΦ _ hξ =>
    (isFredholm_index_equation (H.isPathJoining_member c) (H.isPath_member c) hp hp' hu hΦ hξ).1

end FloerAnalysis.Continuation
