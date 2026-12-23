/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.GenericFamily
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.MemberIndex
import Canon.Lemmas.FloerApplications.Based.GLUA.DiscChartExists
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberCharts

/-!
# The discs of the members in chart families, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberCharts`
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

variable {D : BasedDiagram} {A : AnalyticData D}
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

end FarFloer.Based.Continuation
