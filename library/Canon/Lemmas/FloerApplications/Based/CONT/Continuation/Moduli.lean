/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.Regularity
import Canon.Lemmas.FloerApplications.Based.TR.SectionConvergence
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Moduli

/-!
# Moduli spaces of continuation disks, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Continuation.Moduli`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FarFloer.Based.Continuation

open FloerAnalysis
open FloerAnalysis.Continuation

open TR

variable {D : BasedDiagram} {A : AnalyticData D}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {x y : D.Generator}
  {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- In a chart family a joining family of paths of the data gives coefficients of the strip
equation. -/
theorem isStripCoeff_of_joining (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) :
    IsStripCoeff univ ρ (max (R + 1) T) (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) :=
  by
  have hsm : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : (EuclideanSpace ℝ (Fin 0) × ℝ) × (ℝ × (Fin D.d → ℂ)) =>
        coefficients (K b.1.2) x₀ b.2)
      ((univ ×ˢ univ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) :=
    fun x₀ => (h.contDiffOn x₀).comp
      (f := fun b : (EuclideanSpace ℝ (Fin 0) × ℝ) × (ℝ × (Fin D.d → ℂ)) => (b.1.2, b.2))
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun b hb => ⟨mem_univ _, hb.2⟩
  refine isStripCoeff_family (T := T) hc isOpen_univ (fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (fun _ _ t => h.isPath t) hsm (fun _ _ t ht => ?_) (fun _ _ t ht => ?_) (fun _ _ t z hz => ?_)
    fun _ _ t z hz => ?_
  · exact (h.eq_top t ht).trans (h.eq_top T le_rfl).symm
  · exact (h.eq_bot t ht).trans (h.eq_bot (-T) le_rfl).symm
  · exact TorusChart.exists_straightening_upper A.toNearlySymmetricData (hK t) hz
  · exact TorusChart.exists_straightening_lower A.toNearlySymmetricData (hK t) hz

/-- **The chart at a regular continuation disk of a diagram.**  The dimension is the dimension of
the kernel of the surjective linearised equation, `hker` in every chart family. -/
theorem exists_chart_of_isRegularMember (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (u : discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    (hreg : IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u.1) {n : ℕ}
    (hker : ∀ (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin D.d → ℂ)))
      (W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)) (ρ R : ℝ),
      IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R →
      ∀ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ u.1 →
        Function.Surjective (fderiv ℝ (equation Φ K) ξ) →
        FiniteDimensional ℝ (fderiv ℝ (equation (p := p) Φ K) ξ).ker ∧
          Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ K) ξ).ker = n) :
    ∃ e : OpenPartialHomeomorph (discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ)
      (EuclideanSpace ℝ (Fin n)), u ∈ e.source := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, hzero⟩ := hreg
  have hab := isStripCoeff_of_joining h hK hc
  have hdom : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈
      stripDomain (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ := ⟨mem_univ _, hξ.1⟩
  have hsurj := surjective_fderiv_equation
    (((contDiffOn_stripMap hp hp' hab).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt (by simp)) hzero
  obtain ⟨hfin, hn⟩ := hker Φ Ψ V W ρ R hc ξ hξ hsurj
  exact exists_chart_of_surjective h hp hp' hc hab x.2 y.2
    (fun w hw => isSmoothUpToBoundary_and_hasExponentialEnds A h hK hw) u hξ hsurj hn

end FarFloer.Based.Continuation
