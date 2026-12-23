/-
Regularity of the discs of a family of paths that depends on the time.
-/
import Canon.Lemmas.FloerAnalysis.TR.ChartStripCoeff

/-!
# Regular discs of a family of paths

A disc of a family `K t` of paths solves at the point `(s, t)` of the strip the equation of the
path `K t`.  In a chart family along it the coefficients at `(x, v)` are those of the path
`K x.2`, and the disc is regular when in some chart it is a section at which the linearised
equation is onto.  The coefficients of such a family are the restriction to the time of those of
a family of paths with one more parameter, so they satisfy the hypotheses of the strip equation
as soon as the family does not depend on the time beyond some `T`.

## Main definitions

* `FloerAnalysis.Continuation.familyLead Φ K`, `FloerAnalysis.Continuation.familyZero Φ K`: the
  coefficients in a chart, for a family with parameters.
* `FloerAnalysis.Continuation.IsRegularMember p K Tα Tβ x y u`: the disc is regular.

## Main results

* `FloerAnalysis.Continuation.isStripCoeff_family`: the hypotheses of the strip equation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.Continuation

open TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {P : Type*}

/-- The coefficient of `∂ξ/∂t` in the chart, for families of paths with parameters: at a point of
the strip it is that of the path at the time of the point. -/
def familyLead (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (K : P → ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : LeadCoeff d P :=
  fun x z => chartLead Φ (fun q : P × ℝ => K q.1 q.2) x ((z.1, x.2), z.2)

/-- The term of order zero in the chart, for families of paths with parameters. -/
def familyZero (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (K : P → ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : ZeroCoeff d P :=
  fun x z => chartZero Φ (fun q : P × ℝ => K q.1 q.2) x ((z.1, x.2), z.2)

/-- The disc `u` from `x` to `y` of the family `K` is regular: in some chart family it is a
section at which the linearised equation of the family is onto `L^p`. -/
def IsRegularMember (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (Tα Tβ : Set X) (x y : X) (u : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ Φ Ψ V W ρ R, IsDiscChart Tα Tβ x y Φ Ψ V W ρ R ∧
    ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ u ∧
      IsRegularZero (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ξ)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Tα Tβ : Set X} {x y : X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R T : ℝ}

/-- A family of paths that does not depend on the time beyond `T`, in a chart along a disc,
gives coefficients of the strip equation. -/
theorem isStripCoeff_family (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {U : Set P} (hU : IsOpen U)
    (K : P → ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (hK : ∀ c ∈ U, ∀ t, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (K c t))
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : (P × ℝ) × (ℝ × (Fin d → ℂ)) => coefficients (K b.1.1 b.1.2) x₀ b.2)
      ((U ×ˢ univ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hpos : ∀ c ∈ U, ∀ t, T ≤ t → K c t = K c T)
    (hneg : ∀ c ∈ U, ∀ t ≤ -T, K c t = K c (-T))
    (hβ : ∀ c ∈ U, ∀ t, ∀ z ∈ Tβ, ∃ G,
      TorusChart.IsStraightening (K c t) z Tβ (TorusChart.coordIm d) G)
    (hα : ∀ c ∈ U, ∀ t, ∀ z ∈ Tα, ∃ G,
      TorusChart.IsStraightening (K c t) z Tα (TorusChart.coordIm d) G) :
    IsStripCoeff U ρ (max (R + 1) T) (familyLead Φ K) (familyZero Φ K) := by
  have h' : IsStripCoeff (U ×ˢ (univ : Set ℝ)) ρ (R + 1)
      (chartLead Φ fun q : P × ℝ => K q.1 q.2) (chartZero Φ fun q : P × ℝ => K q.1 q.2) :=
    isStripCoeff_chart h (hU.prod isOpen_univ) _ (fun q hq => hK q.1 hq.1 q.2) hsm
      (fun q hq => hβ q.1 hq.1 q.2) fun q hq => hα q.1 hq.1 q.2
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => (q.1, (q.2.1, q.1.2), q.2.2))
      (strip ×ˢ U ×ˢ ball 0 ρ) (strip ×ˢ (U ×ˢ univ) ×ˢ ball 0 ρ) :=
    fun q hq => ⟨hq.1, ⟨hq.2.1, mem_univ _⟩, hq.2.2⟩
  have hcd : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => (q.1, (q.2.1, q.1.2), q.2.2) :=
    contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_snd))
  refine ⟨⟨hU, h.radius_pos, h'.contDiffOn_lead.comp hcd.contDiffOn hmaps,
    h'.contDiffOn_zero.comp hcd.contDiffOn hmaps, fun s hs t ht z hz => ?_,
    fun s hs t ht z hz => ?_, fun q hq hR c hc => ?_⟩, fun q hq z hz => ?_,
    fun q hq he z hz => ?_⟩
  · have hR' : R + 1 ≤ t := (le_max_left _ _).trans ht
    have h1 := h'.static_pos s hs t hR' ((z.1, t), z.2) ⟨⟨hz.1, mem_univ _⟩, hz.2⟩
    have h2 := h'.static_pos s hs _ (le_max_left (R + 1) T)
      ((z.1, max (R + 1) T), z.2) ⟨⟨hz.1, mem_univ _⟩, hz.2⟩
    have e : K z.1 t = K z.1 (max (R + 1) T) :=
      (hpos _ hz.1 t ((le_max_right _ _).trans ht)).trans
        (hpos _ hz.1 _ (le_max_right _ _)).symm
    refine ⟨h1.1.trans (Eq.trans ?_ h2.1.symm), h1.2.trans (Eq.trans ?_ h2.2.symm)⟩ <;>
      simp only [chartLead, chartZero, e]
  · have hR' : t ≤ -(R + 1) := ht.trans (neg_le_neg (le_max_left _ _))
    have h1 := h'.static_neg s hs t hR' ((z.1, t), z.2) ⟨⟨hz.1, mem_univ _⟩, hz.2⟩
    have h2 := h'.static_neg s hs _ (neg_le_neg (le_max_left (R + 1) T))
      ((z.1, -max (R + 1) T), z.2) ⟨⟨hz.1, mem_univ _⟩, hz.2⟩
    have e : K z.1 t = K z.1 (-max (R + 1) T) :=
      (hneg _ hz.1 t (ht.trans (neg_le_neg (le_max_right _ _)))).trans
        (hneg _ hz.1 _ (neg_le_neg (le_max_right _ _))).symm
    refine ⟨h1.1.trans (Eq.trans ?_ h2.1.symm), h1.2.trans (Eq.trans ?_ h2.2.symm)⟩ <;>
      simp only [chartLead, chartZero, e]
  · exact h'.end_zero q hq ((le_max_left _ _).trans hR) (c, q.2) ⟨hc, mem_univ _⟩
  · exact h'.sq_lead q hq ((z.1, q.2), z.2) ⟨⟨hz.1, mem_univ _⟩, hz.2⟩
  · exact h'.totallyReal q hq he ((z.1, q.2), z.2) ⟨⟨hz.1, mem_univ _⟩, hz.2⟩

end FloerAnalysis.Continuation
