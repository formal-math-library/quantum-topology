/-
The singular parameters near a point at which the augmented equation is regular are null.
-/
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Canon.Lemmas.FloerAnalysis.TR.Slice
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Singular parameters are null

Let a family of paths with parameters in a Euclidean space be read in a chart family along a disc
`u`.  When the derivative of the equation in parameters and sections together is onto at the
section of `u`, and the discs of small parameters near `u` have sections near it, the small
parameters with a nearby disc that is not regular form a null set.

## Main results

* `FloerAnalysis.TR.exists_nhds_null_singular`: the null set.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ : Set X} {x y : X}

/-- **Singular parameters are null.**  See the introduction of the file. -/
theorem exists_nhds_null_singular [CompleteSpace (StripSections d p)]
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {m : ℕ}
    {J : EuclideanSpace ℝ (Fin m) → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {D : Set (EuclideanSpace ℝ (Fin m) × StripSections d p)} (hD : IsOpen D)
    (hsm : ContDiffOn ℝ ∞ (stripMap (chartLead Φ J) (chartZero Φ J)) D)
    (hconst : ∀ c ξ, (c, ξ) ∈ D → DifferentiableAt ℝ
      (stripMap (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J c)
        (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J c)) ((0 : EuclideanSpace ℝ (Fin 0)), ξ))
    {ξ₀ : StripSections d p} (h₀ : ((0 : EuclideanSpace ℝ (Fin m)), ξ₀) ∈ D)
    (hsurj : Function.Surjective
      (fderiv ℝ (stripMap (chartLead Φ J) (chartZero Φ J)) (0, ξ₀)))
    [FiniteDimensional ℝ ((fderiv ℝ (stripMap (chartLead Φ J) (chartZero Φ J)) (0, ξ₀)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (StripSections d p))).ker]
    {u : C(closedBall (0 : ℂ) 1, X)} (Q : EuclideanSpace ℝ (Fin m) →
      C(closedBall (0 : ℂ) 1, X) → Prop)
    (hsec : ∀ O ∈ 𝓝 ξ₀, ∃ N ∈ 𝓝 u, ∃ δ > 0, ∀ c, ‖c‖ < δ → ∀ v ∈ N, Q c v →
      ∃ ξ ∈ O, IsSectionOf Φ ρ ξ v ∧ stripMap (chartLead Φ J) (chartZero Φ J) (c, ξ) = 0) :
    ∃ N ∈ 𝓝 u, ∃ δ > 0, volume {c : EuclideanSpace ℝ (Fin m) | ‖c‖ < δ ∧
      ∃ v ∈ N, Q c v ∧ ¬ IsRegularDisc p (J c) Tα Tβ x y v} = 0 := by
  obtain ⟨B, hB, hzB, hBD, hnull⟩ :=
    exists_nhds_null_singular_parameters volume hD hsm h₀ hsurj
  obtain ⟨U₁, hU₁, O, hO, hsub⟩ := mem_nhds_prod_iff.1 (hB.mem_nhds hzB)
  obtain ⟨N, hN, δ, hδ, hsecN⟩ := hsec O hO
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU₁
  refine ⟨N, hN, min δ ε, lt_min hδ hε, measure_mono_null ?_ hnull⟩
  rintro c ⟨hc, v, hv, hQ, hnot⟩
  obtain ⟨ξ, hξ, hvξ, hzero⟩ := hsecN c (hc.trans_le (min_le_left _ _)) v hv hQ
  have hmem : (c, ξ) ∈ B :=
    hsub ⟨hball (by simpa using hc.trans_le (min_le_right δ ε)), hξ⟩
  refine ⟨(c, ξ), ⟨hmem, hzero, fun hs => hnot (isRegularDisc_of_family hΦ hvξ ⟨hzero, hs⟩
    ((hsm.contDiffAt (hD.mem_nhds (hBD hmem))).differentiableAt (by simp))
    (hconst c ξ (hBD hmem)))⟩, rfl⟩

end FloerAnalysis.TR
