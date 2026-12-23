import Canon.Lemmas.FloerAnalysis.GLUA.Spliced
import Canon.Lemmas.FloerAnalysis.GLUB.JoinedPieces
import Canon.Lemmas.FloerAnalysis.GLUB.SectionOfZero

/-!
# Spliced coefficients are those of the glued chart

The coefficients of two joined chart families, clamped and cut outside the ball, spliced at a long
neck, are on the strip and the ball those of the glued chart family.

## Main results

* `FloerAnalysis.GLUB.isChartCoefficients_spliceCoefficients`: two joined ones, spliced.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric MeasureTheory

noncomputable section

namespace FloerAnalysis.GLUB

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {Tα Tβ : Set X} {x y z : X}
  {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}
  {ρ R r T : ℝ}

omit [Fact (1 ≤ p)] in
/-- Spliced at a long neck, the clamped coefficients of joined chart families are on the strip
and the ball those of the glued chart family. -/
theorem isChartCoefficients_spliceCoefficients {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ} {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₁ W₂ : Set ((ℝ × ℝ) × X)}
    {c₁ c₂ : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)}
    (h : IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hc₁ : IsClampedChart c₁ Φ₁ J R r) (hc₂ : IsClampedChart c₂ Φ₂ J R r) (hT : R < T) :
    IsChartCoefficients (glueTime T Φ₁ Φ₂) J ρ
      (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip c₁ c₂ T) := by
  have hrad : (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip c₁ c₂ T).radius = r := by
    show min c₁.radius c₂.radius = r
    rw [hc₁.radius_eq, hc₂.radius_eq, min_self]
  have key : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip c₁ c₂ T).a q v =
          chartA (glueTime T Φ₁ Φ₂) J (q, v) ∧
        (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip c₁ c₂ T).b q v =
          chartB (glueTime T Φ₁ Φ₂) J (q, v) := by
    intro q hq v hv
    obtain ⟨ha, hb⟩ := h.coefficients_glue J (T := T) (q := (q, v))
      ((h.isDiscChart_glue hT).subset_source ⟨hq, closedBall_subset_ball hr hv⟩)
    have hshift : ∀ c : ℝ, GLUA.timeShift c q = q + (0, c) := fun c => by
      simp [GLUA.timeShift, Prod.ext_iff]
    have hmem : ∀ c : ℝ, q + (0, c) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun c =>
      ⟨by simpa using hq.1, mem_univ _⟩
    rw [ha, hb]
    simp only [GLUA.spliceCoefficients, GLUA.splicedField, glueTime, hshift]
    split_ifs
    · exact hc₁.eq_chart h.fst hr _ (hmem T) v (hc₁.radius_eq.symm ▸ hv)
    · exact hc₂.eq_chart h.snd hr _ (hmem (-T)) v (hc₂.radius_eq.symm ▸ hv)
  exact ⟨hrad.trans_lt hr, fun q hq v hv => (key q hq v (hrad ▸ hv)).1,
    fun q hq v hv => (key q hq v (hrad ▸ hv)).2⟩

end FloerAnalysis.GLUB
