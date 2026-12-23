/-
Maps near a disc spliced with a triangle at its first vertex, read in the glued chart family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomChart
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomCutSection
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedClose
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartUniform

/-!
# Readings near the splice at the first vertex

In chart families joined at the first vertex a disc and a triangle are sections that tend to zero
at the joined ends.  For late necks maps uniformly near the disc moved back by `2 T` up to the time
`-T`, followed by the triangle, have readings in the glued family uniformly near the spliced
section, and this is the representative of the glued pair in the frame of the triangle.

## Main results

* `FarFloer.Signs.IsJoinedBottom.exists_dist_preSection_le`: maps near the splice.
* `FarFloer.Signs.rep_frame_gluedSection`: the spliced section in the frame of the triangle.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer
open FloerAnalysis

noncomputable section

namespace FarFloer.Signs

/-- The spliced section of two pieces read in the frame of the triangle is the spliced map of
their zeros. -/
theorem rep_frame_gluedSection {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Bool → Finset ℝ}
    {hC : ∀ k, IsSpaced (C k)} (hC₁ : C false = ∅) (hC₂ : C true = {0})
    {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
    (P : ∀ k, Punctured.PuncturedPiece (CR.realSubspace d) (hC k) p (G k)) {T : ℝ}
    (hN : Punctured.IsLongNeck C T) :
    EqOn (Punctured.rep (Punctured.frameSections (j := true) hC hC₁ hN
        (Punctured.gluedSection P hN)))
      (fun q => GLUA.preSection T (Punctured.rep (P false).sol) (Punctured.rep (P true).sol)
        (q + (0, T))) FloerAnalysis.triangleStrip := by
  have e : Punctured.gluedSection P hN = shiftPair hN (P false).sol (P true).sol := by
    rw [Punctured.gluedSection, Fintype.sum_bool]
    exact add_comm _ _
  rw [e]
  exact rep_frame_shiftPair hC₁ hC₂ hN _ _

namespace IsJoinedBottom

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x x' y v : X} {ρ R r : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  {ξ₁ ξ₂ : ℝ × ℝ → Fin d → ℂ} {w f : ℝ × ℝ → X}

/-- Maps near the splice of the disc and the triangle have chart values uniformly near the spliced
section. -/
theorem exists_dist_preSection_le
    (hJ : IsJoinedBottom Tα Tβ Tγ x x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hb₁ : ∀ q ∈ HeegaardFloer.strip, ‖ξ₁ q‖ ≤ r)
    (hb₂ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖ξ₂ q‖ ≤ r)
    (hs₁ : ∀ δ > 0, ∃ R', ∀ q ∈ HeegaardFloer.strip, R' ≤ q.2 → ‖ξ₁ q‖ ≤ δ)
    (hs₂ : ∀ δ > 0, ∃ R', ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -R' → ‖ξ₂ q‖ ≤ δ)
    (hw : ∀ q ∈ HeegaardFloer.strip, w q = Φ₁ (q, ξ₁ q))
    (hf : ∀ q ∈ FloerAnalysis.triangleStrip, f q = Φ₂ (q, ξ₂ q)) {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∃ T₀, ∀ T > T₀, ∀ u : ℝ × ℝ → X,
      (∀ q ∈ FloerAnalysis.triangleStrip,
        dist (u q) (if q.2 ≤ -T then w (q + (0, 2 * T)) else f q) ≤ ε) →
      ∀ q ∈ FloerAnalysis.triangleStrip, (q, u q) ∈ glueBottomSet T R W₁ W₂ ∧
        glueBottom T Φ₁ Φ₂ (q, glueBottom T Ψ₁ Ψ₂ (q, u q)) = u q ∧
        ‖glueBottom T Ψ₁ Ψ₂ (q, u q) - GLUA.preSection T ξ₁ ξ₂ (q + (0, T))‖ ≤ m := by
  obtain ⟨ε₁, hε₁, H₁⟩ := GLUA.exists_dist_inverse_le hJ.fst hr (half_pos hm)
  obtain ⟨ε₂, hε₂, H₂⟩ := hJ.snd.exists_dist_inverse_le hr (half_pos hm)
  obtain ⟨T₀, hT₀⟩ := GLUA.exists_norm_preSection_sub_le hs₁ hs₂ (half_pos hm)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, max T₀ R, fun T hT u hu q hq => ?_⟩
  obtain ⟨hT₀', hTR⟩ := max_lt_iff.1 hT
  have hd := hu q hq
  have hqs : q + (0, T) ∈ HeegaardFloer.strip := ⟨by simpa using hq.1.1, mem_univ _⟩
  have hq₁ : q + (0, 2 * T) ∈ HeegaardFloer.strip := ⟨by simpa using hq.1.1, mem_univ _⟩
  by_cases h0 : q.2 ≤ -T
  · have hback : q + (0, T) + (0, T) = q + (0, 2 * T) := by ext <;> simp; ring
    rw [if_pos h0, hw _ hq₁] at hd
    obtain ⟨hW, hv⟩ := H₁ _ hq₁ _ (mem_closedBall_zero_iff.2 (hb₁ _ hq₁)) _
      (hd.trans (min_le_left _ _))
    simp only [glueBottom_of_le, h0]
    refine ⟨mem_glueBottomSet_iff.2 (Or.inl ⟨show q.2 < -R by linarith, hW⟩),
      (hJ.fst.right_inv _ hW).2, ?_⟩
    have hpre := (hT₀ T hT₀' _ hqs).1 (show (q + (0, T)).2 ≤ (0 : ℝ) by simp; linarith)
    rw [hback, norm_sub_rev] at hpre
    rw [dist_eq_norm] at hv
    exact (norm_sub_le_norm_sub_add_norm_sub _ (ξ₁ (q + (0, 2 * T))) _).trans (by linarith)
  · have hlt : -T < q.2 := not_le.1 h0
    have hback : q + (0, T) + (0, -T) = q := by ext <;> simp
    rw [if_neg h0, hf q hq] at hd
    obtain ⟨hW, hv⟩ := H₂ q hq _ (mem_closedBall_zero_iff.2 (hb₂ q hq)) _
      (hd.trans (min_le_right _ _))
    simp only [glueBottom_of_lt, hlt]
    refine ⟨mem_glueBottomSet_iff.2 (Or.inr ⟨show R - 2 * T < q.2 by linarith, hW⟩),
      (hJ.snd.right_inv _ hW).2, ?_⟩
    have hpre := (hT₀ T hT₀' _ hqs).2 (show (0 : ℝ) ≤ (q + (0, T)).2 by simp; linarith)
    rw [hback, norm_sub_rev] at hpre
    rw [dist_eq_norm] at hv
    exact (norm_sub_le_norm_sub_add_norm_sub _ (ξ₂ q) _).trans (by linarith)

end IsJoinedBottom

end FarFloer.Signs

end
