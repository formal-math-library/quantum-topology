/-
Closeness to two spliced triangles in the chart of a rectangle with a long neck.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedClose
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartUniform

/-!
# Closeness to two spliced triangles

Two triangles are sections `ξ₁`, `ξ₂` of joined triangle charts that tend to zero at the common
vertex.  For a long neck `T` the glued chart turns the sections uniformly near the spliced one
into maps uniformly near the first triangle up to the time `T` and the second, moved on by `2T`,
after it; conversely the values near that splice lie in the target of the glued chart with chart
values near the spliced section.  So small zeros of the equation are the rectangles near the pair.

## Main results

* `FloerAnalysis.IsJoinedPair.exists_dist_glue_le`: sections near the spliced one.
* `FloerAnalysis.IsJoinedPair.exists_dist_splicedSection_le`: values near the splice.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis.IsJoinedPair

open GLUA (preSection)

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ Tδ : Set X} {x₁ y₁ w y₂ v : X} {ρ R r : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}
  {ξ₁ ξ₂ : ℝ × ℝ → Fin d → ℂ}

/-- The point of the second triangle of a point of the rectangle. -/
theorem move_mem_triangleStrip {T : ℝ} {x : ℝ × ℝ} (hx : x ∈ strip) (h₁ : x ≠ (0, 2 * T)) :
    x + (0, -(2 * T)) ∈ triangleStrip := by
  refine ⟨⟨by simpa using hx.1, mem_univ _⟩, fun he => h₁ ?_⟩
  have e₁ := congrArg Prod.fst (mem_singleton_iff.1 he)
  have e₂ := congrArg Prod.snd (mem_singleton_iff.1 he)
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, add_zero] at e₁ e₂
  exact Prod.ext e₁ (by simp only; linarith)

/-- **Sections near the spliced one** give values near the splice of the two triangles. -/
theorem exists_dist_glue_le
    (h : IsJoinedPair Tα Tβ Tγ Tδ x₁ y₁ w y₂ v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hb₁ : ∀ q ∈ triangleStrip, ‖ξ₁ q‖ ≤ r) (hb₂ : ∀ q ∈ triangleStrip, ‖ξ₂ q‖ ≤ r)
    (hs₁ : ∀ δ > 0, ∃ R', ∀ q ∈ strip, R' ≤ q.2 → ‖ξ₁ q‖ ≤ δ)
    (hs₂ : ∀ δ > 0, ∃ R', ∀ q ∈ strip, q.2 ≤ -R' → ‖ξ₂ q‖ ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∃ T₀, ∀ T > T₀, ∀ x ∈ strip, x ≠ 0 → x ≠ (0, 2 * T) → ∀ η : Fin d → ℂ, ‖η‖ ≤ m →
      preSection T ξ₁ ξ₂ (x + (0, -T)) + η ∈ ball (0 : Fin d → ℂ) ρ ∧
      dist (glueTop T Φ₁ Φ₂ (x, preSection T ξ₁ ξ₂ (x + (0, -T)) + η))
        (if x.2 ≤ T then Φ₁ (x, ξ₁ x)
          else Φ₂ (x + (0, -(2 * T)), ξ₂ (x + (0, -(2 * T))))) ≤ ε := by
  obtain ⟨r', hr', hr'ρ⟩ := exists_between hr
  obtain ⟨δ₁, hδ₁, H₁⟩ := h.fst.exists_dist_chart_le hr'ρ hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := h.snd.exists_dist_chart_le hr'ρ hε
  set m := min (min δ₁ δ₂ / 3) (r' - r)
  have hm : 0 < m := lt_min (by positivity) (sub_pos.2 hr')
  obtain ⟨T₀, hT₀⟩ := GLUA.exists_norm_preSection_sub_le hs₁ hs₂ hm
  refine ⟨m, hm, T₀, fun T hT x hx h₀ h₁ η hη => ?_⟩
  have hm1 : m ≤ min δ₁ δ₂ / 3 := min_le_left _ _
  have hm2 : m ≤ r' - r := min_le_right _ _
  have hy : x + (0, -T) ∈ strip := ⟨by simpa using hx.1, mem_univ _⟩
  rcases le_or_gt x.2 T with ht | ht
  · have hq : x ∈ triangleStrip := ⟨hx, by simpa using h₀⟩
    have h0 : (x + (0, -T)).2 ≤ 0 := by simp only [Prod.snd_add]; linarith
    have hp : x + (0, -T) + (0, T) = x := by ext <;> simp
    have hd := (hT₀ T hT _ hy).1 h0
    have hn := ((GLUA.norm_preSection_sub_le (ξ₁ := ξ₁) (ξ₂ := ξ₂) T (x + (0, -T))).1 h0).1
    rw [hp] at hd hn
    have hv : ‖preSection T ξ₁ ξ₂ (x + (0, -T)) + η‖ ≤ r' :=
      (norm_add_le _ _).trans (by linarith [hb₁ _ hq])
    refine ⟨mem_ball_zero_iff.2 (hv.trans_lt hr'ρ), ?_⟩
    rw [glueTop_of_le (q := (x, _)) ht, if_pos ht]
    refine H₁ _ hq _ (mem_closedBall_zero_iff.2 hv) _
      (mem_closedBall_zero_iff.2 ((hb₁ _ hq).trans hr'.le)) ?_
    rw [dist_eq_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by linarith [min_le_left δ₁ δ₂])
  · have hq := move_mem_triangleStrip hx h₁
    have h0 : 0 ≤ (x + (0, -T)).2 := by simp only [Prod.snd_add]; linarith
    have hp : x + (0, -T) + (0, -T) = x + (0, -(2 * T)) := by
      ext
      · simp
      · simp only [Prod.snd_add]; ring
    have hd := (hT₀ T hT _ hy).2 h0
    have hn := ((GLUA.norm_preSection_sub_le (ξ₁ := ξ₁) (ξ₂ := ξ₂) T (x + (0, -T))).2 h0).1
    rw [hp] at hd hn
    have hv : ‖preSection T ξ₁ ξ₂ (x + (0, -T)) + η‖ ≤ r' :=
      (norm_add_le _ _).trans (by linarith [hb₂ _ hq])
    refine ⟨mem_ball_zero_iff.2 (hv.trans_lt hr'ρ), ?_⟩
    rw [glueTop_of_lt (q := (x, _)) ht, if_neg (not_le.2 ht)]
    refine H₂ _ hq _ (mem_closedBall_zero_iff.2 hv) _
      (mem_closedBall_zero_iff.2 ((hb₂ _ hq).trans hr'.le)) ?_
    rw [dist_eq_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by linarith [min_le_right δ₁ δ₂])

/-- **Values near the splice** have chart values near the spliced section. -/
theorem exists_dist_splicedSection_le
    (h : IsJoinedPair Tα Tβ Tγ Tδ x₁ y₁ w y₂ v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hb₁ : ∀ q ∈ triangleStrip, ‖ξ₁ q‖ ≤ r) (hb₂ : ∀ q ∈ triangleStrip, ‖ξ₂ q‖ ≤ r)
    (hs₁ : ∀ δ > 0, ∃ R', ∀ q ∈ strip, R' ≤ q.2 → ‖ξ₁ q‖ ≤ δ)
    (hs₂ : ∀ δ > 0, ∃ R', ∀ q ∈ strip, q.2 ≤ -R' → ‖ξ₂ q‖ ≤ δ) {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∃ T₀, ∀ T > T₀, ∀ x ∈ strip, x ≠ 0 → x ≠ (0, 2 * T) → ∀ z : X,
      dist z (if x.2 ≤ T then Φ₁ (x, ξ₁ x)
        else Φ₂ (x + (0, -(2 * T)), ξ₂ (x + (0, -(2 * T))))) ≤ ε →
      (x, z) ∈ glueTopSet T R W₁ W₂ ∧
        glueTop T Φ₁ Φ₂ (x, glueTop T Ψ₁ Ψ₂ (x, z)) = z ∧
        ‖glueTop T Ψ₁ Ψ₂ (x, z) - preSection T ξ₁ ξ₂ (x + (0, -T))‖ ≤ m := by
  obtain ⟨ε₁, hε₁, H₁⟩ := h.fst.exists_dist_inverse_le hr (half_pos hm)
  obtain ⟨ε₂, hε₂, H₂⟩ := h.snd.exists_dist_inverse_le hr (half_pos hm)
  obtain ⟨T₀, hT₀⟩ := GLUA.exists_norm_preSection_sub_le hs₁ hs₂ (half_pos hm)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, max T₀ R, fun T hT x hx h₀ h₁ z hz => ?_⟩
  obtain ⟨hT₀', hTR⟩ := max_lt_iff.1 hT
  have hy : x + (0, -T) ∈ strip := ⟨by simpa using hx.1, mem_univ _⟩
  rw [mem_glueTopSet_iff]
  rcases le_or_gt x.2 T with ht | ht
  · have hq : x ∈ triangleStrip := ⟨hx, by simpa using h₀⟩
    rw [if_pos ht] at hz
    obtain ⟨hW, hv⟩ := H₁ _ hq _ (mem_closedBall_zero_iff.2 (hb₁ _ hq)) _
      (hz.trans (min_le_left _ _))
    simp only [glueTop_of_le (q := (x, _)) ht]
    refine ⟨Or.inl ⟨show x.2 < 2 * T - R by linarith, hW⟩, (h.fst.right_inv _ hW).2, ?_⟩
    have hpre := (hT₀ T hT₀' _ hy).1 (by simp only [Prod.snd_add]; linarith)
    rw [show x + (0, -T) + (0, T) = x by ext <;> simp, norm_sub_rev] at hpre
    rw [dist_eq_norm] at hv
    exact (norm_sub_le_norm_sub_add_norm_sub _ (ξ₁ x) _).trans (by linarith)
  · have hq := move_mem_triangleStrip hx h₁
    rw [if_neg (not_le.2 ht)] at hz
    obtain ⟨hW, hv⟩ := H₂ _ hq _ (mem_closedBall_zero_iff.2 (hb₂ _ hq)) _
      (hz.trans (min_le_right _ _))
    simp only [glueTop_of_lt (q := (x, _)) ht]
    refine ⟨Or.inr ⟨show R < x.2 by linarith, hW⟩, (h.snd.right_inv _ hW).2, ?_⟩
    have hpre := (hT₀ T hT₀' _ hy).2 (by simp only [Prod.snd_add]; linarith)
    rw [show x + (0, -T) + (0, -T) = x + (0, -(2 * T)) by
      ext
      · simp
      · simp only [Prod.snd_add]; ring, norm_sub_rev] at hpre
    rw [dist_eq_norm] at hv
    exact (norm_sub_le_norm_sub_add_norm_sub _ (ξ₂ (x + (0, -(2 * T)))) _).trans (by linarith)

end FloerAnalysis.IsJoinedPair
