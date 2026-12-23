/-
Small squares in the charts of rectangles of height tending to zero.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFlippedCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSquares

/-!
# Small squares in the charts of rectangles of small height

When the height tends to zero a rectangle is magnified at the first middle vertex.  Its
compactness then uses small squares in the strip chart, in this chart magnified by the flipped
coordinate and at the vertex that the magnification sends to an end (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.HasSmallFlippedSquares`: little energy in small squares of the three charts.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasSmallFlippedSquares_of_winding`: no winding suffices.
-/

open Bundle Set Filter Metric MeasureTheory Complex HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

/-- The times of the strip chart of a rectangle of height `h` off the closed segment between its
middle vertices. -/
def outerTimes (h : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∨ p.2 < 0 ∨ h < p.2}

/-- The times of the strip chart magnified by `R` off the middle vertices, which lie at the time
zero on one edge and after `R` on the edges. -/
def flippedTimes (R : ℝ) : Set (ℝ × ℝ) :=
  {p | (0 < p.1 ∨ p.2 ≠ 0 ∧ p.2 < R) ∧ (p.1 < 1 ∨ p.2 < R)}

/-- Small squares in the three charts of rectangles of heights `h n` magnified by `R n`. -/
structure HasSmallFlippedSquares {X : Type*} [TopologicalSpace X] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : X → W) (h R : ℕ → ℝ)
    (u : ℕ → C(closedBall (0 : ℂ) 1, X)) : Prop where
  /-- The chart of the strip. -/
  strip : HasSmallSquares e (fun n => outerTimes (h n))
    fun n => cornerForm 1 (diskExtension (u n))
  /-- The magnified chart of the strip. -/
  magnified : HasSmallSquares e (fun n => flippedTimes (R n))
    fun n => cornerForm 1 (diskExtension ((u n).comp (flippedShift (R n))))
  /-- The magnified chart at the other middle vertex. -/
  corner : HasSmallSquares e (fun _ => {p | 1 < -1 * p.2})
    fun n => cornerForm (circleNegI : ℂ) (diskExtension ((u n).comp (flippedShift (R n))))

/-- A square off the segment lies below or above it. -/
theorem closedBall_subset_outer_domains {h δ : ℝ} {z : ℝ × ℝ} (hh : 0 ≤ h)
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hsub : closedBall z δ ⊆ outerTimes h) :
    closedBall z δ ⊆ lowerDomain ∨ closedBall z δ ⊆ aboveDomain h := by
  have hsub' : closedBall z δ ⊆ rectangleTimes h := hsub.trans fun p hp => hp.imp id fun hp' => by
    rcases hp' with hp' | hp'
    · exact ⟨hp'.ne, (hp'.trans_le hh).ne⟩
    · exact ⟨(hh.trans_lt hp').ne', hp'.ne'⟩
  rcases closedBall_subset_rectangle_domains hz hsub' with h' | h' | h'
  · exact Or.inl h'
  · refine Or.inl fun p hp => (h' hp).elim Or.inl fun hm => (hsub hp).elim Or.inl fun ho => ?_
    rcases ho with ho | ho <;> linarith [hm.1, hm.2]
  · exact Or.inr h'

/-- A square in the magnified chart lies before the first vertex or between it and `R`. -/
theorem closedBall_subset_flipped_domains {R δ : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hsub : closedBall z δ ⊆ flippedTimes R) :
    closedBall z δ ⊆ {p | (0 < p.1 ∨ p.2 < 0) ∧ (p.1 < 1 ∨ p.2 < R)} ∨
      closedBall z δ ⊆ {p | (0 < p.1 ∨ 0 < p.2 ∧ p.2 < R) ∧ (p.1 < 1 ∨ p.2 < R)} := by
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ closedBall z δ → |p.1 - z.1| ≤ δ ∧ |p.2 - z.2| ≤ δ := fun hp => by
    simpa [mem_closedBall, Prod.dist_eq, Real.dist_eq] using hp
  rcases lt_or_ge δ z.1 with hδ | hδ
  · exact Or.inr fun p hp => ⟨Or.inl (by linarith [(abs_le.1 (hmem hp).1).1]), (hsub hp).2⟩
  by_cases h0 : z.2 + δ < 0
  · exact Or.inl fun p hp => ⟨Or.inr (by linarith [(abs_le.1 (hmem hp).2).2]), (hsub hp).2⟩
  have hedge : ∀ t, |t - z.2| ≤ δ → t ≠ 0 ∧ t < R := fun t ht =>
    (hsub (show ((0 : ℝ), t) ∈ closedBall z δ by
      simpa [mem_closedBall, Prod.dist_eq, Real.dist_eq, abs_of_nonneg hz.1.1] using
        ⟨hδ, ht⟩)).1.resolve_left (lt_irrefl _)
  have hpos : 0 < z.2 - δ := by
    by_contra hno
    push Not at hno h0
    exact (hedge 0 (abs_le.2 ⟨by linarith, by linarith⟩)).1 rfl
  exact Or.inr fun p hp => ⟨Or.inr ⟨by linarith [(abs_le.1 (hmem hp).2).1],
    (hedge p.2 (hmem hp).2).2⟩, (hsub hp).2⟩

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {h R : ℕ → ℝ} {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
  (hw : ∀ n m, HasDiscWinding SymmetricProductSpace.mk (D.w m) (diskExtension (u n)) 0)
  {C : ℝ} (hC : 0 ≤ C)
  (htame : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, IsTamedField Δ.metric G Δ.nearDiagonal C (J n z) ∧
    ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, J n z x a = I • a)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)

include hu hw hC htame he in
/-- **Without winding about the basepoints small squares in the three charts carry little.** -/
theorem hasSmallFlippedSquares_of_winding (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) (hjo : j ≠ o) (hh : ∀ n, 0 < h n) (hR : ∀ n, 1 ≤ R n)
    (hdual : ∀ n, 1 / Real.cosh (π * R n) = Real.tanh (π * h n)) :
    HasSmallFlippedSquares e h R u := by
  have hS : IsPreconnected (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    ((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPreconnected
  refine ⟨fun η hη r hr => ?_, fun η hη r hr => ?_, fun η hη r hr => ?_⟩
  · obtain ⟨ρ₁, hρ₁, h₁⟩ := Δ.exists_small_energy_rectangles G hu hw hC htame he hij hr hη
    obtain ⟨ρ₂, hρ₂, h₂⟩ := Δ.exists_small_energy_rectangles G hu hw hC htame he hio hr hη
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun n z hz s hs hzD => ?_⟩
    simp only [le_min_iff] at hs
    rcases closedBall_subset_outer_domains (hh n).le hz hzD with hU | hU
    · exact h₁ n lowerDomain (discChart 1) (hu n).isStripSolution_lower
        isPreconnected_lowerDomain_inter exists_edge_mem_domains.2.1
        (fun _ hw => norm_discChart_le norm_one hw) (fun _ hw => norm_discChart_lt norm_one hw)
        z hz s hs.1 hU
    · exact h₂ n (aboveDomain (h n)) (discChart 1) ((hu n).isStripSolution_above le_rfl)
        (isPreconnected_rectangle_domains _ 0).2.1 (exists_edge_mem_rectangle_domains _ 0).2.1
        (fun _ hw => norm_discChart_le norm_one hw) (fun _ hw => norm_discChart_lt norm_one hw)
        z hz s hs.2 hU
  · obtain ⟨ρ₁, hρ₁, h₁⟩ := Δ.exists_small_energy_rectangles G hu hw hC htame he hjl hr hη
    obtain ⟨ρ₂, hρ₂, h₂⟩ := Δ.exists_small_energy_rectangles G hu hw hC htame he hjo hr hη
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun n z hz s hs hzD => ?_⟩
    simp only [le_min_iff] at hs
    have hle : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → ‖flippedPoint (R n) (discChart 1 w)‖ ≤ 1 :=
      fun w hw => norm_flippedPoint_le _ (norm_discChart_le norm_one hw)
    have hlt : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → ‖flippedPoint (R n) (discChart 1 w)‖ < 1 :=
      fun w hw => norm_flippedPoint_lt _ (norm_discChart_lt norm_one hw)
    have hR0 : 0 < R n := zero_lt_one.trans_le (hR n)
    refine le_trans (le_of_eq ?_) ((closedBall_subset_flipped_domains hz hzD).elim
      (fun hU => h₁ n {p | (0 < p.1 ∨ p.2 < 0) ∧ (p.1 < 1 ∨ p.2 < R n)}
        (fun w => flippedPoint (R n) (discChart 1 w))
        ((hu n).isStripSolution_flipped (hdual n) ?_ ?_ ?_) ?_
        ⟨(1, -1), ⟨Or.inl one_pos, Or.inr (by dsimp only; linarith)⟩,
          Or.inr rfl⟩ hle hlt z hz s hs.1 hU)
      fun hU => h₂ n {p | (0 < p.1 ∨ 0 < p.2 ∧ p.2 < R n) ∧ (p.1 < 1 ∨ p.2 < R n)}
        (fun w => flippedPoint (R n) (discChart 1 w))
        ((hu n).isStripSolution_flipped (hdual n) ?_ ?_ ?_) ?_
        ⟨(1, 0), ⟨Or.inl one_pos, Or.inr hR0⟩, Or.inr rfl⟩ hle hlt z hz s hs.2 hU)
    · refine setLIntegral_congr_fun ((measurableSet_Ioo.prod MeasurableSet.univ).inter
        measurableSet_closedBall) fun w hw => ?_
      rw [Filter.EventuallyEq.fderiv_eq]
      exact eventually_of_mem (Icc_prod_univ_mem_nhds hw.1) fun q hq => congrArg e
        (diskExtension_comp_flippedShift _ _ (norm_discChart_le norm_one (re_coord_mem hq)))
    · exact ((isOpen_lt continuous_const continuous_fst).union
        (isOpen_lt continuous_snd continuous_const)).inter
          ((isOpen_lt continuous_fst continuous_const).union
            (isOpen_lt continuous_snd continuous_const))
    · exact fun t ht => Or.inl ⟨ht.1.resolve_left (lt_irrefl _), hR0, rfl⟩
    · exact fun t ht => ht.2.resolve_left (lt_irrefl _)
    · rwa [inter_eq_right.2 (show Ioo (0 : ℝ) 1 ×ˢ univ ⊆
        {p : ℝ × ℝ | (0 < p.1 ∨ p.2 < 0) ∧ (p.1 < 1 ∨ p.2 < R n)} from
          fun p hp => ⟨Or.inl hp.1.1, Or.inl hp.1.2⟩)]
    · exact ((isOpen_lt continuous_const continuous_fst).union
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))).inter
            ((isOpen_lt continuous_fst continuous_const).union
              (isOpen_lt continuous_snd continuous_const))
    · exact fun t ht => Or.inr ⟨(ht.1.resolve_left (lt_irrefl _)).1,
        (ht.1.resolve_left (lt_irrefl _)).2, rfl⟩
    · exact fun t ht => ht.2.resolve_left (lt_irrefl _)
    · rwa [inter_eq_right.2 (show Ioo (0 : ℝ) 1 ×ˢ univ ⊆
        {p : ℝ × ℝ | (0 < p.1 ∨ 0 < p.2 ∧ p.2 < R n) ∧ (p.1 < 1 ∨ p.2 < R n)} from
          fun p hp => ⟨Or.inl hp.1.1, Or.inl hp.1.2⟩)]
  · obtain ⟨ρ, hρ, h₁⟩ := Δ.exists_small_energy_rectangles G hu hw hC htame he hlo hr hη
    refine ⟨ρ, hρ, fun n z hz s hs hzD => le_trans (le_of_eq ?_) (h₁ n
      {p | 1 < -1 * p.2} (fun w => flippedPoint (R n) (discChart (-I) w))
      ((hu n).isStripSolution_flipped_corner (hdual n) (hR n) le_rfl) ?_
      ⟨((0 : ℝ), (-2 : ℝ)), by norm_num, Or.inl rfl⟩
      (fun w hw => norm_flippedPoint_le _ (norm_discChart_le (by simp) hw))
      (fun w hw => norm_flippedPoint_lt _ (norm_discChart_lt (by simp) hw)) z hz s hs hzD)⟩
    · refine setLIntegral_congr_fun ((measurableSet_Ioo.prod MeasurableSet.univ).inter
        measurableSet_closedBall) fun w hw => ?_
      rw [Filter.EventuallyEq.fderiv_eq]
      refine eventually_of_mem (Icc_prod_univ_mem_nhds hw.1) fun q hq => congrArg e ?_
      simpa [cornerForm, circleNegI] using diskExtension_comp_flippedShift (u n) (R n)
        (norm_discChart_le (Circle.norm_coe circleNegI) (re_coord_mem hq))
    · have hconv : Convex ℝ {p : ℝ × ℝ | (1 : ℝ) < -1 * p.2} := by
        simpa [preimage] using (convex_Ioi (1 : ℝ)).linear_preimage
          ((-1 : ℝ) • LinearMap.snd ℝ ℝ ℝ)
      exact (hconv.inter ((convex_Ioo (0 : ℝ) 1).prod convex_univ)).isPreconnected

end MultiAnalyticData

end FloerAnalysis
