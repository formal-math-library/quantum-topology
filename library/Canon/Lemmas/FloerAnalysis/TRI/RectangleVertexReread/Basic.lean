/-
A continuous piece with uniform limits is uniformly continuous.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Neighbourhood
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk

/-!
# A continuous piece with uniform limits is uniformly continuous

## Main results

* `FloerAnalysis.exists_forall_dist_lt_of_hasLimits`: a continuous piece with uniform limits is
  uniformly continuous.
-/

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace FloerAnalysis

open GLUB (HasLimits splice)

/-- A continuous piece with uniform limits is uniformly continuous. -/
theorem exists_forall_dist_lt_of_hasLimits {σ X : Type*} [PseudoMetricSpace σ] [CompactSpace σ]
    [MetricSpace X] {f : σ → ℝ → X} {x y : X} (h : HasLimits f x y)
    (hf : Continuous fun p : σ × ℝ => f p.1 p.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s s' t t', dist s' s ≤ η → |t' - t| ≤ η → dist (f s' t') (f s t) < ε := by
  obtain ⟨R, hR⟩ := h.atBot (ε / 2) (half_pos hε)
  obtain ⟨R', hR'⟩ := h.atTop (ε / 2) (half_pos hε)
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_univ (X := σ)).prod (isCompact_Icc (a := R - 2) (b := R' + 2)))
      |>.uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  refine ⟨min (η / 2) 1, lt_min (half_pos hη) one_pos, fun s s' t t' hs ht => ?_⟩
  obtain ⟨hl, hr⟩ := abs_le.1 (ht.trans (min_le_right _ _))
  by_cases hlow : t ≤ R - 1
  · linarith [dist_triangle_right (f s' t') (f s t) x, hR s t (by linarith),
      hR s' t' (by linarith)]
  by_cases hhigh : R' + 1 ≤ t
  · linarith [dist_triangle_right (f s' t') (f s t) y, hR' s t (by linarith),
      hR' s' t' (by linarith)]
  refine hu (s', t') ⟨mem_univ _, ⟨by linarith, by linarith⟩⟩ (s, t)
    ⟨mem_univ _, ⟨by linarith, by linarith⟩⟩ ?_
  rw [Prod.dist_eq, Real.dist_eq]
  exact max_lt ((hs.trans (min_le_left _ _)).trans_lt (half_lt_self hη))
    ((ht.trans (min_le_left _ _)).trans_lt (half_lt_self hη))

end FloerAnalysis
