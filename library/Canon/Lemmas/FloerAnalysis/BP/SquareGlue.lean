/-
Two squares glued along an edge.
-/
import Canon.Lemmas.FloerAnalysis.BP.AvoidingHomotopy

/-!
# Gluing squares

Two maps of the unit square which agree along the last side of the first and the first side of
the second make one map, in which they occupy the parameters up to `u` and from `u` on.

## Main results

* `FloerAnalysis.BP.exists_glue_squares`: the glued map.
* `FloerAnalysis.BP.IsAvoidingHomotopic.reverse`: reversed homotopies.
-/

noncomputable section

open Set Function Topology

namespace FloerAnalysis.BP

variable {X : Type*} [TopologicalSpace X]

/-- Two squares with a common edge glued with the proportion `u`. -/
theorem exists_glue_squares {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {G₁ G₂ : ℝ × ℝ → X}
    (h₁ : ContinuousOn G₁ (Icc 0 1 ×ˢ Icc 0 1)) (h₂ : ContinuousOn G₂ (Icc 0 1 ×ˢ Icc 0 1))
    (he : ∀ t ∈ Icc (0 : ℝ) 1, G₁ (1, t) = G₂ (0, t)) :
    ∃ G : ℝ × ℝ → X, ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) u, ∀ t, G (s, t) = G₁ (s / u, t)) ∧
      ∀ s ∈ Icc u 1, ∀ t ∈ Icc (0 : ℝ) 1, G (s, t) = G₂ ((s - u) / (1 - u), t) := by
  classical
  refine ⟨fun p => if p.1 ≤ u then G₁ (p.1 / u, p.2) else G₂ ((p.1 - u) / (1 - u), p.2), ?_,
    fun s hs t => if_pos hs.2, fun s hs t ht => ?_⟩
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro ⟨s, t⟩ ⟨⟨-, ht⟩, hf⟩
      obtain rfl : s = u := frontier_le_subset_eq continuous_fst continuous_const hf
      simp only [div_self hu.1.ne', sub_self, zero_div]
      exact he t ht
    · refine h₁.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 / u, p.2)).continuousOn ?_
      rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hc⟩
      have : s ≤ u := closure_minimal (fun q hq => hq)
        (isClosed_le continuous_fst continuous_const) hc
      exact ⟨⟨div_nonneg hs.1 hu.1.le, (div_le_one hu.1).2 this⟩, ht⟩
    · refine h₂.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1 - u) / (1 - u), p.2)).continuousOn ?_
      rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hc⟩
      have : u ≤ s := closure_minimal (fun q hq => (not_le.1 hq).le)
        (isClosed_le continuous_const continuous_fst) hc
      exact ⟨⟨div_nonneg (sub_nonneg.2 this) (sub_nonneg.2 hu.2.le),
        (div_le_one (sub_pos.2 hu.2)).2 (by linarith [hs.2])⟩, ht⟩
  · rcases hs.1.lt_or_eq with h | rfl
    · exact if_neg (not_le.2 h)
    · simp only [le_refl, if_true, div_self hu.1.ne', sub_self, zero_div]
      exact he t ht

/-- The reversed paths of homotopic paths are homotopic. -/
theorem IsAvoidingHomotopic.reverse {A B : Set X} {γ γ' : ℝ → X}
    (h : IsAvoidingHomotopic A B γ γ') :
    IsAvoidingHomotopic A B (fun s => γ (1 - s)) fun s => γ' (1 - s) := by
  obtain ⟨G, hG, hs, ht, hA, hB⟩ := h
  have hflip : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - s ∈ Icc (0 : ℝ) 1 := fun {s} hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun p => G (1 - p.1, p.2),
    hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (1 - p.1, p.2)).continuousOn
      fun p hp => ⟨hflip hp.1, hp.2⟩, fun s hs' => hs _ (hflip hs'),
    fun t ht' => ?_, fun p hp => hA _ ⟨hflip hp.1, hp.2⟩,
    fun s hs' t ht' => hB _ ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ t ht'⟩
  simp only [sub_zero, sub_self]
  exact ⟨(ht t ht').2, (ht t ht').1⟩

end FloerAnalysis.BP

end
