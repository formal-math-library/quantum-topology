import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Jets

/-!
# Constants on windows of valid points

Near a valid point a labelled function is, with a margin, nonzero, or increasing, or labelled
positively and decreasing or convex, or labelled negatively and decreasing or concave.  Over a
compact set of valid points of a family one margin and one length of windows serve for all, and
the jets over a compact range have a common bound.

## Main results

* `CobordismLow.DimensionTwo.exists_window_margin`: uniform margins on the windows.
* `CobordismLow.DimensionTwo.exists_jet_bound`: a common bound of the jets.
-/

open Set Filter Function Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismLow.DimensionTwo

variable {P : Type*} [TopologicalSpace P] {F U : ℝ × P → ℝ}

/-- The value and both derivatives of a family and its label have a common bound over a compact
range. -/
theorem exists_jet_bound [CompactSpace P] (hF : IsContDiffAlongFibres 2 F univ) (hU : Continuous U)
    (a b : ℝ) : ∃ B, ∀ (q : P), ∀ s ∈ Icc a b, |F (s, q)| ≤ B ∧
      |deriv (fun x ↦ F (x, q)) s| ≤ B ∧ |deriv (deriv fun x ↦ F (x, q)) s| ≤ B ∧
        |U (s, q)| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc a b ×ˢ (univ : Set P)) (continuous_jetMap hF hU).continuousOn
  refine ⟨B, fun q s hs ↦ ?_⟩
  simpa [jetMap, Prod.norm_def, Real.norm_eq_abs] using hB (s, q) ⟨hs, mem_univ q⟩

/-- Over a compact set of valid points there are a margin and a length such that, on each window
ending at such a point and no longer, the family keeps one of the four reasons of validity with
that margin, the label being read at the end of the window. -/
theorem exists_window_margin (hF : IsContDiffAlongFibres 2 F univ) (hU : Continuous U)
    {C : Set (ℝ × P)} (hC : IsCompact C)
    (hvalid : ∀ z ∈ C, IsValidAt (fun x ↦ F (x, z.2)) (fun x ↦ U (x, z.2)) z.1) :
    ∃ η > 0, ∃ δ₀ > 0, ∀ z ∈ C, ∀ δ ≤ δ₀,
      (∀ s ∈ Icc (z.1 - δ) z.1, η ≤ |F (s, z.2)|) ∨
      (∀ s ∈ Icc (z.1 - δ) z.1, η ≤ deriv (fun x ↦ F (x, z.2)) s) ∨
      (η ≤ U z ∧ ∀ s ∈ Icc (z.1 - δ) z.1, deriv (fun x ↦ F (x, z.2)) s ≤ -η ∨
        η ≤ deriv (deriv fun x ↦ F (x, z.2)) s) ∨
      (U z ≤ -η ∧ ∀ s ∈ Icc (z.1 - δ) z.1, deriv (fun x ↦ F (x, z.2)) s ≤ -η ∨
        deriv (deriv fun x ↦ F (x, z.2)) s ≤ -η) := by
  -- the four margins at a shift into the window
  let j : ℝ × ℝ × P → ℝ × ℝ × ℝ × ℝ := fun w ↦ jetMap F U (w.2.1 + w.1, w.2.2)
  have hj : Continuous j := (continuous_jetMap hF hU).comp (by fun_prop)
  let m₁ : ℝ × ℝ × P → ℝ := fun w ↦ |(j w).1|
  let m₂ : ℝ × ℝ × P → ℝ := fun w ↦ (j w).2.1
  let m₃ : ℝ × ℝ × P → ℝ := fun w ↦ min (U w.2) (max (-(j w).2.1) (j w).2.2.1)
  let m₄ : ℝ × ℝ × P → ℝ := fun w ↦ min (-U w.2) (max (-(j w).2.1) (-(j w).2.2.1))
  let m : ℝ × ℝ × P → ℝ × ℝ × ℝ × ℝ := fun w ↦ (m₁ w, m₂ w, m₃ w, m₄ w)
  have h₁ : Continuous m₁ := hj.fst.abs
  have h₂ : Continuous m₂ := hj.snd.fst
  have h₃ : Continuous m₃ := (hU.comp continuous_snd).min (hj.snd.fst.neg.max hj.snd.snd.fst)
  have h₄ : Continuous m₄ :=
    (hU.comp continuous_snd).neg.min (hj.snd.fst.neg.max hj.snd.snd.fst.neg)
  have hm : Continuous m := h₁.prodMk (h₂.prodMk (h₃.prodMk h₄))
  have hpos : ∀ z ∈ C,
      0 < max (max (m₁ (0, z)) (m₂ (0, z))) (max (m₃ (0, z)) (m₄ (0, z))) := by
    rintro ⟨c, q⟩ hz
    simp only [lt_max_iff, m₁, m₂, m₃, m₄, j, jetMap, add_zero, lt_min_iff, neg_pos, abs_pos]
    rcases hvalid (c, q) hz with h | h | ⟨h, h'⟩ | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · rcases h'.lt_or_gt with h' | h'
      · exact .inr (.inr ⟨h', .inl h⟩)
      · exact .inr (.inl ⟨h', .inl h⟩)
    · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inr (.inl ⟨h₁, .inr h₂⟩)
      · exact .inr (.inr ⟨h₁, .inr h₂⟩)
  obtain ⟨η₀, hη₀, hη⟩ : ∃ η₀ > 0, ∀ z ∈ C,
      η₀ ≤ max (max (m₁ (0, z)) (m₂ (0, z))) (max (m₃ (0, z)) (m₄ (0, z))) := by
    have hin : Continuous fun z : ℝ × P ↦ ((0 : ℝ), z) := Continuous.prodMk_right 0
    exact hC.exists_forall_le'
      (((h₁.comp hin).max (h₂.comp hin)).max ((h₃.comp hin).max (h₄.comp hin))).continuousOn
      hpos
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z ∈ C, dist (m (h, z)) (m (0, z)) < η₀ / 2 := by
    refine hC.eventually_forall_of_forall_eventually fun z _ ↦ ?_
    have hc : Continuous fun w : ℝ × ℝ × P ↦ dist (m w) (m (0, w.2)) :=
      hm.dist (hm.comp (continuous_const.prodMk continuous_snd))
    exact (hc.continuousAt (x := (0, z))).eventually_lt_const (by simpa using half_pos hη₀)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨η₀ / 2, half_pos hη₀, e / 2, half_pos he, fun z hz δ hδ ↦ ?_⟩
  have hs : ∀ s ∈ Icc (z.1 - δ) z.1, dist (m (s - z.1, z)) (m (0, z)) < η₀ / 2 := fun s hs ↦
    hball (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩) z hz
  have hj' : ∀ s, j (s - z.1, z) = jetMap F U (s, z.2) := fun s ↦ by simp [j]
  have h := hη z hz
  simp only [le_max_iff] at h
  rcases h with (h | h) | (h | h)
  · refine .inl fun s hs' ↦ ?_
    have := hs s hs'
    simp only [m, m₁, hj', Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at this
    change η₀ / 2 ≤ |(jetMap F U (s, z.2)).1|
    linarith [this.1.1]
  · refine .inr (.inl fun s hs' ↦ ?_)
    have := hs s hs'
    simp only [m, m₂, hj', Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at this
    change η₀ / 2 ≤ (jetMap F U (s, z.2)).2.1
    linarith [this.2.1.1]
  · refine .inr (.inr (.inl ⟨(half_le_self hη₀.le).trans (h.trans (min_le_left _ _)),
      fun s hs' ↦ ?_⟩))
    have := hs s hs'
    simp only [m, m₃, hj', Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at this
    have h' : η₀ / 2 ≤
        min (U z) (max (-(jetMap F U (s, z.2)).2.1) (jetMap F U (s, z.2)).2.2.1) := by
      linarith [this.2.2.1.1]
    rcases le_max_iff.1 (h'.trans (min_le_right _ _)) with h'' | h''
    · exact .inl (le_neg_of_le_neg h'')
    · exact .inr h''
  · refine .inr (.inr (.inr ⟨?_, fun s hs' ↦ ?_⟩))
    · linarith [h.trans (min_le_left (-U z) _)]
    have := hs s hs'
    simp only [m, m₄, hj', Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at this
    have h' : η₀ / 2 ≤
        min (-U z) (max (-(jetMap F U (s, z.2)).2.1) (-(jetMap F U (s, z.2)).2.2.1)) := by
      linarith [this.2.2.2.1]
    rcases le_max_iff.1 (h'.trans (min_le_right _ _)) with h'' | h''
    · exact .inl (le_neg_of_le_neg h'')
    · exact .inr (le_neg_of_le_neg h'')

end CobordismLow.DimensionTwo
