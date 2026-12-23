/-
The times at which a trajectory near a broken pair follows its two pieces.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Neighbourhood
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The times of a broken pair

A trajectory which is uniformly close to the splice of two non-constant pieces determines the two
times of the splice up to a small error, and conversely small changes of the times change the
splice little, uniformly on the strip.

## Main results

* `FloerAnalysis.GLUB.eq_zero_of_eq_translate`: a non-constant piece is no translate of itself.
* `FloerAnalysis.GLUB.exists_times_close`: the times of nearby splices are close.
* `FloerAnalysis.GLUB.exists_forall_dist_shift_le`: pieces are uniformly continuous in `t`.
* `FloerAnalysis.GLUB.exists_dist_splice_le`: close times give close splices.
* `FloerAnalysis.GLUB.exists_isNearBroken_of_shift`: the neighbourhoods of a pair do not depend on
  which translates of the pieces represent it.
-/

open Set Filter Topology

namespace FloerAnalysis.GLUB

variable {σ X : Type*} [MetricSpace X]

/-- The map `u` is within `ε` of the splice of `f₁` and `f₂` at the times `a` and `b`, which are
more than `1/ε` apart. -/
def IsSplicedAt (f₁ f₂ : σ → ℝ → X) (ε a b : ℝ) (u : σ → ℝ → X) : Prop :=
  ε⁻¹ < b - a ∧ ∀ s t, dist (u s t) (splice f₁ f₂ a b s t) ≤ ε

namespace IsSplicedAt

variable {f₁ f₂ u : σ → ℝ → X} {ε ε' a b : ℝ}

/-- A smaller error allows a larger one. -/
theorem mono (h : IsSplicedAt f₁ f₂ ε a b u) (hε : 0 < ε) (hle : ε ≤ ε') :
    IsSplicedAt f₁ f₂ ε' a b u :=
  ⟨(inv_anti₀ hε hle).trans_lt h.1, fun s t => (h.2 s t).trans hle⟩

/-- Translating the map translates the times. -/
theorem shift (h : IsSplicedAt f₁ f₂ ε a b u) (c : ℝ) :
    IsSplicedAt f₁ f₂ ε (a - c) (b - c) fun s t => u s (t + c) := by
  refine ⟨by linarith [h.1], fun s t => ?_⟩
  rw [splice_sub]
  exact h.2 s (t + c)

/-- A spliced map is near the broken pair. -/
theorem isNearBroken (h : IsSplicedAt f₁ f₂ ε a b u) (hε : 0 < ε) (hlt : ε < ε') :
    IsNearBroken f₁ f₂ ε' u :=
  ⟨a, b, ε, hlt, (inv_anti₀ hε hlt.le).trans_lt h.1, h.2⟩

end IsSplicedAt

/-- A map near a broken pair is within `ε` of one of its splices. -/
theorem IsNearBroken.exists_isSplicedAt {f₁ f₂ u : σ → ℝ → X} {ε : ℝ}
    (h : IsNearBroken f₁ f₂ ε u) : ∃ a b, IsSplicedAt f₁ f₂ ε a b u :=
  let ⟨a, b, _, hδ, hab, hd⟩ := h
  ⟨a, b, hab, fun s t => (hd s t).trans hδ.le⟩

/-- A map with incoming limit `x` which is somewhere different from `x` is invariant under no
translation but the trivial one. -/
theorem eq_zero_of_eq_translate {f : σ → ℝ → X} {x : X}
    (hf : ∀ η > 0, ∃ R : ℝ, ∀ s, ∀ t ≤ R, dist (f s t) x < η) (hne : ∃ s t, f s t ≠ x)
    {τ : ℝ} (h : ∀ s t, f s t = f s (t - τ)) : τ = 0 := by
  obtain ⟨s₀, t₀, hne⟩ := hne
  by_contra hτ
  wlog hpos : 0 < τ generalizing τ
  · refine this (τ := -τ) (fun s t => ?_) (neg_ne_zero.2 hτ)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hτ))
    simpa using (h s (t + τ)).symm
  have hn : ∀ n : ℕ, f s₀ t₀ = f s₀ (t₀ - n * τ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, h s₀ (t₀ - n * τ)]
      push_cast
      ring_nf
  obtain ⟨R, hR⟩ := hf _ (dist_pos.2 hne)
  obtain ⟨n, hn'⟩ := exists_nat_gt ((t₀ - R) / τ)
  rw [div_lt_iff₀ hpos] at hn'
  exact absurd (hR s₀ (t₀ - n * τ) (by linarith)) (by rw [← hn n]; exact lt_irrefl _)

/-- On long windows the time at which a map follows a non-constant piece is determined up to a
small error. -/
theorem exists_window_time_close {f : σ → ℝ → X} {x : X}
    (hf : ∀ η > 0, ∃ R : ℝ, ∀ s, ∀ t ≤ R, dist (f s t) x < η) (hne : ∃ s t, f s t ≠ x)
    (hcont : ∀ s, Continuous (f s)) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ ε', 0 < ε' → ε' ≤ ε → ∀ (u : σ → ℝ → X) (a g a' g' : ℝ), ε'⁻¹ < g → ε'⁻¹ < g' →
      (∀ s t, t < g / 2 → dist (u s (a + t)) (f s t) ≤ ε') →
      (∀ s t, t < g' / 2 → dist (u s (a' + t)) (f s t) ≤ ε') → |a' - a| ≤ η := by
  by_contra hno
  push Not at hno
  choose ε hε hεle u a g a' g' hg hg' h h' hfar using fun n : ℕ =>
    hno (1 / (n + 1)) (by positivity)
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun n => (hε n).le) hεle tendsto_one_div_add_atTop_nhds_zero_nat
  have hinv : Tendsto (fun n => (ε n)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.2 ⟨hε0, .of_forall hε⟩).inv_tendsto_nhdsGT_zero
  obtain ⟨τ, k, -, hτ, heq⟩ := exists_eq_translate hf hf hne hne hcont
    ((tendsto_atTop_mono (fun n => (hg n).le) hinv).atTop_div_const two_pos)
    ((tendsto_atTop_mono (fun n => (hg' n).le) hinv).atTop_div_const two_pos) hε0 h h'
  obtain rfl := eq_zero_of_eq_translate hf hne heq
  obtain ⟨n, hn⟩ := ((tendsto_zero_iff_abs_tendsto_zero _).1 hτ |>.eventually_lt_const hη).exists
  exact absurd hn (not_lt.2 (hfar (k n)).le)

/-- **The times are determined.**  Two splices of a pair of non-constant pieces which are both
close to one map have close times. -/
theorem exists_times_close {f₁ f₂ : σ → ℝ → X} {x y z : X} (h₁ : HasLimits f₁ x y)
    (h₂ : HasLimits f₂ y z) (hne₁ : ∃ s t, f₁ s t ≠ x) (hne₂ : ∃ s t, f₂ s t ≠ z)
    (hc₁ : ∀ s, Continuous (f₁ s)) (hc₂ : ∀ s, Continuous (f₂ s)) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ ε', 0 < ε' → ε' ≤ ε → ∀ (u : σ → ℝ → X) (a b a' b' : ℝ),
      IsSplicedAt f₁ f₂ ε' a b u → IsSplicedAt f₁ f₂ ε' a' b' u →
        |a' - a| ≤ η ∧ |b' - b| ≤ η := by
  obtain ⟨ε₁, hε₁, H₁⟩ := exists_window_time_close h₁.atBot hne₁ hc₁ hη
  obtain ⟨ε₂, hε₂, H₂⟩ := exists_window_time_close (f := fun s t => f₂ s (-t)) (x := z)
    (fun r hr => by
      obtain ⟨R, hR⟩ := h₂.atTop r hr
      exact ⟨-R, fun s t ht => hR s (-t) (by linarith)⟩)
    (hne₂.imp fun s ⟨t, ht⟩ => ⟨-t, by simpa using ht⟩)
    (fun s => (hc₂ s).comp continuous_neg) hη
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle u a b a' b' h h' => ⟨?_, ?_⟩⟩
  · refine H₁ ε hε (hle.trans (min_le_left _ _)) u a _ a' _ h.1 h'.1 (fun s t ht => ?_)
      fun s t ht => ?_
    · exact splice_add_left f₁ f₂ ht s ▸ h.2 s (a + t)
    · exact splice_add_left f₁ f₂ ht s ▸ h'.2 s (a' + t)
  · have := H₂ ε hε (hle.trans (min_le_right _ _)) (fun s t => u s (-t)) (-b) _ (-b') _ h.1 h'.1
      (fun s t ht => by
        show dist (u s (-(-b + t))) (f₂ s (-t)) ≤ ε
        rw [← splice_add_right f₁ f₂ (neg_lt_neg ht) s, neg_add_rev, neg_neg, add_comm]
        exact h.2 s _)
      (fun s t ht => by
        show dist (u s (-(-b' + t))) (f₂ s (-t)) ≤ ε
        rw [← splice_add_right f₁ f₂ (neg_lt_neg ht) s, neg_add_rev, neg_neg, add_comm]
        exact h'.2 s _)
    rwa [show -b' - -b = -(b' - b) by ring, abs_neg] at this

/-- A continuous piece with uniform limits is uniformly continuous in `t`, uniformly in `s`. -/
theorem exists_forall_dist_shift_le [TopologicalSpace σ] [CompactSpace σ] {f : σ → ℝ → X}
    {x y : X} (h : HasLimits f x y) (hf : Continuous fun p : σ × ℝ => f p.1 p.2) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ s t t', |t - t'| ≤ η → dist (f s t) (f s t') ≤ ε := by
  obtain ⟨R, hR⟩ := h.atBot (ε / 2) (half_pos hε)
  obtain ⟨R', hR'⟩ := h.atTop (ε / 2) (half_pos hε)
  have hnhds : ∀ t₀ ∈ Icc (R - 1) (R' + 1), ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, t₀),
      ∀ s ∈ (univ : Set σ), dist (f s p.1) (f s p.2) ≤ ε := by
    intro t₀ _
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Continuous fun z : (ℝ × ℝ) × σ => dist (f z.2 z.1.1) (f z.2 z.1.2) :=
      (hf.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).dist
        (hf.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    exact (hc.continuousAt (x := ((t₀, t₀), s))).eventually
      (Iic_mem_nhds (by simpa using hε))
  -- a neighbourhood of the compact diagonal
  set D : Set (ℝ × ℝ) := (fun t => (t, t)) '' Icc (R - 1) (R' + 1)
  have hD : IsCompact D := isCompact_Icc.image (continuous_id.prodMk continuous_id)
  obtain ⟨η, hη, hsub⟩ := hD.exists_cthickening_subset_open isOpen_interior
    (t := interior {p : ℝ × ℝ | ∀ s ∈ (univ : Set σ), dist (f s p.1) (f s p.2) ≤ ε}) (by
      rintro _ ⟨t, ht, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (hnhds t ht))
  refine ⟨min η 1, lt_min hη one_pos, fun s t t' htt' => ?_⟩
  have h1 : |t - t'| ≤ 1 := htt'.trans (min_le_right _ _)
  by_cases ht : t ∈ Icc (R - 1) (R' + 1)
  · refine interior_subset (hsub (a := (t, t')) ?_) s (mem_univ s)
    refine Metric.mem_cthickening_of_dist_le (t, t') (t, t) η D ⟨t, ht, rfl⟩ ?_
    simpa [Prod.dist_eq, Real.dist_eq, abs_sub_comm, hη.le] using htt'.trans (min_le_left _ _)
  · obtain ⟨p, hp, hp'⟩ : ∃ p, dist (f s t) p < ε / 2 ∧ dist (f s t') p < ε / 2 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      obtain ⟨hl, hu⟩ := abs_le.1 h1
      rcases ht with ht | ht
      · exact ⟨x, hR s t (by linarith), hR s t' (by linarith)⟩
      · exact ⟨y, hR' s t (by linarith), hR' s t' (by linarith)⟩
    linarith [dist_triangle_right (f s t) (f s t') p]

/-- **Close times give close splices.** -/
theorem exists_dist_splice_le [TopologicalSpace σ] [CompactSpace σ] {f₁ f₂ : σ → ℝ → X}
    {x y z : X} (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z)
    (hc₁ : Continuous fun p : σ × ℝ => f₁ p.1 p.2)
    (hc₂ : Continuous fun p : σ × ℝ => f₂ p.1 p.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ G : ℝ, ∀ a b a' b', G < b - a → |a' - a| ≤ η → |b' - b| ≤ η →
      ∀ s t, dist (splice f₁ f₂ a b s t) (splice f₁ f₂ a' b' s t) ≤ ε := by
  obtain ⟨η₁, hη₁, H₁⟩ := exists_forall_dist_shift_le h₁ hc₁ hε
  obtain ⟨η₂, hη₂, H₂⟩ := exists_forall_dist_shift_le h₂ hc₂ hε
  obtain ⟨R₁, hR₁⟩ := h₁.atTop (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂⟩ := h₂.atBot (ε / 2) (half_pos hε)
  refine ⟨min (min η₁ η₂) 1, by positivity, 2 * (|R₁| + |R₂| + 2), fun a b a' b' hG ha hb s t => ?_⟩
  have ha₁ : |a' - a| ≤ η₁ := ha.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hb₂ : |b' - b| ≤ η₂ := hb.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha' := abs_le.1 (ha.trans (min_le_right _ _))
  have hb' := abs_le.1 (hb.trans (min_le_right _ _))
  have hR₁' := le_abs_self R₁
  have hR₁'' := abs_nonneg R₁
  have hR₂' := neg_abs_le R₂
  have hR₂'' := abs_nonneg R₂
  simp only [splice]
  split_ifs with hl hl' hl'
  · exact H₁ s _ _ (by rwa [show t - a - (t - a') = a' - a by ring])
  · have e1 := hR₁ s (t - a) (by linarith [not_le.1 hl'])
    have e2 := hR₂ s (t - b') (by linarith)
    linarith [dist_triangle_right (f₁ s (t - a)) (f₂ s (t - b')) y]
  · have e1 := hR₁ s (t - a') (by linarith [not_le.1 hl])
    have e2 := hR₂ s (t - b) (by linarith)
    linarith [dist_triangle_right (f₂ s (t - b)) (f₁ s (t - a')) y]
  · exact H₂ s _ _ (by rwa [show t - b - (t - b') = b' - b by ring])

/-- **Any translates of the pieces give the same neighbourhoods.**  A map near enough to the pair
of translates of `f₁` and `f₂` is near the pair `(f₁, f₂)`. -/
theorem exists_isNearBroken_of_shift {f₁ f₂ : σ → ℝ → X} {x y z : X} (h₁ : HasLimits f₁ x y)
    (h₂ : HasLimits f₂ y z) (r₁ r₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ∀ u, IsNearBroken (fun s t => f₁ s (t + r₁)) (fun s t => f₂ s (t + r₂)) ε' u →
      IsNearBroken f₁ f₂ ε u := by
  obtain ⟨R₁, hR₁⟩ := h₁.atTop (ε / 8) (by positivity)
  obtain ⟨R₂, hR₂⟩ := h₂.atBot (ε / 8) (by positivity)
  set G : ℝ := ε⁻¹ + 4 * (|r₁| + |r₂|) + 2 * (|R₁| + |R₂|)
  have hG : 0 < G := by positivity
  refine ⟨min (ε / 4) G⁻¹, by positivity, ?_⟩
  rintro u ⟨a, b, δ, hδ, hab, hd⟩
  have hGab : G < b - a := by
    refine lt_of_le_of_lt ?_ hab
    rw [le_inv_comm₀ hG (by positivity)]
    exact min_le_right _ _
  have hδ4 : δ ≤ ε / 4 := hδ.le.trans (min_le_left _ _)
  have h1 := le_abs_self r₁
  have h2 := neg_abs_le r₁
  have h3 := le_abs_self r₂
  have h4 := neg_abs_le r₂
  have h5 := le_abs_self R₁
  have h6 := neg_abs_le R₂
  have h7 := inv_pos.2 hε
  have h8 := abs_nonneg R₁
  have h9 := abs_nonneg R₂
  have hab' : ε⁻¹ < (b - r₂) - (a - r₁) := by
    simp only [G] at hGab
    linarith
  refine ⟨a - r₁, b - r₂, δ + ε / 4, by linarith, hab', fun s t => ?_⟩
  have key : ∀ (p q : X), dist p y < ε / 8 → dist q y < ε / 8 → dist p q ≤ ε / 4 := fun p q hp hq =>
    (dist_triangle_right p q y).trans (by linarith)
  have hcmp : dist (splice (fun s t => f₁ s (t + r₁)) (fun s t => f₂ s (t + r₂)) a b s t)
      (splice f₁ f₂ (a - r₁) (b - r₂) s t) ≤ ε / 4 := by
    simp only [G] at hGab
    simp only [splice]
    split_ifs with hl hl' hl'
    · rw [show t - a + r₁ = t - (a - r₁) by ring, dist_self]
      positivity
    · exact key _ _ (hR₁ s _ (by linarith [not_le.1 hl'])) (hR₂ s _ (by linarith))
    · rw [dist_comm]
      exact key _ _ (hR₁ s _ (by linarith [not_le.1 hl])) (hR₂ s _ (by linarith))
    · rw [show t - b + r₂ = t - (b - r₂) by ring, dist_self]
      positivity
  exact (dist_triangle _ _ _).trans (add_le_add (hd s t) hcmp)

end FloerAnalysis.GLUB
