/-
The root of a family of functions that increase at their zeros.
-/
import Canon.Lemmas.Analysis.MonotoneRoot
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Roots crossed upwards

A function on an interval that is negative at the left end, positive at the right end and has
positive derivative at each of its zeros has one zero.  In a smooth family of such functions the
zero is a smooth function of the parameter.

## Main results

* `MonotoneRoot.exists_contDiff_root`
-/

open Set Filter
open scoped ContDiff Topology

namespace MonotoneRoot

/-- A function that is nonnegative at the left end of an interval and increases at its zeros is
nonnegative on the interval. -/
theorem nonneg_of_deriv_pos {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hd : ∀ t ∈ Icc a b, f t = 0 → 0 < f' t) (ha : 0 ≤ f a) : ∀ t ∈ Icc a b, 0 ≤ f t := by
  intro t ht
  have h := image_le_of_deriv_right_lt_deriv_boundary (f := fun t => -f t) (f' := fun t => -f' t)
    (B := fun _ => 0) (B' := fun _ => 0)
    (fun t ht => (hf t ht).neg.continuousAt.continuousWithinAt)
    (fun t ht => (hf t ⟨ht.1, ht.2.le⟩).neg.hasDerivWithinAt) (neg_nonpos.2 ha)
    (fun t => hasDerivAt_const t 0)
    (fun t ht h0 => neg_neg_iff_pos.2 (hd t ⟨ht.1, ht.2.le⟩ (neg_eq_zero.1 h0))) ht
  exact neg_nonpos.1 h

/-- Just before a zero with positive derivative a function is negative. -/
theorem exists_neg_of_deriv_pos {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) (hd : 0 < d)
    (h0 : f t = 0) {c : ℝ} (hc : c < t) : ∃ s ∈ Ioo c t, f s < 0 := by
  have h : ∀ᶠ s in 𝓝[≠] t, 0 < slope f t s :=
    (hasDerivAt_iff_tendsto_slope.1 hf).eventually (Ioi_mem_nhds hd)
  have h' : ∀ᶠ s in 𝓝[<] t, 0 < slope f t s ∧ s ∈ Ioo c t :=
    (h.filter_mono (nhdsWithin_mono t fun s hs => ne_of_lt hs)).and (Ioo_mem_nhdsLT hc)
  obtain ⟨s, hs, hs'⟩ := h'.exists
  refine ⟨s, hs', ?_⟩
  rw [slope_def_field, h0, sub_zero] at hs
  by_contra hn
  exact hs.not_ge (div_nonpos_of_nonneg_of_nonpos (not_lt.1 hn) (sub_nonpos.2 hs'.2.le))

/-- A function that increases at its zeros is negative before a zero and positive after it. -/
theorem neg_iff_and_pos_iff {f f' : ℝ → ℝ} {a b z : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hd : ∀ t ∈ Icc a b, f t = 0 → 0 < f' t)
    (hz : z ∈ Icc a b) (h0 : f z = 0) {t : ℝ} (ht : t ∈ Icc a b) :
    (f t < 0 ↔ t < z) ∧ (0 < f t ↔ z < t) := by
  have h1 : t < z → f t < 0 := fun htz => by
    by_contra hn
    obtain ⟨s, hs, hs0⟩ := exists_neg_of_deriv_pos (hf z hz) (hd z hz h0) h0 htz
    have hsub : ∀ r ∈ Icc t b, r ∈ Icc a b := fun r hr => ⟨ht.1.trans hr.1, hr.2⟩
    exact absurd (nonneg_of_deriv_pos (fun r hr => hf r (hsub r hr))
      (fun r hr => hd r (hsub r hr)) (not_lt.1 hn) s ⟨hs.1.le, hs.2.le.trans hz.2⟩) (not_le.2 hs0)
  have h2 : z < t → 0 < f t := fun hzt => by
    have hsub : ∀ r ∈ Icc z b, r ∈ Icc a b := fun r hr => ⟨hz.1.trans hr.1, hr.2⟩
    have hnn := nonneg_of_deriv_pos (fun r hr => hf r (hsub r hr))
      (fun r hr => hd r (hsub r hr)) h0.ge
    refine lt_of_le_of_ne (hnn t ⟨hzt.le, ht.2⟩) fun e => ?_
    obtain ⟨s, hs, hs0⟩ := exists_neg_of_deriv_pos (hf t ht) (hd t ht e.symm) e.symm hzt
    exact absurd (hnn s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (not_le.2 hs0)
  rcases lt_trichotomy t z with h | rfl | h
  · exact ⟨iff_of_true (h1 h) h, iff_of_false (h1 h).le.not_gt h.le.not_gt⟩
  · exact ⟨iff_of_false (by rw [h0]; exact lt_irrefl _) (lt_irrefl _),
      iff_of_false (by rw [h0]; exact lt_irrefl _) (lt_irrefl _)⟩
  · exact ⟨iff_of_false (h2 h).le.not_gt h.le.not_gt, iff_of_true (h2 h) h⟩

/-- **The zero of a smooth family of functions that increase at their zeros** is a smooth function
of the parameter. -/
theorem exists_contDiff_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℝ} (hab : a ≤ b) {f : E × ℝ → ℝ}
    (hf : ∀ p, ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ f (p, t))
    (ha : ∀ p, f (p, a) < 0) (hb : ∀ p, 0 < f (p, b))
    (hd : ∀ p, ∀ t ∈ Icc a b, f (p, t) = 0 → 0 < fderiv ℝ f (p, t) (0, 1)) :
    ∃ τ : E → ℝ, ContDiff ℝ ∞ τ ∧ ∀ p, τ p ∈ Ioo a b ∧
      ∀ t ∈ Icc a b, (f (p, t) < 0 ↔ t < τ p) ∧ (0 < f (p, t) ↔ τ p < t) := by
  have hder : ∀ p, ∀ t ∈ Icc a b, HasDerivAt (fun t => f (p, t)) (fderiv ℝ f (p, t) (0, 1)) t :=
    fun p t ht => ((hf p t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t p).prodMk (hasDerivAt_id t))
  have hex : ∀ p, ∃ t ∈ Ioo a b, f (p, t) = 0 := fun p =>
    intermediate_value_Ioo hab (fun t ht => (hder p t ht).continuousAt.continuousWithinAt)
      ⟨ha p, hb p⟩
  choose τ hτ hτ0 using hex
  have hsign : ∀ p, ∀ t ∈ Icc a b, (f (p, t) < 0 ↔ t < τ p) ∧ (0 < f (p, t) ↔ τ p < t) :=
    fun p t ht => neg_iff_and_pos_iff (hder p) (hd p) (Ioo_subset_Icc_self (hτ p)) (hτ0 p) ht
  refine ⟨τ, contDiff_iff_contDiffAt.2 fun p => ?_, fun p => ⟨hτ p, hsign p⟩⟩
  have hc : ∀ t ∈ Icc a b, ContinuousAt (fun q => f (q, t)) p := fun t ht =>
    (hf p t ht).continuousAt.comp (f := fun q => (q, t)) (continuousAt_id.prodMk continuousAt_const)
  have hτc : ContinuousAt τ p := by
    refine tendsto_order.2 ⟨fun c hc' => ?_, fun c hc' => ?_⟩
    · have hm : max a c < τ p := max_lt (hτ p).1 hc'
      have hmI : max a c ∈ Icc a b := ⟨le_max_left _ _, hm.le.trans (hτ p).2.le⟩
      filter_upwards [(hc _ hmI).eventually (Iio_mem_nhds ((hsign p _ hmI).1.2 hm))] with q hq
      exact (le_max_right a c).trans_lt ((hsign q _ hmI).1.1 hq)
    · have hm : τ p < min b c := lt_min (hτ p).2 hc'
      have hmI : min b c ∈ Icc a b := ⟨(hτ p).1.le.trans hm.le, min_le_left _ _⟩
      filter_upwards [(hc _ hmI).eventually (Ioi_mem_nhds ((hsign p _ hmI).2.2 hm))] with q hq
      exact ((hsign q _ hmI).2.1 hq).trans_le (min_le_right b c)
  have hI := Ioo_subset_Icc_self (hτ p)
  exact contDiffAt_of_root (hf p _ hI) (hd p _ hI (hτ0 p)).ne' hτc (Eventually.of_forall hτ0)

end MonotoneRoot
