/-
Solutions of a scalar equation next to the zeros of its speed.
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Solutions of a scalar equation and the zeros of its speed

A solution of `f' = F f` that meets a zero of a continuously differentiable `F` is constant, so
forwards it does not rise above a point where `F` is not positive.  Backwards it tends to a zero
from the side on which it moves away from it.

## Main results

* `Canon.eq_const_of_hasDerivAt_comp`
* `Canon.le_of_hasDerivAt_comp`, `Canon.mem_Icc_of_hasDerivAt_comp`
* `Canon.tendsto_atBot_of_hasDerivAt_comp`
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace Canon

variable {F f : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}

/-- A solution of `f' = F f` on an interval through a zero of `F` is constant. -/
theorem eq_const_of_hasDerivAt_comp (hF : ContDiff ℝ ∞ F) {x y : ℝ}
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (F (f t)) t) (ha : F a = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc x y)
    (h0 : f t₀ = a) : ∀ t ∈ Icc x y, f t = a := by
  have hfc : ContinuousOn f (Icc x y) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hfc).isBounded.subset_closedBall a
  obtain ⟨K, hK⟩ := (hF.contDiffOn.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    (by simp) (convex_closedBall a R) (isCompact_closedBall a R)
  have hmem : ∀ u ∈ Icc x y, f u ∈ closedBall a R := fun u hu => hR (mem_image_of_mem f hu)
  have hbound : ∀ u ∈ Icc x y, ‖F (f u)‖ ≤ K * ‖f u - a‖ := fun u hu => by
    have h := hK.norm_sub_le (hmem u hu) (h0 ▸ hmem t₀ ht₀)
    rwa [ha, sub_zero] at h
  have key : ∀ (g g' : ℝ → ℝ) (T : ℝ), 0 ≤ T → (∀ u ∈ Icc 0 T, HasDerivAt g (g' u) u) →
      g 0 = 0 → (∀ u ∈ Icc 0 T, ‖g' u‖ ≤ K * ‖g u‖) → g T = 0 := fun g g' T hT hg hg0 hb => by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := (K : ℝ)) (ε := 0)
      (f := g) (f' := g') (a := 0) (b := T)
      (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hg u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (by simp [hg0])
      (fun u hu => by simpa using hb u (Ico_subset_Icc_self hu)) T ⟨hT, le_rfl⟩
    simpa [gronwallBound] using h
  intro t ht
  rcases le_total t₀ t with hle | hle
  · have hu : ∀ u ∈ Icc 0 (t - t₀), t₀ + u ∈ Icc x y := fun u hu =>
      ⟨by linarith [hu.1, ht₀.1], by linarith [hu.2, ht.2]⟩
    have h := key (fun u => f (t₀ + u) - a) (fun u => F (f (t₀ + u))) (t - t₀) (sub_nonneg.2 hle)
      (fun u hm => by
        simpa using (((hf _ (hu u hm)).comp u ((hasDerivAt_id' u).const_add t₀)).sub_const a))
      (by simp [h0]) fun u hm => hbound _ (hu u hm)
    simpa [sub_eq_zero] using h
  · have hu : ∀ u ∈ Icc 0 (t₀ - t), t₀ - u ∈ Icc x y := fun u hu =>
      ⟨by linarith [hu.2, ht.1], by linarith [hu.1, ht₀.2]⟩
    have h := key (fun u => f (t₀ - u) - a) (fun u => -F (f (t₀ - u))) (t₀ - t) (sub_nonneg.2 hle)
      (fun u hm => by
        simpa using (((hf _ (hu u hm)).comp u ((hasDerivAt_id' u).const_sub t₀)).sub_const a))
      (by simp [h0]) fun u hm => by rw [norm_neg]; exact hbound _ (hu u hm)
    simpa [sub_eq_zero] using h

/-- Forwards a solution of `f' = F f` does not rise above a point where `F` is not positive. -/
theorem le_of_hasDerivAt_comp (hF : ContDiff ℝ ∞ F) {x y : ℝ}
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (F (f t)) t) (hb : F b ≤ 0) (h0 : f x ≤ b) :
    ∀ t ∈ Icc x y, f t ≤ b := by
  intro t ht
  have hfc : ContinuousOn f (Icc x y) := fun u hu => (hf u hu).continuousAt.continuousWithinAt
  rcases hb.lt_or_eq with hlt | heq
  · exact image_le_of_deriv_right_lt_deriv_boundary' hfc
      (fun u hu => (hf u (Ico_subset_Icc_self hu)).hasDerivWithinAt) h0 continuousOn_const
      (fun u _ => hasDerivWithinAt_const u _ b) (fun u _ hu => hu ▸ hlt) ht
  · by_contra! hgt
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ht.1
      (hfc.mono (Icc_subset_Icc le_rfl ht.2)) ⟨h0, hgt.le⟩
    exact hgt.ne'
      (eq_const_of_hasDerivAt_comp hF hf heq ⟨hu.1, hu.2.trans ht.2⟩ hfu t ht)

/-- Forwards a solution of `f' = F f` stays in an interval at whose ends `F` does not point
out. -/
theorem mem_Icc_of_hasDerivAt_comp (hF : ContDiff ℝ ∞ F) {x y : ℝ}
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (F (f t)) t) (ha : 0 ≤ F a) (hb : F b ≤ 0)
    (h0 : f x ∈ Icc a b) : ∀ t ∈ Icc x y, f t ∈ Icc a b := fun t ht => by
  refine ⟨neg_le_neg_iff.1 ?_, le_of_hasDerivAt_comp hF hf hb h0.2 t ht⟩
  exact le_of_hasDerivAt_comp (F := fun z => -F (-z)) (f := fun u => -f u) (b := -a)
    (hF.comp contDiff_neg).neg (fun u hu => by simpa using (hf u hu).fun_neg) (by simpa using ha)
    (neg_le_neg h0.1) t ht

/-- Backwards a solution of `f' = F f` tends to the zero `a` from a point on the right up to
which `F` is positive. -/
theorem tendsto_atBot_of_hasDerivAt_comp (hF : ContDiff ℝ ∞ F) {T : ℝ}
    (hf : ∀ t ≤ T, HasDerivAt f (F (f t)) t) (ha : F a = 0) (h0 : f T ∈ Ioc a b)
    (hpos : ∀ z ∈ Ioc a b, 0 < F z) : Tendsto f atBot (𝓝 a) := by
  have hmem : ∀ t ≤ T, f t ∈ Ioc a (f T) := fun t ht => by
    have hI : ∀ u ∈ Icc (-T) (-t), -u ≤ T := fun u hu => by linarith [hu.1]
    have hg : ∀ u ∈ Icc (-T) (-t), HasDerivAt (fun u => f (-u)) (-F (f (-u))) u := fun u hu => by
      exact ((hf _ (hI u hu)).comp u (hasDerivAt_neg u)).congr_deriv (by simp)
    have hle : f t ≤ f T := by
      simpa using le_of_hasDerivAt_comp hF.neg hg (b := f T) (neg_nonpos.2 (hpos _ h0).le)
        (by simp) (-t) ⟨by linarith, le_rfl⟩
    refine ⟨?_, hle⟩
    by_contra! hlt
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ht
      (fun v hv => (hf v hv.2).continuousAt.continuousWithinAt) ⟨hlt, h0.1.le⟩
    exact h0.1.ne' (eq_const_of_hasDerivAt_comp hF (fun v hv => hf v hv.2) ha hu hfu T ⟨ht, le_rfl⟩)
  have hmono : MonotoneOn f (Iic T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => F (f t)) (convex_Iic T)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (interior_subset (s := Iic T) ht)).hasDerivWithinAt) fun t ht => ?_
    have h := hmem t (interior_subset (s := Iic T) ht)
    exact (hpos _ ⟨h.1, h.2.trans h0.2⟩).le
  set g : ℝ → ℝ := fun t => f (min t T)
  have hgm : Monotone g := fun u v huv =>
    hmono (show min u T ≤ T from min_le_right _ _) (show min v T ≤ T from min_le_right _ _)
      (min_le_min_right T huv)
  have hgb : BddBelow (range g) :=
    ⟨a, forall_mem_range.2 fun t => (hmem _ (min_le_right _ _)).1.le⟩
  have hlim : Tendsto f atBot (𝓝 (⨅ t, g t)) := (tendsto_atBot_ciInf hgm hgb).congr'
    ((eventually_le_atBot T).mono fun t ht => by simp [g, ht])
  set L := ⨅ t, g t
  suffices L = a by rwa [this] at hlim
  by_contra hne
  have hge : a ≤ L := le_ciInf fun t => (hmem _ (min_le_right _ _)).1.le
  have hLT : L ≤ f T := (ciInf_le hgb T).trans (by simp [g])
  have hFL : 0 < F L := hpos L ⟨hge.lt_of_ne' hne, hLT.trans h0.2⟩
  have hd : Tendsto (fun t => f t - f (t - 1)) atBot (𝓝 0) := by
    simpa [sub_eq_add_neg] using
      hlim.sub (hlim.comp (tendsto_atBot_add_const_right _ (-1) tendsto_id))
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 ((hd.eventually_lt_const (half_pos hFL)).and
    (((hF.continuous.tendsto L).comp hlim).eventually_const_lt (half_lt_self hFL)))
  set t := min t₀ T
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f (fun u => F (f u)) (sub_one_lt t)
    (fun u hu => (hf u (hu.2.trans (min_le_right _ _))).continuousAt.continuousWithinAt)
    fun u hu => hf u (hu.2.le.trans (min_le_right _ _))
  have h1 := (ht₀ ξ (hξ.2.le.trans (min_le_left _ _))).2
  have h2 := (ht₀ t (min_le_left _ _)).1
  simp only [Function.comp_apply, sub_sub_cancel, div_one] at h1 hξe
  linarith

end Canon
