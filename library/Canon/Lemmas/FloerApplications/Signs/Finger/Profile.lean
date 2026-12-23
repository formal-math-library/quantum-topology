/-
A function with a non-degenerate double zero against small multiples of a function of fixed sign.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# A tangency and small multiples

Let `q` have a non-degenerate double zero at `u₀` and let the sign of `h` there be the one of the
second derivative of `q`.  Near `u₀`, for small negative `c` the equation `q = c h` has no
solution and for small positive `c` it has exactly two simple ones, one on each side.

## Main results

* `FarFloer.Signs.exists_zeros_of_double_zero`: the solutions.
-/

open Set Filter Topology
open scoped ContDiff

namespace FarFloer.Signs

/-- A strictly convex function on an interval, negative at an inner point and positive at the
ends, has exactly two zeros, with non-zero derivatives. -/
theorem exists_two_zeros_of_deriv2_pos {f : ℝ → ℝ} {l m r : ℝ} (hlm : l < m) (hmr : m < r)
    (hf : ∀ x ∈ Icc l r, ContDiffAt ℝ 2 f x) (hf₂ : ∀ x ∈ Icc l r, 0 < deriv (deriv f) x)
    (hm : f m < 0) (hl : 0 < f l) (hr : 0 < f r) :
    ∃ a ∈ Ioo l m, ∃ b ∈ Ioo m r, (∀ x ∈ Icc l r, f x = 0 ↔ x = a ∨ x = b) ∧
      deriv f a ≠ 0 ∧ deriv f b ≠ 0 := by
  have hd : ∀ x ∈ Icc l r, DifferentiableAt ℝ f x := fun x hx =>
    (hf x hx).differentiableAt (by simp)
  have hc : ContinuousOn f (Icc l r) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hconv : StrictConvexOn ℝ (Icc l r) f :=
    strictConvexOn_of_deriv2_pos' (convex_Icc l r) hc fun x hx => by simpa using hf₂ x hx
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Ioo' hlm.le (hc.mono (Icc_subset_Icc le_rfl hmr.le))
    ⟨hm, hl⟩
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Ioo hmr.le (hc.mono (Icc_subset_Icc hlm.le le_rfl))
    ⟨hm, hr⟩
  have ha' : a ∈ Icc l r := ⟨ha.1.le, by linarith [ha.2]⟩
  have hb' : b ∈ Icc l r := ⟨by linarith [hb.1], hb.2.le⟩
  have hmem : m ∈ Icc l r := ⟨hlm.le, hmr.le⟩
  -- a zero between two zeros is impossible
  have hthree : ∀ x y z, x ∈ Icc l r → z ∈ Icc l r → x < y → y < z → f x = 0 → f z = 0 →
      f y ≠ 0 := by
    intro x y z hx hz hxy hyz hfx hfz hfy
    have h := hconv.lt_on_openSegment hx hz (by linarith : x ≠ z)
      (z := y) (by rw [openSegment_eq_Ioo (by linarith : x < z)]; exact ⟨hxy, hyz⟩)
    rw [hfx, hfy, hfz, max_self] at h
    exact lt_irrefl _ h
  refine ⟨a, ha, b, hb, fun x hx => ⟨fun hfx => ?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · by_contra! hne
    obtain ⟨hxa, hxb⟩ := hne
    have hab : a < b := by linarith [ha.2, hb.1]
    rcases lt_or_gt_of_ne hxa with h | h
    · exact hthree x a b hx hb' h hab hfx hfb hfa
    rcases lt_or_gt_of_ne hxb with h' | h'
    · exact hthree a x b ha' hb' h h' hfa hfb hfx
    · exact hthree a b x ha' hx hab h' hfa hfx hfb
  · rintro (rfl | rfl) <;> assumption
  · have := hconv.deriv_lt_slope ha' hmem ha.2 (hd a ha')
    rw [h, slope_def_field, hfa, sub_zero] at this
    exact absurd this (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hm.le (by linarith [ha.2])))
  · have := hconv.slope_lt_deriv hmem hb' hb.1 (hd b hb')
    rw [h, slope_def_field, hfb, zero_sub] at this
    exact absurd this (not_lt.2 (div_nonneg (by linarith) (by linarith [hb.1])))

/-- A function with positive second derivative on an interval has only one double zero. -/
theorem pos_of_double_zero {f : ℝ → ℝ} {l r u₀ : ℝ} (hu : u₀ ∈ Ioo l r)
    (hf : ∀ x ∈ Icc l r, ContDiffAt ℝ 2 f x) (hf₂ : ∀ x ∈ Icc l r, 0 < deriv (deriv f) x)
    (h₀ : f u₀ = 0) (h₁ : deriv f u₀ = 0) {x : ℝ} (hx : x ∈ Icc l r) (hne : x ≠ u₀) :
    0 < f x := by
  have hd : ∀ x ∈ Icc l r, DifferentiableAt ℝ f x := fun x hx =>
    (hf x hx).differentiableAt (by simp)
  have hconv : StrictConvexOn ℝ (Icc l r) f :=
    strictConvexOn_of_deriv2_pos' (convex_Icc l r)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt) fun x hx => by simpa using hf₂ x hx
  have hu' := Ioo_subset_Icc_self hu
  rcases lt_or_gt_of_ne hne with h | h
  · have := hconv.slope_lt_deriv hx hu' h (hd u₀ hu')
    rw [h₁, slope_def_field, h₀, zero_sub] at this
    by_contra hle
    exact absurd this (not_lt.2 (div_nonneg (by linarith [not_lt.1 hle]) (by linarith)))
  · have := hconv.deriv_lt_slope hu' hx h (hd u₀ hu')
    rw [h₁, slope_def_field, h₀, sub_zero] at this
    rcases (div_pos_iff).1 this with ⟨h', -⟩ | ⟨-, h'⟩
    · exact h'
    · linarith

/-- **A double zero against small multiples.**  In every small interval about the double zero,
the equation `q = c h` has for small negative `c` no solution and for small positive `c` two
simple ones, one on each side. -/
theorem exists_zeros_of_double_zero {q h : ℝ → ℝ} {u₀ ρ : ℝ} (hρ : 0 < ρ)
    (hq : ContDiffOn ℝ 2 q (Icc (u₀ - ρ) (u₀ + ρ))) (h₀ : q u₀ = 0) (h₁ : deriv q u₀ = 0)
    (hh : ContDiff ℝ 2 h) (hpos : 0 < deriv (deriv q) u₀ * h u₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₁ ∈ Ioc 0 δ, ρ₁ < ρ ∧ (∀ u ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁), u ≠ u₀ → q u ≠ 0) ∧
      ∀ᶠ c in 𝓝 (0 : ℝ),
      (c < 0 → ∀ u ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁), q u ≠ c * h u) ∧
      (0 < c → ∃ a ∈ Ioo (u₀ - ρ₁) u₀, ∃ b ∈ Ioo u₀ (u₀ + ρ₁),
        (∀ u ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁), q u = c * h u ↔ u = a ∨ u = b) ∧
        deriv q a ≠ c * deriv h a ∧ deriv q b ≠ c * deriv h b) := by
  -- normalise the sign
  set s : ℝ := if 0 < h u₀ then 1 else -1 with hs
  have hh₀ : h u₀ ≠ 0 := fun e => by simp [e] at hpos
  have hs₁ : s = 1 ∨ s = -1 := by by_cases e : 0 < h u₀ <;> simp [hs, e]
  have hs₀ : 0 < s * h u₀ := by
    by_cases e : 0 < h u₀
    · simp [hs, e]
    · simp [hs, e, lt_of_le_of_ne (not_lt.1 e) hh₀]
  have hsq : 0 < s * deriv (deriv q) u₀ := by
    by_contra hle
    have h1 : (s * deriv (deriv q) u₀) * (s * h u₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hs₀.le
    rcases hs₁ with e | e <;> rw [e] at h1 <;> linarith
  have hI : IsOpen (Ioo (u₀ - ρ) (u₀ + ρ)) := isOpen_Ioo
  have hu₀ : u₀ ∈ Ioo (u₀ - ρ) (u₀ + ρ) := ⟨by linarith, by linarith⟩
  have hq' : ∀ x ∈ Ioo (u₀ - ρ) (u₀ + ρ), ContDiffAt ℝ 2 q x := fun x hx =>
    hq.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hc₂ : ∀ {f : ℝ → ℝ}, (∀ x ∈ Ioo (u₀ - ρ) (u₀ + ρ), ContDiffAt ℝ 2 f x) →
      ContinuousOn (deriv (deriv f)) (Ioo (u₀ - ρ) (u₀ + ρ)) := fun {f} hf =>
    ((show ContDiffOn ℝ 2 f (Ioo (u₀ - ρ) (u₀ + ρ)) from fun x hx => (hf x hx).contDiffWithinAt)
      |>.deriv_of_isOpen hI (m := 1) le_rfl).continuousOn_deriv_of_isOpen hI le_rfl
  have hh₂ : Continuous (deriv (deriv h)) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hh).2.2.continuous_deriv le_rfl
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1
    ((((continuousAt_const.mul ((hc₂ hq').continuousAt (hI.mem_nhds hu₀))).eventually
      (eventually_gt_nhds hsq)).and ((continuousAt_const.mul hh.continuous.continuousAt).eventually
      (eventually_gt_nhds hs₀))).and (hI.eventually_mem hu₀))
  set ρ₁ := min (η / 2) δ
  have hρ₁ : 0 < ρ₁ := lt_min (by linarith) hδ
  have hin : ∀ u ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁), (0 < s * deriv (deriv q) u ∧ 0 < s * h u) ∧
      u ∈ Ioo (u₀ - ρ) (u₀ + ρ) := fun u hu => hη' (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_left (η / 2) δ])
  have hρ₁' : ρ₁ < ρ := by
    have := (hin (u₀ + ρ₁) ⟨by linarith, le_rfl⟩).2.2
    linarith
  set Q : ℝ → ℝ := fun u => s * q u
  have hQd : ∀ u ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁), ContDiffAt ℝ 2 Q u := fun u hu =>
    contDiffAt_const.mul (hq' u (hin u hu).2)
  have hd₁ : ∀ u ∈ Ioo (u₀ - ρ) (u₀ + ρ), deriv Q u = s * deriv q u := fun u hu =>
    deriv_const_mul s ((hq' u hu).differentiableAt (by simp))
  have hQ₂ : ∀ u ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁), 0 < deriv (deriv Q) u := fun u hu => by
    rw [(show deriv Q =ᶠ[𝓝 u] fun v => s * deriv q v from
      (hI.eventually_mem (hin u hu).2).mono hd₁).deriv_eq, deriv_const_mul]
    · exact (hin u hu).1.1
    · exact ((show ContDiffOn ℝ 2 q (Ioo (u₀ - ρ) (u₀ + ρ)) from hq.mono Ioo_subset_Icc_self)
        |>.deriv_of_isOpen hI (m := 1) le_rfl).differentiableOn one_ne_zero
        |>.differentiableAt (hI.mem_nhds (hin u hu).2)
  have hQ₀ : Q u₀ = 0 := by simp [Q, h₀]
  have hQ₁ : deriv Q u₀ = 0 := by rw [hd₁ u₀ hu₀, h₁, mul_zero]
  have hQpos : ∀ u ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁), u ≠ u₀ → 0 < Q u := fun u hu hne =>
    pos_of_double_zero ⟨by linarith, by linarith⟩ hQd hQ₂ hQ₀ hQ₁ hu hne
  refine ⟨ρ₁, ⟨hρ₁, min_le_right _ _⟩, hρ₁', fun u hu hne e => ?_, ?_⟩
  · have := hQpos u hu hne
    simp [Q, e] at this
  set F : ℝ → ℝ → ℝ := fun c u => Q u - c * (s * h u) with hF
  have hFd : ∀ c, ∀ u ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁), ContDiffAt ℝ 2 (F c) u := fun c u hu =>
    (hQd u hu).sub (contDiffAt_const.mul (contDiffAt_const.mul hh.contDiffAt))
  have hFval : ∀ c u, F c u = 0 ↔ q u = c * h u := fun c u => by
    rcases hs₁ with e | e <;> simp only [hF, Q, e] <;> constructor <;> intro h' <;> linarith
  have hF₁ : ∀ c, ∀ u ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁),
      deriv (F c) u = s * deriv q u - c * (s * deriv h u) := fun c u hu => by
    rw [show F c = fun v => Q v - c * (s * h v) from rfl,
      deriv_fun_sub ((hQd u hu).differentiableAt (by simp))
        (((hh.differentiable (by simp) u).const_mul s).const_mul c),
      hd₁ u (hin u hu).2, deriv_const_mul c ((hh.differentiable (by simp) u).const_mul s),
      deriv_const_mul s (hh.differentiable (by simp) u)]
  -- positivity of the second derivatives for small multiples
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ u ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁), 0 < deriv (deriv (F c)) u := by
    have hev : ∀ c, ∀ u ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁),
        deriv (deriv (F c)) u = s * deriv (deriv q) u - c * (s * deriv (deriv h) u) := by
      intro c u hu
      have hdh : Differentiable ℝ (deriv h) :=
        ((contDiff_succ_iff_deriv (n := 1)).1 hh).2.2.differentiable one_ne_zero
      have hdq : DifferentiableAt ℝ (deriv q) u :=
        ((show ContDiffOn ℝ 2 q (Ioo (u₀ - ρ) (u₀ + ρ)) from hq.mono Ioo_subset_Icc_self)
          |>.deriv_of_isOpen hI (m := 1) le_rfl).differentiableOn one_ne_zero
          |>.differentiableAt (hI.mem_nhds (hin u hu).2)
      have he : deriv (F c) =ᶠ[𝓝 u] fun v => s * deriv q v - c * (s * deriv h v) := by
        filter_upwards [hI.eventually_mem (hin u hu).2] with v hv
        rw [show F c = fun v => Q v - c * (s * h v) from rfl,
          deriv_fun_sub ((contDiffAt_const.mul (hq' v hv)).differentiableAt (by simp))
            (((hh.differentiable (by simp) v).const_mul s).const_mul c),
          hd₁ v hv, deriv_const_mul c ((hh.differentiable (by simp) v).const_mul s),
          deriv_const_mul s (hh.differentiable (by simp) v)]
      rw [he.deriv_eq, deriv_fun_sub (hdq.const_mul s) (((hdh u).const_mul s).const_mul c),
        deriv_const_mul s hdq, deriv_const_mul c ((hdh u).const_mul s),
        deriv_const_mul s (hdh u)]
    have hcont : ContinuousOn (fun p : ℝ × ℝ => s * deriv (deriv q) p.2 -
        p.1 * (s * deriv (deriv h) p.2)) (univ ×ˢ Icc (u₀ - ρ₁) (u₀ + ρ₁)) := by
      refine (continuousOn_const.mul (((hc₂ hq').mono fun u hu => (hin u hu).2).comp
        continuousOn_snd fun p hp => hp.2)).sub (continuousOn_fst.mul
        (continuousOn_const.mul (hh₂.continuousOn.comp continuousOn_snd fun p _ => mem_univ _)))
    have h := (isCompact_Icc (a := u₀ - ρ₁) (b := u₀ + ρ₁)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun c u => u ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁) →
        0 < s * deriv (deriv q) u - c * (s * deriv (deriv h) u)) fun u hu => by
        have h1 := (hcont (0, u) ⟨trivial, hu⟩).eventually
          (eventually_gt_nhds (show (0 : ℝ) < s * deriv (deriv q) u -
            0 * (s * deriv (deriv h) u) by simpa using (hin u hu).1.1))
        rw [eventually_nhdsWithin_iff] at h1
        exact h1.mono fun p hp hp' => hp ⟨trivial, hp'⟩
    filter_upwards [h] with c hc u hu
    rw [hev c u hu]
    exact hc u hu hu
  have hends : ∀ᶠ c in 𝓝 (0 : ℝ), 0 < F c (u₀ - ρ₁) ∧ 0 < F c (u₀ + ρ₁) := by
    have : ∀ u, 0 < Q u → ∀ᶠ c in 𝓝 (0 : ℝ), 0 < F c u := fun u hu =>
      (show Continuous fun c => F c u by simp only [hF]; fun_prop).continuousAt.eventually
        (eventually_gt_nhds (by simpa [hF] using hu))
    exact (this _ (hQpos _ ⟨le_rfl, by linarith⟩ (by linarith))).and
      (this _ (hQpos _ ⟨by linarith, le_rfl⟩ (by linarith)))
  filter_upwards [hsmall, hends] with c hc₂' hc
  refine ⟨fun hneg u hu e => ?_, fun hcpos => ?_⟩
  · have h1 : 0 ≤ Q u := by
      rcases eq_or_ne u u₀ with rfl | hne
      · rw [hQ₀]
      · exact (hQpos u hu hne).le
    have h2 : c * (s * h u) < 0 := mul_neg_of_neg_of_pos hneg (hin u hu).1.2
    have h3 := (hFval c u).2 e
    simp only [hF] at h3
    linarith
  · obtain ⟨a, ha, b, hb, hiff, ha₁, hb₁⟩ := exists_two_zeros_of_deriv2_pos
      (show u₀ - ρ₁ < u₀ by linarith) (show u₀ < u₀ + ρ₁ by linarith) (hFd c) hc₂'
      (by simp only [hF, hQ₀]; linarith [mul_pos hcpos hs₀]) hc.1 hc.2
    have hmemI : ∀ {x}, x ∈ Ioo (u₀ - ρ₁) u₀ ∨ x ∈ Ioo u₀ (u₀ + ρ₁) →
        x ∈ Icc (u₀ - ρ₁) (u₀ + ρ₁) := fun {x} hx => by
      rcases hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2]
    refine ⟨a, ha, b, hb, fun u hu => (hFval c u).symm.trans (hiff u hu), fun e => ha₁ ?_,
      fun e => hb₁ ?_⟩
    · rw [hF₁ c a (hmemI (Or.inl ha)), e]; ring
    · rw [hF₁ c b (hmemI (Or.inr hb)), e]; ring

end FarFloer.Signs
