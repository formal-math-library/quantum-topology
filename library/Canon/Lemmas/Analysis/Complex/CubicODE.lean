import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.Order

/-!
# Functions with squared derivative a cubic

An entire solution of `q' ^ 2 = P (q)` for a cubic `P` is constant: the equation makes `q` grow too
fast for the Cauchy estimate.  A meromorphic solution of `f' ^ 2 = 4 (f - a) (f - b) (f - c)` with
principal part `1 / t ^ 2` at `0` is unique.

## Main results

* `Complex.eq_const_of_deriv_sq_eq_cubic`: entire solutions are constant.
* `Complex.eventuallyEq_of_deriv_sq_eq_cubic`: solutions with a double pole are unique.
-/

noncomputable section

open Polynomial Filter Topology Metric

namespace Complex

/-- A cubic is bounded below by a multiple of the cube away from a disc. -/
theorem exists_le_norm_eval_of_natDegree_eq_three {P : Polynomial ℂ} (hP : P.natDegree = 3) :
    ∃ m R : ℝ, 0 < m ∧ ∀ w : ℂ, R ≤ ‖w‖ → m * ‖w‖ ^ 3 ≤ ‖P.eval w‖ := by
  have hlc : P.coeff 3 ≠ 0 := by
    rw [← hP]
    refine leadingCoeff_ne_zero.mpr fun h ↦ ?_
    rw [h, natDegree_zero] at hP
    exact absurd hP (by norm_num)
  set S := ‖P.coeff 0‖ + ‖P.coeff 1‖ + ‖P.coeff 2‖ with hS
  refine ⟨‖P.coeff 3‖ / 2, max 1 (2 * S / ‖P.coeff 3‖), by positivity, fun w hw ↦ ?_⟩
  have h1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) hw
  have h2 : 2 * S ≤ ‖w‖ * ‖P.coeff 3‖ :=
    (div_le_iff₀ (norm_pos_iff.mpr hlc)).mp (le_trans (le_max_right _ _) hw)
  have heval : P.eval w =
      (P.coeff 0 + P.coeff 1 * w + P.coeff 2 * w ^ 2) + P.coeff 3 * w ^ 3 := by
    rw [eval_eq_sum_range, hP]
    simp [Finset.sum_range_succ]
  have hlow : ‖P.coeff 0 + P.coeff 1 * w + P.coeff 2 * w ^ 2‖ ≤ S * ‖w‖ ^ 2 := by
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hS, add_mul, add_mul]
    have h3 : (1 : ℝ) ≤ ‖w‖ ^ 2 := one_le_pow₀ h1
    have h4 : ‖w‖ ≤ ‖w‖ ^ 2 := le_self_pow₀ h1 two_ne_zero
    gcongr
    exact le_mul_of_one_le_right (norm_nonneg _) h3
  have hhigh : ‖P.coeff 3‖ * ‖w‖ ^ 3 ≤
      ‖P.eval w‖ + ‖P.coeff 0 + P.coeff 1 * w + P.coeff 2 * w ^ 2‖ := by
    rw [← norm_pow, ← norm_mul, show P.coeff 3 * w ^ 3 =
      P.eval w - (P.coeff 0 + P.coeff 1 * w + P.coeff 2 * w ^ 2) by rw [heval]; ring]
    exact norm_sub_le _ _
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖w‖)]

/-- An entire function whose squared derivative is a cubic polynomial of it is constant. -/
theorem eq_const_of_deriv_sq_eq_cubic {q : ℂ → ℂ} (hq : Differentiable ℂ q) {P : Polynomial ℂ}
    (hP : P.natDegree = 3) (h : ∀ u, deriv q u ^ 2 = P.eval (q u)) (u v : ℂ) : q u = q v := by
  by_contra hne
  obtain ⟨m, R, hm, hbound⟩ := exists_le_norm_eval_of_natDegree_eq_three hP
  set L := max (max R 1) (32 / m) with hL
  have hL1 : 1 ≤ L := le_trans (le_max_right R 1) (le_max_left _ _)
  have hLR : R ≤ L := le_trans (le_max_left R 1) (le_max_left _ _)
  have hLm : 32 ≤ m * L := by
    have := (div_le_iff₀ hm).mp (le_max_right (max R 1) (32 / m))
    linarith
  -- one step: near a point with a large value there is a much larger one
  have hstep : ∀ (z : ℂ) (n : ℕ), L * 4 ^ n ≤ ‖q z‖ →
      ∃ z', ‖z' - z‖ ≤ (1 / 2 : ℝ) ^ n ∧ L * 4 ^ (n + 1) ≤ ‖q z'‖ := by
    intro z n hz
    by_contra! hcon
    set δ := (1 / 2 : ℝ) ^ n with hδdef
    have hδ : 0 < δ := by positivity
    have hC := norm_deriv_le_of_forall_mem_sphere_norm_le hδ hq.diffContOnCl
      (fun w (hw : w ∈ sphere z δ) ↦ (hcon w (by rw [mem_sphere_iff_norm.mp hw])).le)
    have hLz : L ≤ ‖q z‖ := le_trans (le_mul_of_one_le_right (by linarith)
      (one_le_pow₀ (by norm_num))) hz
    have hsq : ‖deriv q z‖ ^ 2 = ‖P.eval (q z)‖ := by rw [← norm_pow, h]
    have h1 := hbound (q z) (hLR.trans hLz)
    have h2 : δ * ‖deriv q z‖ ≤ L * 4 ^ (n + 1) := by
      rwa [mul_comm, ← le_div_iff₀ hδ]
    -- square and compare
    have h3 : δ ^ 2 * ‖deriv q z‖ ^ 2 ≤ (L * 4 ^ (n + 1)) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 2
    have h4 : δ ^ 2 * 4 ^ n = 1 := by
      rw [hδdef, ← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
      norm_num
    have h5 : δ ^ 2 * (m * (L * 4 ^ n) ^ 3) ≤ (L * 4 ^ (n + 1)) ^ 2 := by
      refine le_trans ?_ h3
      rw [hsq]
      gcongr
      refine le_trans ?_ h1
      gcongr
    have h6 : δ ^ 2 * (m * (L * 4 ^ n) ^ 3) = m * L * (L * 4 ^ n) ^ 2 := by
      linear_combination (m * L * (L * 4 ^ n) ^ 2) * h4
    rw [h6, show (L * 4 ^ (n + 1)) ^ 2 = 16 * (L * 4 ^ n) ^ 2 by ring] at h5
    have hpos : 0 < (L * 4 ^ n) ^ 2 := by positivity
    have h7 : m * L ≤ 16 := le_of_mul_le_mul_right h5 hpos
    linarith
  obtain ⟨z₀, hz₀⟩ : ∃ z, L ≤ ‖q z‖ := by
    by_contra! hcon
    exact hne (hq.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr
      ⟨L, by rintro _ ⟨z, rfl⟩; exact (hcon z).le⟩) u v)
  -- iterate inside a disc
  have hseq : ∀ n : ℕ, ∃ z, ‖z - z₀‖ ≤ 2 - 2 * (1 / 2 : ℝ) ^ n ∧ L * 4 ^ n ≤ ‖q z‖ := by
    intro n
    induction n with
    | zero => exact ⟨z₀, by norm_num, by simpa using hz₀⟩
    | succ n ih =>
      obtain ⟨z, hz, hzq⟩ := ih
      obtain ⟨z', hz', hzq'⟩ := hstep z n hzq
      refine ⟨z', ?_, hzq'⟩
      calc ‖z' - z₀‖ ≤ ‖z' - z‖ + ‖z - z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (1 / 2) ^ n + (2 - 2 * (1 / 2) ^ n) := add_le_add hz' hz
        _ = 2 - 2 * (1 / 2) ^ (n + 1) := by ring
  obtain ⟨C, hC⟩ := (isCompact_closedBall z₀ 2).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 4 by norm_num)
  obtain ⟨z, hz, hzq⟩ := hseq n
  have h1 := hC z (mem_closedBall_iff_norm.mpr
    (hz.trans (sub_le_self _ (by positivity))))
  have h2 : (4 : ℝ) ^ n ≤ L * 4 ^ n := le_mul_of_one_le_left (by positivity) hL1
  linarith

/-- Two functions meromorphic at `0` with principal part `1 / t ^ 2` and the same cubic equation
for the squared derivative agree near `0`. -/
theorem eventuallyEq_of_deriv_sq_eq_cubic {f f₁ : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (hf₁ : MeromorphicAt f₁ 0) (hlim : Tendsto (fun t ↦ t ^ 2 * f t) (𝓝[≠] 0) (𝓝 1))
    (hlim₁ : Tendsto (fun t ↦ t ^ 2 * f₁ t) (𝓝[≠] 0) (𝓝 1)) {a b c : ℂ}
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), deriv f t ^ 2 = 4 * (f t - a) * (f t - b) * (f t - c))
    (he₁ : ∀ᶠ t in 𝓝[≠] (0 : ℂ), deriv f₁ t ^ 2 = 4 * (f₁ t - a) * (f₁ t - b) * (f₁ t - c)) :
    f =ᶠ[𝓝[≠] 0] f₁ := by
  -- the regular parts
  have hreg : ∀ F : ℂ → ℂ, MeromorphicAt F 0 → Tendsto (fun t ↦ t ^ 2 * F t) (𝓝[≠] 0) (𝓝 1) →
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), deriv F t ^ 2 = 4 * (F t - a) * (F t - b) * (F t - c)) →
      ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 1 ∧ (∀ t ≠ 0, G t = t ^ 2 * F t) ∧
        ∀ᶠ t in 𝓝[≠] (0 : ℂ), (t * deriv G t - 2 * G t) ^ 2 =
          4 * (G t - a * t ^ 2) * (G t - b * t ^ 2) * (G t - c * t ^ 2) := by
    intro F hF hl heq
    refine ⟨Function.update (fun t ↦ t ^ 2 * F t) 0 1, ?_, Function.update_self _ _ _,
      fun t ht ↦ Function.update_of_ne ht _ _, ?_⟩
    · refine MeromorphicAt.analyticAt ?_ (continuousAt_update_same.mpr hl)
      refine (((analyticAt_id.pow 2).meromorphicAt).mul hF).congr ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (Function.update_of_ne ht _ _).symm
    · filter_upwards [heq, self_mem_nhdsWithin, hF.eventually_analyticAt] with t ht ht0 hFt
      have hne : t ≠ 0 := ht0
      have hd : deriv (Function.update (fun s ↦ s ^ 2 * F s) 0 1) t =
          2 * t * F t + t ^ 2 * deriv F t := by
        rw [Filter.EventuallyEq.deriv_eq (f := fun s ↦ s ^ 2 * F s)]
        · simpa using ((hasDerivAt_pow 2 t).fun_mul hFt.differentiableAt.hasDerivAt).deriv
        · filter_upwards [isOpen_ne.mem_nhds hne] with s hs
          exact Function.update_of_ne hs _ _
      rw [hd, Function.update_of_ne hne]
      linear_combination t ^ 6 * ht
  obtain ⟨G, hG, hG0, hGF, hGe⟩ := hreg f hf hlim he
  obtain ⟨G₁, hG₁, hG₁0, hGF₁, hGe₁⟩ := hreg f₁ hf₁ hlim₁ he₁
  have hd : AnalyticAt ℂ (G - G₁) 0 := hG.sub hG₁
  -- the difference vanishes near zero
  suffices hzero : ∀ᶠ t in 𝓝 (0 : ℂ), (G - G₁) t = 0 by
    filter_upwards [hzero.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have h : t ^ 2 * f t = t ^ 2 * f₁ t := by
      rw [← hGF t ht0, ← hGF₁ t ht0]; exact sub_eq_zero.mp ht
    exact mul_left_cancel₀ (pow_ne_zero 2 ht0) h
  refine analyticOrderAt_eq_top.mp ?_
  by_contra htop
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨e, he_an, he0, heq⟩ := (hd.analyticOrderAt_eq_natCast).mp hk.symm
  have hsum : AnalyticAt ℂ (fun t ↦ (t * deriv G t - 2 * G t) + (t * deriv G₁ t - 2 * G₁ t)) 0 :=
    ((analyticAt_id.mul hG.deriv).sub (analyticAt_const.mul hG)).add
      ((analyticAt_id.mul hG₁.deriv).sub (analyticAt_const.mul hG₁))
  -- the linear equation for the difference
  have hlin : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ((k : ℂ) * e t + t * deriv e t - 2 * e t) *
        ((t * deriv G t - 2 * G t) + (t * deriv G₁ t - 2 * G₁ t)) =
      4 * e t * ((G t - b * t ^ 2) * (G t - c * t ^ 2) +
        (G₁ t - a * t ^ 2) * (G t - c * t ^ 2) + (G₁ t - a * t ^ 2) * (G₁ t - b * t ^ 2)) := by
    filter_upwards [hGe, hGe₁, self_mem_nhdsWithin,
      heq.eventually_nhds.filter_mono nhdsWithin_le_nhds,
      he_an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hG.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hG₁.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
      with t h1 h2 ht0 hloc het hGt hG₁t
    have hne : t ≠ 0 := ht0
    have hval : G t - G₁ t = t ^ k * e t := by simpa using hloc.self_of_nhds
    have hder : deriv G t - deriv G₁ t = k * t ^ (k - 1) * e t + t ^ k * deriv e t := by
      have h3 : deriv (fun s ↦ G s - G₁ s) t = deriv (fun s ↦ s ^ k * e s) t :=
        Filter.EventuallyEq.deriv_eq (hloc.mono fun s hs ↦ by simpa using hs)
      rw [deriv_fun_sub hGt.differentiableAt hG₁t.differentiableAt,
        ((hasDerivAt_pow k t).fun_mul het.differentiableAt.hasDerivAt).deriv] at h3
      simpa using h3
    have hder' : t * (deriv G t - deriv G₁ t) = t ^ k * (k * e t + t * deriv e t) := by
      rw [hder]
      obtain _ | j := k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]; ring
    refine mul_left_cancel₀ (pow_ne_zero k hne) ?_
    linear_combination h1 - h2 -
      (t * deriv G t - 2 * G t + (t * deriv G₁ t - 2 * G₁ t)) * hder' +
      (2 * (t * deriv G t - 2 * G t + (t * deriv G₁ t - 2 * G₁ t)) +
        4 * ((G t - b * t ^ 2) * (G t - c * t ^ 2) + (G₁ t - a * t ^ 2) * (G t - c * t ^ 2) +
          (G₁ t - a * t ^ 2) * (G₁ t - b * t ^ 2))) * hval
  -- at zero it gives `k = -1`
  have hcg : ContinuousAt G 0 := hG.continuousAt
  have hcg₁ : ContinuousAt G₁ 0 := hG₁.continuousAt
  have hce : ContinuousAt e 0 := he_an.continuousAt
  have hce' : ContinuousAt (deriv e) 0 := he_an.deriv.continuousAt
  have h0 := tendsto_nhds_unique
    ((tendsto_congr' hlin).mp ((ContinuousAt.mul (by fun_prop) hsum.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds))
    ((ContinuousAt.tendsto (by fun_prop)).mono_left nhdsWithin_le_nhds)
  simp [hG0, hG₁0] at h0
  have : ((k : ℂ) + 1) * e 0 = 0 := by linear_combination (-1 / 4 : ℂ) * h0
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd (congrArg Complex.re h') (by simp; positivity)
  · exact he0 h'

end Complex
