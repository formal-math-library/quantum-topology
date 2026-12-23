/-
Limits of solutions of linear equations on the line.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Duhamel
import Canon.Lemmas.Topology.EquicontinuousSubsequence

/-!
# Limits of solutions on the line

Let `v' + D v = f` for a diagonal operator `D` whose eigenvalues tend to infinity.  If the solutions
of a sequence and the means of the squares of their right sides are bounded over each interval, then
a subsequence of the solutions converges locally uniformly.

## Main results

* `SemilinearFlow.exists_norm_sub_cut_le`: the coordinates with large eigenvalues are small.
* `SemilinearFlow.exists_subseq_tendstoLocallyUniformly`: the limit.
-/

open Set MeasureTheory Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution cut cut_apply inner_cut norm_le_of_sum_sq_le
  sum_inner_sq_le abs_inner_le)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- The part of a vector off finitely many coordinates is not longer than the vector. -/
theorem norm_sub_cut_le (F : Finset ι) (x : H) : ‖x - cut b F x‖ ≤ ‖x‖ := by
  classical
  refine norm_le_of_sum_sq_le (b := b) (norm_nonneg x) fun G =>
    (Finset.sum_le_sum fun k _ => ?_).trans (sum_inner_sq_le (b := b) G x)
  rw [inner_sub_right, inner_cut]
  split_ifs
  · rw [sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _
  · rw [sub_zero]

/-- The coordinates of a solution are continuous, uniformly in bounds for the solution and the mean
of the square of the right side. -/
private theorem abs_inner_sub_le {f v : ℝ → H} (hf : Continuous f) (hv : Continuous v)
    (h : IsSolution b lam f v) {T M K : ℝ} (hM : ∀ t, |t| ≤ T → ‖v t‖ ≤ M)
    (hK : ∫ t in (-T)..T, ‖f t‖ ^ 2 ≤ K) (k : ι) {s t : ℝ} (hs : |s| ≤ T) (ht : |t| ≤ T) :
    |⟪b k, v s⟫ - ⟪b k, v t⟫| ≤ √|s - t| * (K + 1) + |lam k| * M * |s - t| := by
  wlog hst : t < s generalizing s t
  · obtain rfl | hst := (not_lt.1 hst).eq_or_lt
    · simp
    · rw [abs_sub_comm, abs_sub_comm s]
      exact this ht hs hst
  have hi {g : ℝ → ℝ} (hg : Continuous g) (a c : ℝ) : IntervalIntegrable g volume a c :=
    hg.intervalIntegrable _ _
  have h0 : 0 < √(s - t) := Real.sqrt_pos.2 (sub_pos.2 hst)
  have hs' := abs_le.1 hs
  have ht' := abs_le.1 ht
  have h1 : ∫ r in t..s, ‖f r‖ ^ 2 ≤ K :=
    (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ fun r => by positivity) (hi (by fun_prop) _ _)).trans hK
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h k r)
    (hi (by fun_prop) t s)
  rw [← h2, abs_of_pos (sub_pos.2 hst), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hst.le (g := fun r =>
    √(s - t) * ‖f r‖ ^ 2 + ((√(s - t))⁻¹ + |lam k| * M)) (ae_of_all _ fun r hr => ?_)
      (hi (by fun_prop) _ _)).trans ?_
  · have h3 := abs_sub ⟪b k, f r⟫ (lam k * ⟪b k, v r⟫)
    have h4 := abs_inner_le (b := b) k (f r)
    have h5 := mul_le_mul_of_nonneg_left ((abs_inner_le (b := b) k (v r)).trans
      (hM r (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩))) (abs_nonneg (lam k))
    have h6 : 0 ≤ √(s - t) * (‖f r‖ - (2 * √(s - t))⁻¹) ^ 2 := by positivity
    have h7 : √(s - t) * (‖f r‖ - (2 * √(s - t))⁻¹) ^ 2 =
        √(s - t) * ‖f r‖ ^ 2 - ‖f r‖ + (√(s - t))⁻¹ / 4 := by
      field_simp
      ring
    have h8 := inv_pos.2 h0
    rw [abs_mul] at h3
    rw [Real.norm_eq_abs]
    linarith
  · rw [intervalIntegral.integral_add (hi (by fun_prop) _ _) (hi (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_add]
    have h3 := mul_le_mul_of_nonneg_left h1 h0.le
    have h4 : (s - t) * (√(s - t))⁻¹ = √(s - t) := by
      rw [← div_eq_mul_inv, Real.div_sqrt]
    rw [h4]
    linarith

variable (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {f v : ℕ → ℝ → H}
  (hf : ∀ n, Continuous (f n)) (hv : ∀ n, Continuous (v n)) (h : ∀ n, IsSolution b lam (f n) (v n))
  (hb : ∀ T : ℝ, ∃ M, ∀ n t, |t| ≤ T → ‖v n t‖ ≤ M)
  (hfb : ∀ T : ℝ, ∃ K, ∀ n, ∫ t in (-T)..T, ‖f n t‖ ^ 2 ≤ K)

include hfin hf h hb hfb

/-- **The coordinates with large eigenvalues are small**, uniformly in the sequence and over each
interval. -/
theorem exists_norm_sub_cut_le (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ι, ∀ n t, |t| ≤ T → ‖v n t - cut b F (v n t)‖ ≤ ε := by
  classical
  obtain ⟨M, hM⟩ := hb (T + 1)
  obtain ⟨K, hK⟩ := hfb (T + 1)
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ Real.exp (-r * 1) * (M + M) + (K + 1 / 2) / √r ≤ ε := by
    have h1 : Tendsto (fun r : ℝ => Real.exp (-r * 1) * (M + M) + (K + 1 / 2) / √r) atTop
        (𝓝 (0 * (M + M) + 0)) := by
      refine ((Real.tendsto_exp_atBot.comp ?_).mul_const _).add
        (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
      simpa using tendsto_neg_atTop_atBot
    obtain ⟨r, h2, h3⟩ := ((h1.eventually_le_const (u := ε) (by simpa using hε)).and
      (eventually_gt_atTop 0)).exists
    exact ⟨r, h3, h2⟩
  obtain ⟨F, hF⟩ := hfin r
  refine ⟨F, fun n t ht => ?_⟩
  have h1 : IsSolution b lam (fun s => f n s - cut b F (f n s)) fun s => v n s - cut b F (v n s) :=
    fun k s => by
      simp only [inner_sub_right, inner_cut]
      split_ifs
      · simpa using hasDerivAt_const s (0 : ℝ)
      · simpa using h n k s
  have hfn := hf n
  have h2 := norm_le_window (by fun_prop) h1 (μ := r) (r := 1) (t := t) (C := 0) zero_le_one
    fun G hG => by
      rw [cut_apply, Finset.sum_eq_zero fun k hk => ?_, norm_zero]
      have h3 : k ∈ F := by_contra fun h3 => (hG k hk).not_ge (hF k h3)
      rw [inner_sub_right, inner_cut, if_pos h3, sub_self, zero_smul]
  have hT := abs_le.1 ht
  have h3 (s : ℝ) (hs : |s| ≤ T + 1) : ‖v n s - cut b F (v n s)‖ ≤ M :=
    (norm_sub_cut_le F _).trans (hM n s hs)
  have hi {g : ℝ → ℝ} (hg : Continuous g) (a c : ℝ) : IntervalIntegrable g volume a c :=
    hg.intervalIntegrable _ _
  have h4 : ∫ s in (t - 1)..(t + 1), ‖f n s‖ ^ 2 ≤ K :=
    (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ fun s => by positivity) (hi (by fun_prop) _ _)).trans (hK n)
  have h5 : ∫ s in (t - 1)..(t + 1), Real.exp (-r * |s - t|) * ‖f n s - cut b F (f n s)‖ ≤
      (K + 1 / 2) / √r := by
    have h6 : ∫ s in (t - 1)..(t + 1), ((√r)⁻¹ * ‖f n s‖ ^ 2 + √r / 4 * Real.exp (-r * |s - t|)) ≤
        (K + 1 / 2) / √r := by
      rw [intervalIntegral.integral_add (hi (by fun_prop) _ _) (hi (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have h7 := mul_le_mul_of_nonneg_left (integral_exp_neg_mul_abs_le hr zero_le_one t)
        (show 0 ≤ √r / 4 by positivity)
      have h8 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (√r)⁻¹ by positivity)
      refine (add_le_add h8 h7).trans_eq ?_
      have h9 : √r / 4 * (2 / r) = 1 / 2 / √r := by
        nth_rw 2 [← Real.mul_self_sqrt hr.le]
        field_simp
        norm_num
      rw [h9, inv_mul_eq_div, ← add_div]
    refine (intervalIntegral.integral_mono_on (by linarith) (hi (by fun_prop) _ _)
      (hi (by fun_prop) _ _) fun s _ => ?_).trans h6
    have h7 := Real.exp_pos (-r * |s - t|)
    have h8 : Real.exp (-r * |s - t|) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
    have h9 := mul_le_mul_of_nonneg_left (norm_sub_cut_le (b := b) F (f n s)) h7.le
    have h10 := Real.sqrt_pos.2 hr
    have h11 : 0 ≤ (√r)⁻¹ * (‖f n s‖ - √r / 2 * Real.exp (-r * |s - t|)) ^ 2 := by positivity
    have h12 : (√r)⁻¹ * (‖f n s‖ - √r / 2 * Real.exp (-r * |s - t|)) ^ 2 =
        (√r)⁻¹ * ‖f n s‖ ^ 2 - Real.exp (-r * |s - t|) * ‖f n s‖ +
          √r / 4 * (Real.exp (-r * |s - t|) * Real.exp (-r * |s - t|)) := by
      field_simp
      ring
    have h13 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h7.le h8)
      (show 0 ≤ √r / 4 by positivity)
    linarith
  have h6 := mul_le_mul_of_nonneg_left (add_le_add
    (h3 (t - 1) (abs_le.2 ⟨by linarith, by linarith⟩))
    (h3 (t + 1) (abs_le.2 ⟨by linarith, by linarith⟩))) (Real.exp_nonneg (-r * 1))
  linarith

include hv in
/-- **Limits of solutions on the line**: a subsequence converges locally uniformly. -/
theorem exists_subseq_tendstoLocallyUniformly [CompleteSpace H] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℝ → H, Continuous w ∧
      TendstoLocallyUniformly (fun n => v (φ n)) w atTop := by
  refine Equicontinuous.exists_subseq_tendstoLocallyUniformly (fun t => ?_) fun t =>
    ⟨closure (range fun n => v n t), ?_, fun n => subset_closure (mem_range_self n)⟩
  · refine Metric.equicontinuousAt_iff_right.2 fun ε hε => ?_
    obtain ⟨F, hF⟩ := exists_norm_sub_cut_le hfin hf h hb hfb (|t| + 1) (ε := ε / 4)
      (by positivity)
    obtain ⟨M, hM⟩ := hb (|t| + 1)
    obtain ⟨K, hK⟩ := hfb (|t| + 1)
    have h1 : Continuous fun s : ℝ =>
        ∑ k ∈ F, (√|t - s| * (K + 1) + |lam k| * M * |t - s|) := by fun_prop
    filter_upwards [(h1.tendsto t).eventually_lt_const (u := ε / 2) (by simp [hε]),
      Metric.closedBall_mem_nhds t one_pos] with s hs hst n
    have hst' : |s| ≤ |t| + 1 := by
      have h2 := abs_sub_abs_le_abs_sub s t
      rw [Metric.mem_closedBall, Real.dist_eq] at hst
      linarith
    have ht' : |t| ≤ |t| + 1 := by linarith
    have h2 : ‖cut b F (v n t) - cut b F (v n s)‖ < ε / 2 := by
      refine lt_of_le_of_lt ?_ hs
      rw [cut_apply, cut_apply, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [← sub_smul, norm_smul, b.orthonormal.1, mul_one]
      exact abs_inner_sub_le (hf n) (hv n) (h n) (hM n) (hK n) k ht' hst'
    have h3 := hF n t ht'
    have h4 := hF n s hst'
    have h5 := dist_triangle4 (v n t) (cut b F (v n t)) (cut b F (v n s)) (v n s)
    rw [dist_comm (cut b F _) (v n s), dist_eq_norm (v n t) (cut b F _), dist_eq_norm (cut b F _),
      dist_eq_norm (v n s) (cut b F _)] at h5
    linarith
  · refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
    obtain ⟨M, hM⟩ := hb |t|
    refine Metric.totallyBounded_iff.2 fun ε hε => ?_
    obtain ⟨F, hF⟩ := exists_norm_sub_cut_le hfin hf h hb hfb |t| (ε := ε / 2) (by positivity)
    have h1 : IsCompact ((fun c : ι → ℝ => ∑ k ∈ F, c k • b k) '' univ.pi fun _ => Icc (-M) M) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
    obtain ⟨S, hS, hS'⟩ := Metric.totallyBounded_iff.1 h1.totallyBounded (ε / 2) (by positivity)
    refine ⟨S, hS, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h2 : cut b F (v n t) ∈
        (fun c : ι → ℝ => ∑ k ∈ F, c k • b k) '' univ.pi fun _ => Icc (-M) M :=
      ⟨fun k => ⟪b k, v n t⟫, fun k _ => abs_le.1 ((abs_inner_le k _).trans (hM n t le_rfl)),
        (cut_apply F _).symm⟩
    have h3 := hS' h2
    simp only [mem_iUnion₂, Metric.mem_ball] at h3 ⊢
    obtain ⟨y, hy, h4⟩ := h3
    refine ⟨y, hy, (dist_triangle _ (cut b F (v n t)) _).trans_lt ?_⟩
    have h5 := hF n t le_rfl
    rw [← dist_eq_norm] at h5
    linarith

end SemilinearFlow
