/-
The operators of closed orbits are regular.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopNorm
import Canon.Lemmas.SpectralFlow.RegularOperator
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The operators of closed orbits

Loops bounded with their derivatives have subsequences that converge uniformly, and a weak
eigenvector of `-i d/dt - S` is smooth: the operator `d/dt + 1` is invertible, and what it leaves
to be inverted gains a derivative.

## Main results

* `EmbeddedContact.Ends.exists_cauchySeq_subseq`: Rellich's theorem.
* `EmbeddedContact.Ends.regularOperator_loopOperator`: the operator is regular.
-/

open Complex MeasureTheory Set Filter Topology SpectralFlow
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

/-- The oscillation of a loop is bounded by the norm of its derivative. -/
theorem norm_sub_le_sqrt {f : loops} {C : ℝ} (hf : ‖loopDeriv f‖ ^ 2 ≤ C) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(f : ℝ → ℂ) t - (f : ℝ → ℂ) s‖ ≤ (C + 1) / 2 * √|t - s| := by
  wlog hst : s ≤ t generalizing s t
  · rw [norm_sub_rev, abs_sub_comm]
    exact this ht hs (le_of_not_ge hst)
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have hp : 0 < √(t - s) := Real.sqrt_pos.2 (sub_pos.2 hst)
  have hc : Continuous (loopDeriv f : ℝ → ℂ) := (contDiff_loop _).continuous
  have h := KapustinWitten.KnotEstimate.norm_sub_le_of_integral_sq hst.le
    (fun x _ => hasDerivAt_loop f x) hc.continuousOn hp
  have h' : ∫ x in s..t, ‖(loopDeriv f : ℝ → ℂ) x‖ ^ 2 ≤ C := by
    refine le_trans ?_ hf
    rw [norm_sq_eq_integral]
    exact intervalIntegral.integral_mono_interval hs.1 hst.le ht.2
      (ae_of_all _ fun x => sq_nonneg _) ((hc.norm.pow 2).intervalIntegrable 0 1)
  rw [abs_of_pos (sub_pos.2 hst)]
  refine h.trans ?_
  have e : (t - s) / (2 * √(t - s)) = √(t - s) / 2 := by
    rw [div_eq_div_iff (by positivity) two_ne_zero]
    nlinarith [Real.mul_self_sqrt (sub_pos.2 hst).le]
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h' hp.le]

/-- Loops bounded with their derivatives have Cauchy subsequences. -/
theorem exists_cauchySeq_subseq {u : ℕ → loops} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C)
    (hu' : ∀ n, ‖loopDeriv (u n)‖ ≤ C) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ) := by
  let g : ℕ → BoundedContinuousFunction (Icc (0 : ℝ) 1) ℂ := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => (u n : ℝ → ℂ) t, (contDiff_loop (u n)).continuous.comp continuous_subtype_val⟩
  have hA : IsCompact (closure (range g)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 (4 * C))
      (isCompact_closedBall _ _) _ (fun f t ⟨n, hn⟩ => ?_) ?_
    · rw [← hn, mem_closedBall_zero_iff]
      exact (norm_apply_le (u n) t).trans (by linarith [hu n, hu' n])
    · refine Metric.equicontinuous_of_continuity_modulus
        (fun r => (C ^ 2 + 1) / 2 * √r) ?_ _ fun t s f => ?_
      · simpa using ((Real.continuous_sqrt.const_mul ((C ^ 2 + 1) / 2)).tendsto 0)
      · obtain ⟨n, hn⟩ := f.2
        rw [← hn, dist_eq_norm]
        exact norm_sub_le_sqrt (pow_le_pow_left₀ (norm_nonneg _) (hu' n) 2) s.2 t.2
  obtain ⟨G, -, φ, hφ, hlim⟩ := hA.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨φ, hφ, Metric.cauchySeq_iff'.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => (lt_of_le_of_lt ?_ (half_lt_self hε))⟩
  rw [dist_eq_norm]
  refine norm_le_of_forall_le fun t => ?_
  obtain ⟨s, hs, hst⟩ := (periodic_loop (u (φ n) - u (φ N))).exists_mem_Ico₀ one_pos t
  refine (congrArg norm hst).trans_le (le_trans ?_ (hN n hn).le)
  rw [dist_eq_norm]
  exact (g (φ n) - g (φ N)).norm_coe_le_norm ⟨s, Ico_subset_Icc_self hs⟩

theorem inner_loopProd {A B : ℝ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ ∞ A) (hAp : Function.Periodic A 1)
    (hB : ContDiff ℝ ∞ B) (hBp : Function.Periodic B 1) (h : ∀ t v w, ⟪A t v, w⟫ = ⟪v, B t w⟫)
    (f g : loops) : ⟪loopProd hA hAp f, g⟫ = ⟪f, loopProd hB hBp g⟫ :=
  intervalIntegral.integral_congr fun t _ => h t _ _

/-- Multiplication by `i` on loops. -/
def loopI : Module.End ℝ loops :=
  loopProd (A := fun _ => I • ContinuousLinearMap.id ℝ ℂ) contDiff_const fun _ => rfl

theorem loopI_apply (f : loops) (t : ℝ) : (loopI f : ℝ → ℂ) t = I * (f : ℝ → ℂ) t := rfl

theorem inner_loopI (f g : loops) : ⟪loopI f, g⟫ = -⟪f, loopI g⟫ := by
  rw [← inner_neg_right]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change ⟪I * (f : ℝ → ℂ) t, (g : ℝ → ℂ) t⟫ = ⟪(f : ℝ → ℂ) t, -(I * (g : ℝ → ℂ) t)⟫
  simp only [Complex.inner, map_mul, conj_I, mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re,
    conj_im]
  ring

theorem norm_loopI (f : loops) : ‖loopI f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_integral, norm_sq_eq_integral]
  refine intervalIntegral.integral_congr fun t _ => congrArg (· ^ 2) ?_
  rw [loopI_apply, norm_mul, norm_I, one_mul]

theorem loopI_loopI (f : loops) : loopI (loopI f) = -f := Subtype.ext <| funext fun t => by
  rw [loopI_apply, loopI_apply, ← mul_assoc, I_mul_I, neg_one_mul]
  rfl

theorem loopDeriv_loopI (f : loops) : loopDeriv (loopI f) = loopI (loopDeriv f) :=
  Subtype.ext <| funext fun t => deriv_const_mul I (differentiable_loop f t)

variable {S : ℝ → ℂ →L[ℝ] ℂ} (hS : IsSymmetricLoop S)

/-- The operator by its terms. -/
theorem loopOperator_eq (f : loops) :
    loopOperator hS f = -loopI (loopDeriv f) - loopProd hS.contDiff hS.periodic f :=
  Subtype.ext <| funext fun t => by
    rw [loopOperator_apply, neg_mul]
    rfl

theorem isSymmetric_loopOperator : (loopOperator hS).IsSymmetric := fun f g => by
  rw [loopOperator_eq, loopOperator_eq, inner_sub_left, inner_sub_right, inner_neg_left,
    inner_neg_right, inner_loopI, inner_loopDeriv, loopDeriv_loopI,
    inner_loopProd _ _ hS.contDiff hS.periodic hS.inner_apply, neg_neg]

theorem norm_loopDeriv_le {C : ℝ} (hC : ∀ f, ‖loopProd hS.contDiff hS.periodic f‖ ≤ C * ‖f‖)
    (f : loops) : ‖loopDeriv f‖ ≤ ‖loopOperator hS f‖ + C * ‖f‖ := by
  have h : ‖loopDeriv f‖ = ‖loopOperator hS f + loopProd hS.contDiff hS.periodic f‖ := by
    rw [loopOperator_eq, sub_add_cancel, norm_neg, norm_loopI]
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add_right (hC f) _)

/-- Solutions of `y' = y - h` are bounded by `h`. -/
theorem norm_le_of_loopDeriv_eq {y h : loops} (hy : loopDeriv y = y - h) : ‖y‖ ≤ ‖h‖ := by
  have h0 := inner_loopDeriv y y
  rw [hy, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm y h] at h0
  have h1 := real_inner_le_norm y h
  by_contra hc
  nlinarith [norm_nonneg h, not_le.1 hc]

theorem norm_apply_le_of_loopDeriv_eq {y h : loops} (hy : loopDeriv y = y - h) (t : ℝ) :
    ‖(y : ℝ → ℂ) t‖ ≤ 6 * ‖h‖ := by
  have h1 := norm_le_of_loopDeriv_eq hy
  have h2 : ‖loopDeriv y‖ ≤ ‖y‖ + ‖h‖ := hy ▸ norm_sub_le y h
  linarith [norm_apply_le y t]

/-- A Cauchy sequence that tends to zero weakly tends to zero. -/
theorem tendsto_zero_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ℕ → E} (hz : CauchySeq z) (h : ∀ v, Tendsto (fun n => ⟪z n, v⟫) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hz (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (h (z N)) (ε ^ 2 / 2) (by positivity)
  refine ⟨max N M, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have h2 := hM n (le_of_max_le_right hn)
  rw [dist_zero_right] at h2 ⊢
  rw [dist_eq_norm] at h1
  have h3 : ‖z n‖ ^ 2 = ⟪z n, z n - z N⟫ + ⟪z n, z N⟫ := by
    rw [← inner_add_right, sub_add_cancel, real_inner_self_eq_norm_sq]
  have h4 := real_inner_le_norm (z n) (z n - z N)
  have h5 := (le_abs_self _).trans_lt h2
  by_contra hc
  nlinarith [norm_nonneg (z n), norm_nonneg (z n - z N), not_lt.1 hc]

/-- A solution of a linear equation with smooth coefficients is smooth. -/
theorem contDiff_of_hasDerivAt_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ → E →L[ℝ] E} (hM : ContDiff ℝ ∞ M) {y : ℝ → E} (hy : ∀ t, HasDerivAt y (M t (y t)) t) :
    ContDiff ℝ ∞ y := by
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hy t).continuousAt)
  | succ n ih =>
    refine (contDiff_succ_iff_deriv (n := n)).2 ⟨fun t => (hy t).differentiableAt,
      fun h => by simp at h, ?_⟩
    rw [funext fun t => (hy t).deriv]
    exact (contDiff_infty.1 hM n).clm_apply ih

/-- A weak solution of `-i u' = A u` that is a limit of loops is a loop. -/
theorem exists_tendsto_of_weak {A : ℝ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ ∞ A)
    (hp : Function.Periodic A 1) {u : ℕ → loops} (hu : CauchySeq u)
    (hw : ∀ v, Tendsto (fun n => ⟪loopI (u n), loopDeriv v⟫ - ⟪loopProd hA hp (u n), v⟫) atTop
      (𝓝 0)) : ∃ a, Tendsto u atTop (𝓝 a) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_loopProd_le hA hp
  choose G hG using fun h : loops => exists_loopDeriv_eq one_ne_zero (-h)
  simp only [one_smul, ← sub_eq_add_neg] at hG
  have hGs : ∀ g h, loopDeriv (G g - G h) = G g - G h - (g - h) := fun g h => by
    rw [map_sub, hG, hG, sub_sub_sub_comm]
  set P : Module.End ℝ loops := -loopI - loopProd hA hp with hP
  have hPn : ∀ f, ‖P f‖ ≤ (1 + K) * ‖f‖ := fun f => by
    have h1 : P f = -loopI f - loopProd hA hp f := rfl
    rw [h1]
    exact (norm_sub_le _ _).trans (by rw [norm_neg, norm_loopI]; linarith [hK f])
  obtain ⟨b, hb0, hb, hb'⟩ := cauchySeq_iff_le_tendsto_0.1 hu
  simp only [dist_eq_norm] at hb
  -- the weak equation says that `z` tends to zero
  set y : ℕ → loops := fun n => G (P (u n)) with hy
  set z : ℕ → loops := fun n => loopI (u n) + y n with hz
  have hPu : ∀ n m, ‖P (u n) - P (u m)‖ ≤ (1 + K) * ‖u n - u m‖ := fun n m => by
    rw [← map_sub]
    exact hPn _
  have hzc : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0 (fun n => (2 + K) * b n) (fun n m N hn hm => ?_)
      (by simpa using hb'.const_mul (2 + K))
    have h1 : z n - z m = loopI (u n - u m) + (y n - y m) := by
      simp only [hz, map_sub]
      abel
    rw [dist_eq_norm, h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_loopI]
    have h2 := (norm_le_of_loopDeriv_eq (hGs (P (u n)) (P (u m)))).trans (hPu n m)
    nlinarith [hb n m N hn hm]
  have hzw : ∀ g, Tendsto (fun n => ⟪z n, g⟫) atTop (𝓝 0) := fun g => by
    obtain ⟨v, hv⟩ := exists_loopDeriv_eq (neg_ne_zero.2 one_ne_zero) g
    refine (hw v).congr fun n => ?_
    have h1 : g = loopDeriv v + v := by rw [hv, neg_one_smul]; abel
    have h2 := inner_loopDeriv (y n) v
    have h3 : loopDeriv (y n) = y n - P (u n) := hG _
    have h4 : P (u n) = -loopI (u n) - loopProd hA hp (u n) := rfl
    rw [h3, h4, inner_sub_left, inner_sub_left, inner_neg_left] at h2
    rw [h1, hz, inner_add_left, inner_add_right, inner_add_right]
    linarith
  have hz0 := tendsto_zero_of_inner hzc hzw
  -- the limit
  have hyc : ∀ n m t, ‖(y n : ℝ → ℂ) t - (y m : ℝ → ℂ) t‖ ≤ 6 * ((1 + K) * ‖u n - u m‖) :=
    fun n m t => (norm_apply_le_of_loopDeriv_eq (hGs _ _) t).trans
      (mul_le_mul_of_nonneg_left (hPu n m) (by norm_num))
  have hyb : ∀ n m N t, N ≤ n → N ≤ m →
      ‖(y n : ℝ → ℂ) t - (y m : ℝ → ℂ) t‖ ≤ 6 * ((1 + K) * b N) := fun n m N t hn hm =>
    (hyc n m t).trans (by gcongr; exact hb n m N hn hm)
  have hb6 : Tendsto (fun n => 6 * ((1 + K) * b n)) atTop (𝓝 0) := by
    simpa using (hb'.const_mul (1 + K)).const_mul 6
  have hlim : ∀ t, ∃ Y, Tendsto (fun n => (y n : ℝ → ℂ) t) atTop (𝓝 Y) := fun t =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 _
      (fun n m N hn hm => (dist_eq_norm _ _).trans_le (hyb n m N t hn hm)) hb6)
  choose Y hY using hlim
  have hYb : ∀ n t, ‖(y n : ℝ → ℂ) t - Y t‖ ≤ 6 * ((1 + K) * b n) := fun n t =>
    le_of_tendsto (tendsto_const_nhds.sub (hY t)).norm
      ((eventually_ge_atTop n).mono fun m hm => hyb n m n t le_rfl hm)
  -- it is differentiable
  obtain ⟨L, hL⟩ := exists_norm_le_of_periodic hA.continuous hp
  set x : ℕ → loops := fun n => G (P (loopI (y n))) with hx
  have hxy : ∀ n t, ‖(x n : ℝ → ℂ) t - (y n : ℝ → ℂ) t‖ ≤ 6 * ((1 + K) * ‖z n‖) := fun n t => by
    refine (norm_apply_le_of_loopDeriv_eq (hGs _ _) t).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h1 : loopI (y n) - u n = loopI (z n) := by
      simp only [hz, map_add, loopI_loopI]
      abel
    rw [← map_sub, h1, ← norm_loopI (z n)]
    exact hPn _
  have hxd : ∀ n t, HasDerivAt (x n : ℝ → ℂ) ((x n : ℝ → ℂ) t - (y n : ℝ → ℂ) t +
      A t (I * (y n : ℝ → ℂ) t)) t := fun n t => by
    have h1 := hasDerivAt_loop (x n) t
    have h2 : loopDeriv (x n) = x n - P (loopI (y n)) := hG _
    have h3 : P (loopI (y n)) = -loopI (loopI (y n)) - loopProd hA hp (loopI (y n)) := rfl
    rw [h2, h3, loopI_loopI, neg_neg, ← sub_add] at h1
    exact h1
  have hz6 : Tendsto (fun n => 6 * ((1 + K) * ‖z n‖)) atTop (𝓝 0) := by
    simpa using (hz0.norm.const_mul (1 + K)).const_mul 6
  have hYd : ∀ t, HasDerivAt Y (A t (I * Y t)) t := by
    refine hasDerivAt_of_tendstoUniformly (l := atTop) (f := fun n => (x n : ℝ → ℂ))
      (Metric.tendstoUniformly_iff.2 fun ε hε => ?_) (Eventually.of_forall hxd) fun t => ?_
    · have h0 : Tendsto (fun n => 6 * ((1 + K) * ‖z n‖) + L * (6 * ((1 + K) * b n))) atTop
          (𝓝 0) := by simpa using hz6.add (hb6.const_mul L)
      filter_upwards [h0.eventually_lt_const hε] with n hn t
      rw [dist_comm, dist_eq_norm]
      refine lt_of_le_of_lt ?_ hn
      rw [add_sub_assoc, ← map_sub, ← mul_sub]
      refine (norm_add_le _ _).trans (add_le_add (hxy n t) (((A t).le_opNorm _).trans ?_))
      rw [norm_mul, norm_I, one_mul]
      exact mul_le_mul (hL t) (hYb n t) (norm_nonneg _) ((norm_nonneg _).trans (hL t))
    · have h1 := (squeeze_zero_norm (fun n => hxy n t) hz6).add (hY t)
      simpa using h1
  have hYs : ContDiff ℝ ∞ Y := contDiff_of_hasDerivAt_clm
    (M := fun t => (A t).comp (I • ContinuousLinearMap.id ℝ ℂ)) (hA.clm_comp contDiff_const) hYd
  have hYp : Function.Periodic Y 1 := fun t => tendsto_nhds_unique (hY (t + 1))
    ((hY t).congr fun n => (periodic_loop (y n) t).symm)
  refine ⟨loopI ⟨Y, hYs, hYp⟩, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
    (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hz0.norm.add hb6))⟩
  set w : loops := ⟨Y, hYs, hYp⟩
  have h1 : loopI (u n - loopI w) = z n - (y n - w) := by
    simp only [hz, map_sub, loopI_loopI]
    abel
  rw [← norm_loopI, h1]
  exact (norm_sub_le _ _).trans (add_le_add_right (norm_le_of_forall_le (hYb n)) _)

/-- **The operator of a closed orbit is regular.** -/
theorem regularOperator_loopOperator : RegularOperator (loopOperator hS) where
  isSymmetric := isSymmetric_loopOperator hS
  exists_cauchySeq_subseq C u hu hu' := by
    obtain ⟨K, hK0, hK⟩ := exists_norm_loopProd_le hS.contDiff hS.periodic
    refine exists_cauchySeq_subseq (C := max C (C + K * C))
      (fun n => (hu n).trans (le_max_left _ _))
      fun n => (norm_loopDeriv_le hS hK (u n)).trans (le_trans ?_ (le_max_right _ _))
    exact add_le_add (hu' n) (mul_le_mul_of_nonneg_left (hu n) hK0)
  exists_tendsto μ u hu hw := by
    refine exists_tendsto_of_weak (A := fun t => S t + μ • ContinuousLinearMap.id ℝ ℂ)
      (hS.contDiff.add contDiff_const) (fun t => by dsimp only; rw [hS.periodic t]) hu fun v => ?_
    refine (hw v).congr fun n => ?_
    have h1 : loopProd (A := fun t => S t + μ • ContinuousLinearMap.id ℝ ℂ)
        (hS.contDiff.add contDiff_const) (fun t => by dsimp only; rw [hS.periodic t]) (u n) =
        loopProd hS.contDiff hS.periodic (u n) + μ • u n := rfl
    rw [h1, loopOperator_eq, inner_sub_right, inner_sub_right, inner_neg_right, inner_loopI,
      inner_add_left, inner_loopProd _ _ hS.contDiff hS.periodic hS.inner_apply,
      real_inner_smul_left, real_inner_smul_right]
    ring

end EmbeddedContact.Ends
