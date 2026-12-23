/-
Substitution of a power in many-valued holomorphic functions.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.PowerMap
import Canon.Lemmas.EmbeddedContact.ManyValued.Transfer
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.ManyValued.Transfer.MeasurableLinearApply

/-!
# Substitution of a power

If `y` is a many-valued function on a disc, then so is `x ↦ y (x ^ n)`.

## Main results

* `EmbeddedContact.IsManyValued.exists_pow`: the substitution.
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {N n : ℕ} {K r : ℝ} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

/-- The derivative of the power, as a linear map. -/
private def powDeriv (n : ℕ) (x : ℂ) : ℂ →L[ℝ] ℂ :=
  (n * x ^ (n - 1)) • .id ℝ ℂ

private theorem powDeriv_apply (x v : ℂ) : powDeriv n x v = n * x ^ (n - 1) * v :=
  rfl

private theorem norm_powDeriv_le (x : ℂ) : ‖powDeriv n x‖ ≤ ‖n * x ^ (n - 1)‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun _ => (norm_mul _ _).le

private theorem hasFDerivAt_pow (x : ℂ) :
    HasFDerivAt (fun x : ℂ => x ^ n) (powDeriv n x) x := by
  refine ((hasDerivAt_pow n x).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext v
  simp [powDeriv_apply, mul_comm]

private theorem det_powDeriv (x : ℂ) : |(powDeriv n x).det| = ‖n * x ^ (n - 1)‖ ^ 2 := by
  rw [det_eq_re_im, powDeriv_apply, powDeriv_apply, ← normSq_eq_norm_sq, normSq_apply,
    ← abs_of_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg (_ : ℝ)))]
  simp

/-- The weak equation near a point other than the origin. -/
private theorem IsManyValued.exists_integral_pow_eq_zero (h : IsManyValued K (ball 0 r) g a c y y')
    (hn : n ≠ 0) {x₀ : ℂ} (hx₀ : x₀ ≠ 0) {U : Set ℂ} (hU : U ∈ 𝓝 x₀)
    (hx : x₀ ^ n ∈ ball (0 : ℂ) r) : ∃ W ⊆ U, IsOpen W ∧ x₀ ∈ W ∧ ∀ f : ℂ × ℂ → ℂ, ContDiff ℝ ∞ f →
      HasCompactSupport f → tsupport f ⊆ W ×ˢ univ → ∀ v, ∫ x in W,
        ∑ i, fderiv ℝ f (x, y (x ^ n) i) (v, y' (x ^ n) i (powDeriv n x v)) = 0 := by
  obtain ⟨ρ, F, W, hρ, hF, hW, hxW, hWU, hρr, hFx, hFw⟩ :=
    exists_smooth_root hn hx₀ hU (isOpen_ball.mem_nhds hx)
  refine ⟨W, hWU, hW, hxW, fun f hf hc hs v => ?_⟩
  set A := Prod.fst '' tsupport f
  have hAW : A ⊆ W := by
    rintro - ⟨p, hp, rfl⟩
    exact (hs hp).1
  have hA : IsCompact ((fun x : ℂ => x ^ n) '' A) :=
    (hc.isCompact.image continuous_fst).image (by fun_prop)
  obtain ⟨ρ₁, hρ₁, hAρ⟩ := exists_pos_lt_subset_ball hρ hA.isClosed
    (image_subset_iff.2 fun x hx => (hFx x (hAW hx)).2.1)
  set θ : ContDiffBump (x₀ ^ n) := ⟨ρ₁, (ρ₁ + ρ) / 2, hρ₁.1, left_lt_add_div_two.2 hρ₁.2⟩
  have hθρ : tsupport θ ⊆ ball (x₀ ^ n) ρ := by
    rw [θ.tsupport_eq]
    exact closedBall_subset_ball (by simp only [θ]; exact add_div_two_lt_right.2 hρ₁.2)
  have hθ1 : ∀ w ∈ ball (x₀ ^ n) ρ₁, θ w = 1 := fun w hw =>
    θ.one_of_mem_closedBall (ball_subset_closedBall hw)
  have hθf : ∀ w z, fderiv ℝ θ w = 0 ∨ f (F w, z) = 0 := fun w z => by
    by_cases h1 : w ∈ ball (x₀ ^ n) ρ₁
    · left
      have h2 : θ =ᶠ[𝓝 w] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds h1] with z hz using hθ1 z hz
      rw [h2.fderiv_eq]
      simp
    by_cases h2 : w ∈ ball (x₀ ^ n) ρ
    · right
      refine image_eq_zero_of_notMem_tsupport fun h3 => h1 (hAρ ⟨F w, ⟨_, h3, rfl⟩, (hFw w h2).2⟩)
    · exact .inl (fderiv_of_notMem_tsupport ℝ fun h => h2 (hθρ h))
  have h1 := h.integral_comp_eq_zero measurableSet_ball hF hf hc θ.contDiff θ.hasCompactSupport
    (hθρ.trans hρr) hθf v
  have himg : (fun x : ℂ => x ^ n) '' W = ball (x₀ ^ n) ρ :=
    Subset.antisymm (image_subset_iff.2 fun x hx => (hFx x hx).2.1) fun w hw =>
      ⟨F w, (hFw w hw).1, (hFw w hw).2⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hρr fun w hw => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hw.2 (hθρ h), ofReal_zero, zero_mul], ← himg,
    integral_image_eq_integral_abs_det_fderiv_smul volume hW.measurableSet
      (f' := fun x => powDeriv n x) (fun x _ => ?_) fun x hx z hz h => ?_] at h1
  · rw [← h1]
    refine setIntegral_congr_fun hW.measurableSet fun x hx => ?_
    obtain ⟨hx0, hxρ, hFx'⟩ := hFx x hx
    by_cases hxA : x ∈ A
    · set p : ℂ := n * x ^ (n - 1)
      have hp : p ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ hx0)
      have hL : ∀ u, fderiv ℝ F (x ^ n) u = p⁻¹ * u := fun u => by
        have h2 : (fun x => F (x ^ n)) =ᶠ[𝓝 x] id := by
          filter_upwards [hW.mem_nhds hx] with z hz using (hFx z hz).2.2
        have h3 := ((hF.differentiable (by simp) (x ^ n)).hasFDerivAt.comp x
          (hasFDerivAt_pow (n := n) x)).unique ((hasFDerivAt_id x).congr_of_eventuallyEq h2)
        have h4 := congrArg (fun T : ℂ →L[ℝ] ℂ => T (p⁻¹ * u)) h3
        simp only [ContinuousLinearMap.comp_apply, powDeriv_apply] at h4
        rwa [mul_inv_cancel_left₀ hp] at h4
      have hadj : adjugate (fderiv ℝ F (x ^ n)) v = conj p⁻¹ * v := by
        rw [adjugate, hL, hL]
        generalize p⁻¹ = q
        apply Complex.ext <;> simp <;> ring
      simp only [hθ1 _ (hAρ ⟨x, hxA, rfl⟩), hFx', ofReal_one, one_mul, hadj, hL, det_powDeriv,
        Finset.smul_sum, ← map_smul, Prod.smul_mk]
      have h3 : ((‖p‖ ^ 2 : ℝ) : ℂ) = p * conj p := by
        rw [mul_conj, normSq_eq_norm_sq]
      have hp' : conj p ≠ 0 := (map_ne_zero _).2 hp
      have h4 : (‖p‖ ^ 2 : ℝ) • (conj p⁻¹ * v) = powDeriv n x v := by
        rw [real_smul, h3, map_inv₀, mul_assoc, mul_inv_cancel_left₀ hp']
        rfl
      have h5 : (‖p‖ ^ 2 : ℝ) • (p⁻¹ * (conj p⁻¹ * v)) = v := by
        rw [real_smul, h3, map_inv₀]
        field_simp
      rw [h4, h5]
    · have h2 : ∀ z, fderiv ℝ f (x, z) = 0 := fun z =>
        fderiv_of_notMem_tsupport ℝ fun h => hxA ⟨_, h, rfl⟩
      simp [hFx', h2]
  · exact (hasFDerivAt_pow x).hasFDerivWithinAt
  · rw [← (hFx x hx).2.2, ← (hFx z hz).2.2]
    exact congrArg F h

/-- The almost complex structure after the substitution. -/
private theorem IsFibred.exists_pow (h : IsFibred K g a c) (hn : n ≠ 0) :
    ∃ a₁ c₁ : ℂ → ℂ → ℂ →L[ℝ] ℂ, IsFibred (K + 1) (fun x => g (x ^ n) * ‖n * x ^ (n - 1)‖) a₁ c₁ ∧
      (∀ x z v, x ≠ 0 → powDeriv n x (a₁ x z v) = a (x ^ n) z (powDeriv n x v)) ∧
        ∀ x z v, c₁ x z v = c (x ^ n) z (powDeriv n x v) := by
  classical
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.norm_le 0 0)
  set p : ℂ → ℂ := fun x => n * x ^ (n - 1)
  have hp : ∀ x, x ≠ 0 → p x ≠ 0 := fun x hx =>
    mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ hx)
  set a₁ : ℂ → ℂ → ℂ →L[ℝ] ℂ := fun x z =>
    if x = 0 then I • .id ℝ ℂ else (p x)⁻¹ • (a (x ^ n) z).comp (powDeriv n x)
  have h0 : ∀ z v, a₁ 0 z v = I * v := fun z v => by simp [a₁]
  have h1 : ∀ x, x ≠ 0 → ∀ z v, a₁ x z v = (p x)⁻¹ * a (x ^ n) z (p x * v) := fun x hx z v => by
    simp only [a₁, if_neg hx]
    rfl
  have hMp : ∀ x, x ≠ 0 → ∀ L : ℂ →L[ℝ] ℂ, ‖(p x)⁻¹ • L.comp (powDeriv n x)‖ ≤ ‖L‖ :=
    fun x hx L => by
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (hp x hx)), mul_comm]
      exact (L.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (norm_powDeriv_le x) (norm_nonneg L))
  refine ⟨a₁, fun x z => (c (x ^ n) z).comp (powDeriv n x), ⟨fun z v => ?_, fun z v => ?_,
    fun x z v => ?_, fun x z v hv => ?_, fun x z => ?_, fun x z w => ?_, fun x z w => ?_⟩,
    fun x z v hx => ?_, fun x z v => rfl⟩
  · have h2 : (fun x => a₁ x z v) =
        fun x => if x = 0 then I * v else (p x)⁻¹ * a (x ^ n) z (p x * v) := by
      ext x
      split_ifs with hx
      · rw [hx, h0]
      · exact h1 x hx z v
    rw [h2]
    refine Measurable.ite (measurableSet_singleton 0) measurable_const (Measurable.mul (by fun_prop)
      (measurable_linear_apply (fun v => (h.measurable_left z v).comp (by fun_prop)) (by fun_prop)))
  · exact measurable_linear_apply (A := fun x => c (x ^ n) z) (u := fun x => p x * v)
      (fun v => (h.measurable_right z v).comp (by fun_prop)) (by fun_prop)
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [h0, h0]
      linear_combination v * I_sq
    · rw [h1 x hx, h1 x hx, mul_inv_cancel_left₀ (hp x hx), h.apply_apply, mul_neg,
        inv_mul_cancel_left₀ (hp x hx)]
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [h0, mul_left_comm, ← normSq_eq_conj_mul_self]
      simpa using normSq_pos.2 hv
    · have h2 := h.pos (x ^ n) z (p x * v) (mul_ne_zero (hp x hx) hv)
      have h3 : conj v * ((p x)⁻¹ * a (x ^ n) z (p x * v)) =
          ((normSq (p x))⁻¹ : ℝ) * (conj (p x * v) * a (x ^ n) z (p x * v)) := by
        rw [inv_def, map_mul conj (p x) v]
        ring
      rw [h1 x hx, h3, im_ofReal_mul]
      exact mul_pos (inv_pos.2 (normSq_pos.2 (hp x hx))) h2
  · rcases eq_or_ne x 0 with rfl | hx
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [h0, norm_mul, norm_I]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) (norm_nonneg v)
    · simp only [a₁, if_neg hx]
      exact (hMp x hx _).trans ((h.norm_le _ _).trans (le_add_of_nonneg_right zero_le_one))
  · rcases eq_or_ne x 0 with rfl | hx
    · simp only [a₁, if_true, sub_self, norm_zero]
      positivity
    · simp only [a₁, if_neg hx]
      have h2 : (p x)⁻¹ • (a (x ^ n) z).comp (powDeriv n x) -
          (p x)⁻¹ • (a (x ^ n) w).comp (powDeriv n x) =
            (p x)⁻¹ • (a (x ^ n) z - a (x ^ n) w).comp (powDeriv n x) := by
        ext v
        simp [mul_sub]
      rw [h2]
      exact (hMp x hx _).trans ((h.norm_sub_le _ _ _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
  · rw [← ContinuousLinearMap.sub_comp, mul_right_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (h.norm_sub_le_mul _ _ _)
      (norm_powDeriv_le x) (norm_nonneg _) ((norm_nonneg _).trans (h.norm_sub_le_mul _ _ _)))
  · rw [h1 x hx]
    exact mul_inv_cancel_left₀ (hp x hx) _

/-- Powers of numbers of norm at most one. -/
private theorem norm_pow_sub_pow_le {w z : ℂ} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖w ^ n - z ^ n‖ ≤ n * ‖w - z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : w ^ (n + 1) - z ^ (n + 1) = w * (w ^ n - z ^ n) + (w - z) * z ^ n := by ring
    have h2 : ‖w * (w ^ n - z ^ n)‖ ≤ n * ‖w - z‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans ih
    have h3 : ‖(w - z) * z ^ n‖ ≤ ‖w - z‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
    rw [h1]
    push_cast
    linarith [norm_add_le (w * (w ^ n - z ^ n)) ((w - z) * z ^ n)]

/-- The energy after the substitution. -/
private theorem lintegral_pow_le (hr1 : r ≤ 1) (hn : n ≠ 0) {δ : ℝ} (he : ∀ x s, 0 < s →
      ∫⁻ w in ball 0 r ∩ ball x s, ENNReal.ofReal (g w ^ 2) ≤ ENNReal.ofReal (K * s ^ δ))
    (x : ℂ) {s : ℝ} (hs : 0 < s) : ∫⁻ w in ball 0 r ∩ ball x s,
      ENNReal.ofReal ((g (w ^ n) * ‖n * w ^ (n - 1)‖) ^ 2) ≤
        ENNReal.ofReal (n * K * (2 * n) ^ δ * s ^ δ) := by
  rcases (ball 0 r ∩ ball x s).eq_empty_or_nonempty with h0 | ⟨w₀, hw₀, hw₀x⟩
  · simp [h0]
  have hn' : (0 : ℝ) < n := by positivity
  have hball : ∀ w ∈ ball (0 : ℂ) r, ‖w‖ ≤ 1 := fun w hw =>
    (mem_ball_zero_iff.1 hw).le.trans hr1
  have h1 : ∀ w ∈ ball 0 r ∩ ball x s, w ^ n ∈ ball 0 r ∩ ball (w₀ ^ n) (2 * n * s) := by
    refine fun w hw => ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_pow]
      exact (pow_le_of_le_one (norm_nonneg w) (hball w hw.1) hn).trans_lt
        (mem_ball_zero_iff.1 hw.1)
    · have h2 : ‖w - w₀‖ < 2 * s := by
        rw [← dist_eq_norm]
        linarith [dist_triangle_right w w₀ x, mem_ball.1 hw.2, mem_ball.1 hw₀x]
      rw [mem_ball, dist_eq_norm]
      refine (norm_pow_sub_pow_le (hball w hw.1) (hball w₀ hw₀) n).trans_lt ?_
      rw [mul_comm (2 : ℝ), mul_assoc]
      exact mul_lt_mul_of_pos_left h2 hn'
  calc _ = ∫⁻ w in ball 0 r ∩ ball x s, ENNReal.ofReal (‖n * w ^ (n - 1)‖ ^ 2) *
        ENNReal.ofReal (g (w ^ n) ^ 2) := by
        congr with w
        rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, mul_comm]
    _ ≤ n * ∫⁻ w in ball 0 r ∩ ball (w₀ ^ n) (2 * n * s), ENNReal.ofReal (g w ^ 2) :=
        lintegral_comp_pow_le hn (fun w => ENNReal.ofReal (g w ^ 2))
          (measurableSet_ball.inter measurableSet_ball) h1
    _ ≤ n * ENNReal.ofReal (K * (2 * n * s) ^ δ) := by
        gcongr
        exact he _ _ (by positivity)
    _ = _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le,
          Real.mul_rpow (by positivity) hs.le]
        ring_nf

/-- **Substitution of a power** for the variable. -/
theorem IsManyValued.exists_pow (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r)
    (hr1 : r ≤ 1) {n : ℕ} (hn : 0 < n) : ∃ (K₁ : ℝ) (g₁ : ℂ → ℝ) (a₁ c₁ : ℂ → ℂ → ℂ →L[ℝ] ℂ)
      (y₁' : ℂ → Fin N → ℂ →L[ℝ] ℂ),
      IsManyValued K₁ (ball 0 r) g₁ a₁ c₁ (fun x => y (x ^ n)) y₁' := by
  obtain ⟨δ, hδ, he⟩ := h.exists_integral_le
  obtain ⟨a₁, c₁, hf, ha, hc⟩ := h.isFibred.exists_pow hn.ne'
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.isFibred.norm_le 0 0)
  set K₁ := K + 1 + n * K * (2 * n) ^ δ
  set g₁ : ℂ → ℝ := fun x => g (x ^ n) * ‖n * x ^ (n - 1)‖
  set y₁' : ℂ → Fin N → ℂ →L[ℝ] ℂ := fun x i => (y' (x ^ n) i).comp (powDeriv n x)
  have hmaps : MapsTo (fun x : ℂ => x ^ n) (ball 0 r) (ball 0 r) := fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg x) (hx.le.trans hr1) hn.ne').trans_lt hx
  have hq := (quasiMeasurePreserving_pow hn.ne').restrict hmaps
  have hf₁ : IsFibred K₁ g₁ a₁ c₁ := hf.mono (le_add_of_nonneg_right (by positivity))
  have hg₁ : Measurable g₁ := (h.measurable_bound.comp (by fun_prop)).mul (by fun_prop)
  have hcont : ∀ φ : ℂ → ℂ, Continuous φ →
      ContinuousOn (fun x => ∑ i, φ (y (x ^ n) i)) (ball 0 r) := fun φ hφ =>
    (h.continuousOn φ hφ).comp (by fun_prop) hmaps
  have hmeas : ∀ φ : ℂ → (ℂ →L[ℝ] ℂ) → ℂ, (Continuous fun p : ℂ × (ℂ →L[ℝ] ℂ) => φ p.1 p.2) →
      AEStronglyMeasurable (fun x => ∑ i, φ (y (x ^ n) i) (y₁' x i))
        (volume.restrict (ball 0 r)) := fun φ hφ => by
    have h1 : ∀ φ : ℂ → (ℂ →L[ℝ] ℂ) → ℂ, (Continuous fun p : ℂ × (ℂ →L[ℝ] ℂ) => φ p.1 p.2) →
        AEStronglyMeasurable (fun x => ∑ i, φ (y (x ^ n) i) (y' (x ^ n) i))
          (volume.restrict (ball 0 r)) := fun φ hφ =>
      (h.measurable φ hφ).comp_quasiMeasurePreserving hq
    have h2 : Continuous fun p : ℂ × ℂ × (ℂ →L[ℝ] ℂ) => (p.2.1, p.2.2.comp (p.1 • .id ℝ ℂ)) := by
      fun_prop
    exact aestronglyMeasurable_sum h1 (m := fun x : ℂ => (n : ℂ) * x ^ (n - 1)) (by fun_prop)
      (H := fun p z L => φ z (L.comp (p • ContinuousLinearMap.id ℝ ℂ))) (hφ.comp h2)
  have hap : ∀ᵐ x, x ∈ ball 0 r → ∀ i v, y₁' x i (a₁ x (y (x ^ n) i) v) =
      I * y₁' x i v + c₁ x (y (x ^ n) i) v := by
    filter_upwards [(quasiMeasurePreserving_pow hn.ne').ae h.apply_eq, Measure.ae_ne volume 0]
      with x hx hx0 hxr i v
    simp only [y₁', ContinuousLinearMap.comp_apply]
    rw [ha _ _ _ hx0, hc]
    exact hx (hmaps hxr) i _
  have hn₁ : ∀ᵐ x, x ∈ ball 0 r → ∀ i, ‖y₁' x i‖ ≤ g₁ x := by
    filter_upwards [(quasiMeasurePreserving_pow hn.ne').ae h.norm_le] with x hx hxr i
    have h1 := hx (hmaps hxr) i
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul h1 (norm_powDeriv_le x) (norm_nonneg _) ((norm_nonneg _).trans h1))
  have he₁ : ∀ x s, 0 < s → ∫⁻ w in ball 0 r ∩ ball x s, ENNReal.ofReal (g₁ w ^ 2) ≤
      ENNReal.ofReal (K₁ * s ^ δ) := fun x s hs =>
    (lintegral_pow_le hr1 hn.ne' he x hs).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)))
  have he' : ∀ {W}, W ⊆ ball (0 : ℂ) r → ∃ δ : ℝ, 0 < δ ∧ ∀ x s, 0 < s →
      ∫⁻ w in W ∩ ball x s, ENNReal.ofReal (g₁ w ^ 2) ≤ ENNReal.ofReal (K₁ * s ^ δ) := fun hW =>
    ⟨δ, hδ, fun x s hs => (lintegral_mono_set (inter_subset_inter_left _ hW)).trans (he₁ x s hs)⟩
  refine ⟨K₁, g₁, a₁, c₁, y₁', of_diff_singleton (of_locally (isOpen_ball.sdiff isClosed_singleton)
    hf₁ hg₁ (he' sdiff_subset) fun x₀ hx₀ => ?_) fun φ hφ => hcont φ hφ 0 (mem_ball_self hr)⟩
  obtain ⟨W, hWU, hW, hxW, hint⟩ := h.exists_integral_pow_eq_zero hn.ne' hx₀.2
    ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hx₀) (hmaps hx₀.1)
  have hWr := hWU.trans sdiff_subset
  exact ⟨W, hW, hxW, hWU, hf₁, fun φ hφ => (hcont φ hφ).mono hWr,
    fun φ hφ => (hmeas φ hφ).mono_measure (Measure.restrict_mono hWr le_rfl), hint,
    hap.mono fun x hx hxW => hx (hWr hxW), hn₁.mono fun x hx hxW => hx (hWr hxW), hg₁, he' hWr⟩

end EmbeddedContact
