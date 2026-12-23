/-
Changes of parameter which follow a clock at one end of a segment.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Order.Monotone.Union

/-!
# Changes of parameter which follow a clock at one end of a segment

A clock `κ` on `(0, ε)` with positive derivative that tends to `0` at `0` need not extend smoothly
to `0`.  An increasing change of parameter, smooth away from `0` and the identity away from a
short interval after `0`, turns it into a linear function near `0`.

## Main results

* `Real.exists_clock_left`: the change of parameter at the left end.
* `Real.exists_clock_right`: its mirror image at the right end.
* `Real.exists_clock_ends`: changes of parameter at both ends.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Real

/-- **Following a clock at the left end.**  The function `θ` is increasing, smooth with positive
derivative away from `0`, the identity outside `(0, 1/3)`, and near `0` the clock read after it is
linear. -/
theorem exists_clock_left {κ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hκ : ContDiffOn ℝ ∞ κ (Ioo 0 ε))
    (hd : ∀ τ ∈ Ioo 0 ε, 0 < deriv κ τ) (hpos : ∀ τ ∈ Ioo 0 ε, 0 < κ τ)
    (hlim : Tendsto κ (𝓝[>] 0) (𝓝 0)) :
    ∃ (c a : ℝ) (θ : ℝ → ℝ), 0 < c ∧ 0 < a ∧ a < 1 / 3 ∧ Continuous θ ∧ StrictMono θ ∧
      ContDiffOn ℝ ∞ θ {0}ᶜ ∧ (∀ t ≠ 0, 0 < deriv θ t) ∧
      (∀ t, t ∉ Ioo (0 : ℝ) (1 / 3) → θ t = t) ∧
      ∀ t ∈ Ioo (0 : ℝ) a, θ t ∈ Ioo (0 : ℝ) ε ∧ κ (θ t) = c * t := by
  have hmono : StrictMonoOn κ (Ioo 0 ε) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hκ.continuousOn fun τ hτ => by
      rw [interior_Ioo] at hτ
      exact hd τ hτ
  have hbij : ∀ τ ∈ Ioo 0 ε, Bijective (fderiv ℝ κ τ) := fun τ hτ => by
    have e : ∀ x, fderiv ℝ κ τ x = x * deriv κ τ := fun x => fderiv_eq_deriv_mul.trans (mul_comm _ _)
    refine ⟨fun x y h => ?_, fun y => ⟨y / deriv κ τ, ?_⟩⟩
    · rw [e, e] at h
      exact mul_right_cancel₀ (hd τ hτ).ne' h
    · rw [e, div_mul_cancel₀ _ (hd τ hτ).ne']
  obtain ⟨hopen, hg⟩ :=
    Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_Ioo hκ hmono.injOn hbij
  set g := invFunOn κ (Ioo 0 ε) with hgdef
  -- a bound on the values of the inverse
  set m := min (ε / 2) (1 / 8) with hm
  have hmε : m ∈ Ioo 0 ε :=
    ⟨lt_min (half_pos hε) (by norm_num), (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  set b := κ m with hb
  have hb0 : 0 < b := hpos m hmε
  have hsol : ∀ u ∈ Ioo 0 b, g u ∈ Ioo 0 m ∧ κ (g u) = u := fun u hu => by
    obtain ⟨τ₀, hτ₀u, hτ₀⟩ := ((hlim.eventually_lt_const hu.1).and
      (Ioo_mem_nhdsGT hmε.1)).exists
    obtain ⟨τ, hτ, hτu⟩ := intermediate_value_Ioo hτ₀.2.le
      (hκ.continuousOn.mono (Icc_subset_Ioo hτ₀.1 hmε.2)) ⟨hτ₀u, hu.2⟩
    have hτI : τ ∈ Ioo 0 ε := ⟨hτ₀.1.trans hτ.1, hτ.2.trans hmε.2⟩
    rw [hgdef, ← hτu, hmono.injOn.leftInvOn_invFunOn hτI]
    exact ⟨⟨hτI.1, hτ.2⟩, rfl⟩
  have hsub : Ioo 0 b ⊆ κ '' Ioo 0 ε := fun u hu =>
    ⟨g u, ⟨(hsol u hu).1.1, (hsol u hu).1.2.trans hmε.2⟩, (hsol u hu).2⟩
  have hgd : ∀ u ∈ Ioo 0 b, HasDerivAt g (deriv κ (g u))⁻¹ u := fun u hu => by
    have hI : g u ∈ Ioo 0 ε := ⟨(hsol u hu).1.1, (hsol u hu).1.2.trans hmε.2⟩
    refine HasDerivAt.of_local_left_inverse
      (hg.continuousOn.continuousAt (hopen.mem_nhds (hsub hu)))
      ((hκ.contDiffAt (isOpen_Ioo.mem_nhds hI)).differentiableAt (by simp)).hasDerivAt
      (hd _ hI).ne' ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (hsol v hv).2
  -- the blending
  set c := 2 * b with hc
  have hc0 : 0 < c := by positivity
  have hct : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), c * t ∈ Ioo 0 b := fun t ht =>
    ⟨mul_pos hc0 ht.1, by rw [hc]; nlinarith [ht.2]⟩
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (2 - 8 * t) with hχdef
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hχ1 : ∀ t ≤ (1 : ℝ) / 8, χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hχ0 : ∀ t, (1 : ℝ) / 4 ≤ t → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχd : ∀ t, deriv χ t ≤ 0 := by
    have hanti : Antitone χ := fun s t hst =>
      Real.smoothTransition.monotone (by linarith)
    exact fun t => hanti.deriv_nonpos
  set θ : ℝ → ℝ := fun t => if t ≤ 0 then t else χ t * g (c * t) + (1 - χ t) * t with hθdef
  have hθid : ∀ t, t ∉ Ioo (0 : ℝ) (1 / 4) → θ t = t := fun t ht => by
    rcases le_or_gt t 0 with h | h
    · simp [hθdef, h]
    · have : (1 : ℝ) / 4 ≤ t := not_lt.1 fun h' => ht ⟨h, h'⟩
      simp [hθdef, not_le.2 h, hχ0 t this]
  -- the derivative away from the end
  have hθd : ∀ t ≠ 0, ContDiffAt ℝ ∞ θ t ∧ ∃ d > 0, HasDerivAt θ d t := by
    intro t ht
    rcases lt_or_gt_of_ne ht with h | h
    · have e : θ =ᶠ[𝓝 t] id := by
        filter_upwards [isOpen_Iio.mem_nhds h] with s hs
        simp [hθdef, le_of_lt (show s < 0 from hs)]
      exact ⟨contDiffAt_id.congr_of_eventuallyEq e, 1, one_pos,
        (hasDerivAt_id t).congr_of_eventuallyEq e⟩
    rcases lt_or_ge t (1 / 2 : ℝ) with h2 | h2
    swap
    · have e : θ =ᶠ[𝓝 t] id := by
        filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) / 4 < t by linarith)] with s hs
        exact hθid s fun hs' => (show (1 : ℝ) / 4 < s from hs).not_gt hs'.2
      exact ⟨contDiffAt_id.congr_of_eventuallyEq e, 1, one_pos,
        (hasDerivAt_id t).congr_of_eventuallyEq e⟩
    have hu := hct t ⟨h, h2⟩
    have e : θ =ᶠ[𝓝 t] fun s => χ s * g (c * s) + (1 - χ s) * s := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with s hs
      simp [hθdef, not_le.2 (show (0 : ℝ) < s from hs)]
    have hgs : ContDiffAt ℝ ∞ (fun s => g (c * s)) t :=
      (hg.contDiffAt (hopen.mem_nhds (hsub hu))).comp t (contDiffAt_const.mul contDiffAt_id)
    refine ⟨ContDiffAt.congr_of_eventuallyEq ((hχs.contDiffAt.mul hgs).add
      ((contDiffAt_const.sub hχs.contDiffAt).mul contDiffAt_id)) e, ?_⟩
    have hgc := (hgd _ hu).comp t ((hasDerivAt_id t).const_mul c)
    have hχ' := (hχs.differentiable (by simp) t).hasDerivAt
    have hder := (hχ'.mul hgc).add (((hasDerivAt_const t (1 : ℝ)).sub hχ').mul (hasDerivAt_id t))
    refine ⟨_, ?_, hder.congr_of_eventuallyEq e⟩
    simp only [Function.comp_apply, id_eq, mul_one, zero_sub, Pi.sub_apply]
    have hk : 0 < (deriv κ (g (c * t)))⁻¹ :=
      inv_pos.2 (hd _ ⟨(hsol _ hu).1.1, (hsol _ hu).1.2.trans hmε.2⟩)
    have hχle : χ t ≤ 1 := Real.smoothTransition.le_one _
    have hχge : 0 ≤ χ t := Real.smoothTransition.nonneg _
    -- where the weight falls the clock is behind
    have hsign : 0 ≤ deriv χ t * (g (c * t) - t) := by
      rcases lt_or_ge t ((1 : ℝ) / 8) with h8 | h8
      · have : deriv χ t = 0 := by
          rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_, deriv_const]
          filter_upwards [isOpen_Iio.mem_nhds h8] with s hs
          exact hχ1 s (le_of_lt hs)
        simp [this]
      · have := (hsol _ hu).1.2.trans_le (min_le_right _ _)
        exact mul_nonneg_of_nonpos_of_nonpos (hχd t) (by linarith)
    have hpos' : 0 < χ t * ((deriv κ (g (c * t)))⁻¹ * c) + (1 - χ t) := by
      rcases eq_or_lt_of_le hχge with h0 | h0
      · rw [← h0]; norm_num
      · have := mul_pos h0 (mul_pos hk hc0)
        linarith
    nlinarith
  -- continuity at the end and monotonicity
  have hcont : Continuous θ := continuous_iff_continuousAt.2 fun t => by
    rcases ne_or_eq t 0 with h | rfl
    · exact (hθd t h).1.continuousAt
    rw [Metric.continuousAt_iff]
    intro η hη
    have hη' : min η m / 2 ∈ Ioo 0 ε :=
      ⟨by linarith [lt_min hη hmε.1], by linarith [min_le_right η m, hmε.2, hmε.1]⟩
    set b' := min (1 / 8) (κ (min η m / 2) / c)
    refine ⟨min η b', lt_min hη (lt_min (by norm_num) (div_pos (hpos _ hη') hc0)), fun {s} hs => ?_⟩
    rw [Real.dist_eq, sub_zero] at hs
    have h0 : θ 0 = 0 := by simp [hθdef]
    rw [h0, Real.dist_eq, sub_zero]
    rcases le_or_gt s 0 with h | h
    · rw [hθid s fun hs' => h.not_gt hs'.1]
      exact hs.trans_le (min_le_left _ _)
    rw [abs_of_pos h] at hs
    have hs8 : s < 1 / 8 := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hsc : c * s < κ (min η m / 2) := by
      have := hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [lt_div_iff₀ hc0] at this
      linarith
    have hu := hct s ⟨h, by linarith⟩
    have hval : θ s = g (c * s) := by simp [hθdef, not_le.2 h, hχ1 s hs8.le]
    rw [hval, abs_of_pos (hsol _ hu).1.1]
    by_contra hcon
    have hle : min η m / 2 ≤ g (c * s) := by
      linarith [not_lt.1 hcon, min_le_left η m, lt_min hη hmε.1]
    have := hmono.monotoneOn hη' ⟨(hsol _ hu).1.1, (hsol _ hu).1.2.trans hmε.2⟩ hle
    rw [(hsol _ hu).2] at this
    linarith
  have hsm : StrictMono θ := by
    have h1 : StrictMonoOn θ (Iic 0) :=
      strictMonoOn_of_deriv_pos (convex_Iic 0) hcont.continuousOn fun t ht => by
        rw [interior_Iic] at ht
        obtain ⟨-, d, hd', h⟩ := hθd t ht.ne
        rwa [h.deriv]
    have h2 : StrictMonoOn θ (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun t ht => by
        rw [interior_Ici] at ht
        obtain ⟨-, d, hd', h⟩ := hθd t ht.ne'
        rwa [h.deriv]
    exact StrictMonoOn.Iic_union_Ici h1 h2
  refine ⟨c, 1 / 8, θ, hc0, by norm_num, by norm_num, hcont, hsm,
    fun t ht => (hθd t ht).1.contDiffWithinAt, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨-, d, hd', h⟩ := hθd t ht
    rwa [h.deriv]
  · exact hθid t fun h => ht ⟨h.1, h.2.trans (by norm_num)⟩
  · have hu := hct t ⟨ht.1, by linarith [ht.2]⟩
    have hval : θ t = g (c * t) := by simp [hθdef, not_le.2 ht.1, hχ1 t ht.2.le]
    rw [hval]
    exact ⟨⟨(hsol _ hu).1.1, (hsol _ hu).1.2.trans hmε.2⟩, (hsol _ hu).2⟩

/-- **Following a clock at the right end**, the mirror image: `1 - θ (1 - t)` follows the
clock. -/
theorem exists_clock_right {κ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hκ : ContDiffOn ℝ ∞ κ (Ioo 0 ε))
    (hd : ∀ τ ∈ Ioo 0 ε, 0 < deriv κ τ) (hpos : ∀ τ ∈ Ioo 0 ε, 0 < κ τ)
    (hlim : Tendsto κ (𝓝[>] 0) (𝓝 0)) :
    ∃ (c a : ℝ) (θ : ℝ → ℝ), 0 < c ∧ 0 < a ∧ a < 1 / 3 ∧ Continuous θ ∧ StrictMono θ ∧
      ContDiffOn ℝ ∞ θ {1}ᶜ ∧ (∀ t ≠ 1, 0 < deriv θ t) ∧
      (∀ t, t ∉ Ioo (2 / 3 : ℝ) 1 → θ t = t) ∧
      ∀ t ∈ Ioo (1 - a) 1, 1 - θ t ∈ Ioo (0 : ℝ) ε ∧ κ (1 - θ t) = c * (1 - t) := by
  obtain ⟨c, a, θ, hc, ha, ha', hcont, hsm, hsmooth, hθd, hid, hclock⟩ :=
    exists_clock_left hε hκ hd hpos hlim
  refine ⟨c, a, fun t => 1 - θ (1 - t), hc, ha, ha', by fun_prop, fun s t hst => ?_, ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · linarith [hsm (show (1 : ℝ) - t < 1 - s by linarith)]
  · refine contDiffOn_const.sub (hsmooth.comp (contDiffOn_const.sub contDiffOn_id) fun t ht => ?_)
    simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢
    exact fun h => ht (sub_eq_zero.1 h).symm
  · have h1 : 1 - t ≠ 0 := fun h => ht (sub_eq_zero.1 h).symm
    have h2 : HasDerivAt θ (deriv θ (1 - t)) (1 - t) :=
      ((hsmooth.contDiffAt (isOpen_compl_singleton.mem_nhds h1)).differentiableAt
        (by simp)).hasDerivAt
    have h3 := (h2.comp t ((hasDerivAt_id t).const_sub 1)).const_sub 1
    rw [show (fun t => 1 - θ (1 - t)) = fun s => 1 - (θ ∘ HSub.hSub 1) s from rfl, h3.deriv]
    linarith [hθd _ h1]
  · show 1 - θ (1 - t) = t
    rw [hid (1 - t) fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩, sub_sub_cancel]
  · have h1 := hclock (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    show 1 - (1 - θ (1 - t)) ∈ _ ∧ κ (1 - (1 - θ (1 - t))) = _
    rwa [sub_sub_cancel]

/-- **Following clocks at both ends** of the unit interval, or only at the ends `e` with `p e`. -/
theorem exists_clock_ends {p : Bool → Prop} {κ : Bool → ℝ → ℝ} {ε : Bool → ℝ}
    (hε : ∀ e, p e → 0 < ε e) (hκ : ∀ e, p e → ContDiffOn ℝ ∞ (κ e) (Ioo 0 (ε e)))
    (hd : ∀ e, p e → ∀ τ ∈ Ioo 0 (ε e), 0 < deriv (κ e) τ)
    (hpos : ∀ e, p e → ∀ τ ∈ Ioo 0 (ε e), 0 < κ e τ)
    (hlim : ∀ e, p e → Tendsto (κ e) (𝓝[>] 0) (𝓝 0)) :
    ∃ (c a : Bool → ℝ) (φ : ℝ → ℝ), (∀ e, 0 < c e ∧ 0 < a e ∧ a e < 1 / 3) ∧ Continuous φ ∧
      StrictMono φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ t, (t = 0 → ¬p false) → (t = 1 → ¬p true) → ContDiffAt ℝ ∞ φ t ∧ 0 < deriv φ t) ∧
      (p false → ∀ t ∈ Ioo 0 (a false),
        φ t ∈ Ioo 0 (ε false) ∧ κ false (φ t) = c false * t) ∧
      (p true → ∀ t ∈ Ioo 0 (a true),
        1 - φ (1 - t) ∈ Ioo 0 (ε true) ∧ κ true (1 - φ (1 - t)) = c true * t) := by
  have key : ∀ e, ∃ (c a : ℝ) (θ : ℝ → ℝ), 0 < c ∧ 0 < a ∧ a < 1 / 3 ∧ Continuous θ ∧
      StrictMono θ ∧ (∀ t, (t = 0 → ¬p e) → ContDiffAt ℝ ∞ θ t ∧ 0 < deriv θ t) ∧
      (∀ t, t ∉ Ioo (0 : ℝ) (1 / 3) → θ t = t) ∧
      (p e → ∀ t ∈ Ioo 0 a, θ t ∈ Ioo 0 (ε e) ∧ κ e (θ t) = c * t) := by
    intro e
    by_cases h : p e
    · obtain ⟨c, a, θ, hc, ha, ha', hcont, hmono, hsm, hd', hid, hclock⟩ :=
        exists_clock_left (hε e h) (hκ e h) (hd e h) (hpos e h) (hlim e h)
      exact ⟨c, a, θ, hc, ha, ha', hcont, hmono, fun t ht =>
        ⟨hsm.contDiffAt (isOpen_compl_singleton.mem_nhds fun h0 => ht h0 h),
          hd' t fun h0 => ht h0 h⟩, hid, fun _ => hclock⟩
    · exact ⟨1, 1 / 4, id, one_pos, by norm_num, by norm_num, continuous_id, strictMono_id,
        fun t _ => ⟨contDiffAt_id, by simp⟩, fun _ _ => rfl, fun h' => absurd h' h⟩
  choose c a θ hc ha ha' hcont hmono hsm hid hclock using key
  set ψ : ℝ → ℝ := fun t => 1 - θ true (1 - t) with hψ
  have hψid : ∀ t, t ∉ Ioo (2 / 3 : ℝ) 1 → ψ t = t := fun t ht => by
    rw [hψ]
    simp only
    rw [hid true (1 - t) fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩, sub_sub_cancel]
  have hψsm : ∀ t, (t = 1 → ¬p true) → ContDiffAt ℝ ∞ ψ t ∧ 0 < deriv ψ t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hsm true (1 - t) fun h => ht (sub_eq_zero.1 h).symm
    have h3 : HasDerivAt ψ (-(deriv (θ true) (1 - t) * -1)) t :=
      (HasDerivAt.comp (h := fun t => 1 - t) t (h1.differentiableAt (by simp)).hasDerivAt
        ((hasDerivAt_id t).const_sub 1)).const_sub 1
    refine ⟨contDiffAt_const.sub (ContDiffAt.comp (f := fun t => 1 - t) t h1 (by fun_prop)), ?_⟩
    rw [h3.deriv]
    simpa using h2
  have h1 : θ false 1 = 1 := hid _ _ fun h => absurd h.2 (by norm_num)
  refine ⟨c, a, ψ ∘ θ false, fun e => ⟨hc e, ha e, ha' e⟩, by
    have := hcont true
    have := hcont false
    fun_prop, fun s t hst => ?_, ?_, ?_, fun t ht0 ht1 => ?_, fun hp t ht => ?_, fun hp t ht => ?_⟩
  · have := hmono true (show 1 - θ false t < 1 - θ false s by linarith [hmono false hst])
    simp only [hψ, comp_apply]
    linarith
  · rw [comp_apply, hid _ _ fun h => lt_irrefl _ h.1, hψid _ fun h => absurd h.1 (by norm_num)]
  · rw [comp_apply, h1, hψid _ fun h => lt_irrefl _ h.2]
  · obtain ⟨h2, h3⟩ := hsm false t ht0
    obtain ⟨h4, h5⟩ := hψsm (θ false t) fun h => ht1 ((hmono false).injective (h.trans h1.symm))
    refine ⟨h4.comp t h2, ?_⟩
    rw [deriv_comp t (h4.differentiableAt (by simp)) (h2.differentiableAt (by simp))]
    exact mul_pos h5 h3
  · have h2 : θ false t < 1 / 3 :=
      (hmono false (ht.2.trans (ha' false))).trans_eq (hid _ _ fun h => lt_irrefl _ h.2)
    rw [comp_apply, hψid _ fun h => by linarith [h.1]]
    exact hclock false hp t ht
  · rw [comp_apply, hid false _ fun h => by linarith [h.2, ht.2, ha' true]]
    simp only [hψ, sub_sub_cancel]
    exact hclock true hp t ht

end Real
