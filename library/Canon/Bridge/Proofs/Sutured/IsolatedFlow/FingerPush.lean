/-
A suture pushed over the rim of a sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FingerChart

/-!
# Pushing a suture over the rim

In a rim chart at a point where the sign is positive, let the sign be negative at a point just
below.  At the greatest value of `θ - K (η - c)²` on the non-positive part under the rim the sign
increases with `θ` and is positive from there up to the rim.  A thin vertical push there makes a
notch with two crossings, and where a suture meets the rim meanwhile the sign increases with `θ`.

## Main results

* `Canon.Sutured.Piece.IsRimChart.exists_sign_beside`
* `Canon.Sutured.Piece.IsRimChart.exists_move_push`
-/

noncomputable section

open Set Filter Function Topology Metric Module
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

/-- A profile between zero and one, one at zero and zero off the unit interval, strictly monotone
on each side of zero. -/
private theorem exists_profile : ∃ χ₀ : ℝ → ℝ, ContDiff ℝ ∞ χ₀ ∧ (∀ u, χ₀ u ∈ Icc (0 : ℝ) 1) ∧
    χ₀ 0 = 1 ∧ (∀ u, 1 ≤ |u| → χ₀ u = 0) ∧
    ∀ u, u ≠ 0 → |u| < 1 → u * deriv χ₀ u < 0 := by
  have h1 : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos one_pos
  refine ⟨fun u => expNegInvGlue (1 - u ^ 2) / expNegInvGlue 1,
    (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).div_const _,
    fun u => ⟨div_nonneg (expNegInvGlue.nonneg _) h1.le,
      (div_le_one h1).2 (expNegInvGlue.monotone (by nlinarith [sq_nonneg u]))⟩, ?_, fun u hu => ?_,
    fun u hu hu1 => ?_⟩
  · simp [h1.ne']
  · show expNegInvGlue (1 - u ^ 2) / expNegInvGlue 1 = 0
    rw [expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs u]), zero_div]
  · have hy : 0 < 1 - u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
    have hg := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 - u ^ 2)
    simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
      Polynomial.eval_pow, Polynomial.eval_X] at hg
    have hd : HasDerivAt (fun u => expNegInvGlue (1 - u ^ 2) / expNegInvGlue 1) _ u :=
      (hg.comp_of_eq u ((hasDerivAt_pow 2 u).const_sub 1) rfl).div_const (expNegInvGlue 1)
    rw [hd.deriv]
    have : u * u > 0 := mul_self_pos.2 hu
    have hp : 0 < (1 - u ^ 2)⁻¹ ^ 2 * expNegInvGlue (1 - u ^ 2) / expNegInvGlue 1 :=
      div_pos (mul_pos (pow_pos (inv_pos.2 hy) 2) (expNegInvGlue.pos_of_pos hy)) h1
    calc _ = -2 * (u * u) * ((1 - u ^ 2)⁻¹ ^ 2 * expNegInvGlue (1 - u ^ 2) / expNegInvGlue 1) := by
          push_cast; ring
      _ < 0 := mul_neg_of_neg_of_pos (by linarith) hp

/-- A function that crosses zero upwards at each of its zeros is positive after one. -/
private theorem pos_of_deriv_pos_at_zeros {g g' : ℝ → ℝ} {p q z : ℝ}
    (hg : ∀ x ∈ Icc p q, HasDerivAt g (g' x) x) (hz : ∀ x ∈ Icc p q, g x = 0 → 0 < g' x)
    (hzm : z ∈ Icc p q) (hz0 : g z = 0) : ∀ x ∈ Ioc z q, 0 < g x := by
  intro x hx
  by_contra hle
  rw [not_lt] at hle
  have hev : ∀ᶠ y in 𝓝[>] z, 0 < g y := by
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 (hg z hzm)).mono_left
      (nhdsWithin_mono z fun y (hy : y ∈ Ioi z) => ne_of_gt hy)).eventually
      (lt_mem_nhds (hz z hzm hz0)), self_mem_nhdsWithin] with y hy hzy
    rw [slope_def_field, hz0, sub_zero] at hy
    exact (div_pos_iff_of_pos_right (sub_pos.2 hzy)).1 hy
  obtain ⟨b, hzb, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set S := Icc (min b x) x ∩ {y | g y ≤ 0}
  have hbx : min b x ∈ Ioc z x := ⟨lt_min hzb hx.1, min_le_right _ _⟩
  have hsub : Icc (min b x) x ⊆ Icc p q := fun y hy =>
    ⟨hzm.1.trans (hbx.1.le.trans hy.1), hy.2.trans hx.2⟩
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((ContinuousOn.preimage_isClosed_of_isClosed
      (fun y hy => (hg y (hsub hy)).continuousAt.continuousWithinAt) isClosed_Icc isClosed_Iic))
    inter_subset_left
  obtain ⟨y, hy, hmin⟩ := hS.exists_isLeast ⟨x, right_mem_Icc.2 hbx.2, hle⟩
  have hzy : z < y := hbx.1.trans_le hy.1.1
  have hbefore : ∀ v ∈ Ioo z y, 0 < g v := fun v hv => by
    by_contra hv'
    rcases lt_or_ge v (min b x) with h | h
    · exact hv' (hb ⟨hv.1, h.trans_le (min_le_left _ _)⟩)
    · exact hv.2.not_ge (hmin ⟨⟨h, hv.2.le.trans hy.1.2⟩, not_lt.1 hv'⟩)
  have hyI : y ∈ Icc p q := hsub hy.1
  have hy0 : g y = 0 := le_antisymm hy.2 (ge_of_tendsto
    ((hg y hyI).continuousAt.mono_left (nhdsWithin_le_nhds (s := Iio y)))
    (mem_of_superset (Ioo_mem_nhdsLT hzy) fun v hv => (hbefore v hv).le))
  refine (hz y hyI hy0).not_ge (le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hg y hyI)).mono_left
    (nhdsWithin_mono y fun v (hv : v ∈ Iio y) => ne_of_lt hv)) ?_)
  filter_upwards [Ioo_mem_nhdsLT hzy] with v hv
  rw [slope_def_field, hy0, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hbefore v hv).le (by linarith [hv.2])

/-- A function that crosses zero upwards at each of its zeros is negative before one. -/
private theorem neg_of_deriv_pos_at_zeros {g g' : ℝ → ℝ} {p q z : ℝ}
    (hg : ∀ x ∈ Icc p q, HasDerivAt g (g' x) x) (hz : ∀ x ∈ Icc p q, g x = 0 → 0 < g' x)
    (hzm : z ∈ Icc p q) (hz0 : g z = 0) : ∀ x ∈ Ico p z, g x < 0 := by
  intro x hx
  have hmem : ∀ y ∈ Icc (-q) (-p), -y ∈ Icc p q := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := pos_of_deriv_pos_at_zeros (g := fun y => -g (-y)) (g' := fun y => g' (-y))
    (z := -z) (q := -p) (p := -q)
    (fun y hy => ((hg (-y) (hmem y hy)).comp y (hasDerivAt_neg y)).neg.congr_deriv (by ring))
    (fun y hy h0 => hz _ (hmem y hy) (by simpa using h0))
    ⟨by linarith [hzm.2], by linarith [hzm.1]⟩ (by simpa using hz0) (-x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa using h

/-- A thin profile outweighs the derivative along the rim. -/
private theorem steep_sign {L δ m w M u d Dt De : ℝ} (hu : |u| ≤ 1) (hsl : δ ≤ -(u * d))
    (hδ : 0 < δ) (hL : 0 < L) (hw : 0 < w) (hm : 0 < m) (hDt : m < Dt) (hDe : |De| < M)
    (hwM : M * w < L * δ * m) :
    (0 < u ∧ 0 < -(L * (d / w)) * Dt + De) ∨ (u < 0 ∧ -(L * (d / w)) * Dt + De < 0) := by
  have hd : δ ≤ |d| := hsl.trans ((neg_le_abs _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg d) hu))
  have hbig : M < L * (|d| / w) * Dt := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, lt_div_iff₀ hw]
    calc M * w < L * δ * m := hwM
      _ ≤ L * |d| * Dt := by gcongr
  rcases lt_trichotomy u 0 with h | h | h
  · have hd0 : 0 ≤ d := nonneg_of_mul_nonpos_right (by linarith) h
    rw [abs_of_nonneg hd0] at hbig
    exact Or.inr ⟨h, by linarith [(abs_lt.1 hDe).2]⟩
  · rw [h, zero_mul, neg_zero] at hsl
    linarith
  · have hd0 : d ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) h
    rw [abs_of_nonpos hd0, neg_div] at hbig
    exact Or.inl ⟨h, by linarith [(abs_lt.1 hDe).1]⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {a c R : ℝ}
  {e : OpenPartialHomeomorph N (ℝ × ℝ × ℝ)}

omit [IsManifold (𝓡 3) ∞ N] in
/-- Under a point of the rim where the sign is positive and above a negative point, somewhere the
sign is zero, increases with `θ` and is positive from there up to the rim. -/
private theorem exists_good_zero (C : P.IsRimChart φ a e c R) {s : N → ℝ}
    (hs : P.IsCrossingSign φ s) {r y : ℝ} (hr : 0 < r) (hrR : r < R) (hy : y < 0) (hyR : -R < y)
    (hseg : ∀ η, |η - c| ≤ r → 0 < a * s (e.symm ((0 : ℝ), (0 : ℝ), η)))
    (hyneg : a * s (e.symm ((0 : ℝ), y, c)) < 0) :
    ∃ θ η, y < θ ∧ θ < 0 ∧ |η - c| < r ∧ a * s (e.symm ((0 : ℝ), θ, η)) = 0 ∧
      (∀ θ' ∈ Ioc θ 0, 0 < a * s (e.symm ((0 : ℝ), θ', η))) ∧
      0 < fderiv ℝ (fun v => a * s (e.symm v)) ((0 : ℝ), θ, η) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
  set F : ℝ × ℝ × ℝ → ℝ := fun v => a * s (e.symm v)
  have hbox : ∀ θ η : ℝ, θ ∈ Icc y 0 → |η - c| ≤ r → ((0 : ℝ), θ, η) ∈ e.target := fun θ η hθ hη =>
    C.ball_subset (by
      simp only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_zero, max_lt_iff]
      exact ⟨C.pos, abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2, C.pos]⟩, by linarith⟩)
  have hFd : ContDiffOn ℝ ∞ F e.target := contDiffOn_const.mul
    (hs.contMDiff.comp_contMDiffOn C.contMDiffOn_symm).contDiffOn
  set G : ℝ × ℝ → ℝ := fun p => F (0, p.1, p.2)
  set B : Set (ℝ × ℝ) := Icc y 0 ×ˢ Icc (c - r) (c + r)
  have habs : ∀ {η}, η ∈ Icc (c - r) (c + r) ↔ |η - c| ≤ r := fun {η} => by
    rw [abs_le, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hGc : ContinuousOn G B := hFd.continuousOn.comp (by fun_prop)
    fun p hp => hbox _ _ hp.1 (habs.1 hp.2)
  set K : ℝ := (1 - y) / r ^ 2
  have hK : K * r ^ 2 = 1 - y := div_mul_cancel₀ _ (by positivity)
  set A := B ∩ {p | G p ≤ 0}
  have hA : IsCompact A := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (hGc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Iic)
    inter_subset_left
  have hyA : (y, c) ∈ A := ⟨⟨left_mem_Icc.2 hy.le, habs.2 (by simpa using hr.le)⟩, hyneg.le⟩
  obtain ⟨⟨θ, η⟩, hm, hmax⟩ := hA.exists_isMaxOn ⟨_, hyA⟩
    (f := fun p => p.1 - K * (p.2 - c) ^ 2) (by fun_prop)
  have hval : y ≤ θ - K * (η - c) ^ 2 := by simpa using hmax hyA
  have hK0 : 0 < K := div_pos (by linarith) (by positivity)
  have hη : |η - c| < r := by
    refine lt_of_le_of_ne (habs.1 hm.1.2) fun h => ?_
    have : (η - c) ^ 2 = r ^ 2 := by rw [← sq_abs, h]
    rw [this, hK] at hval
    linarith [hm.1.1.2]
  have hθ0 : θ < 0 := by
    refine lt_of_le_of_ne hm.1.1.2 fun h => ?_
    have := hseg η hη.le
    subst h
    exact this.not_ge hm.2
  have htgt := hbox θ η hm.1.1 hη.le
  have hlt_contra : ∀ θ' η', y ≤ θ' → θ' < 0 → |η' - c| ≤ r → G (θ', η') < 0 →
      θ' - K * (η' - c) ^ 2 < θ - K * (η - c) ^ 2 := by
    intro θ' η' h1 h2 h3 h4
    by_contra h5
    have hcont : ContinuousWithinAt G B (θ', η') := hGc _ ⟨⟨h1, h2.le⟩, habs.2 h3⟩
    have hev : ∀ᶠ θ'' in 𝓝[>] θ', (θ'', η') ∈ A := by
      have hmap : Tendsto (fun θ'' => (θ'', η')) (𝓝[>] θ') (𝓝[B] (θ', η')) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT h2] with θ'' hθ''
        exact ⟨⟨h1.trans hθ''.1.le, hθ''.2.le⟩, habs.2 h3⟩
      filter_upwards [(hcont.tendsto.comp hmap).eventually (gt_mem_nhds h4),
        hmap.eventually self_mem_nhdsWithin] with θ'' hθ'' hB
      exact ⟨hB, hθ''.le⟩
    obtain ⟨θ'', hθA, hgt⟩ := (hev.and self_mem_nhdsWithin).exists
    have := hmax hθA
    simp only [Set.mem_ofPred_eq] at this
    linarith [show θ' < θ'' from hgt, not_lt.1 h5]
  have hzero : F (0, θ, η) = 0 := by
    rcases (show G (θ, η) ≤ 0 from hm.2).lt_or_eq with h | h
    · exact absurd (hlt_contra θ η hm.1.1.1 hθ0 hη.le h) (lt_irrefl _)
    · exact h
  have hθy : y < θ := by
    refine lt_of_le_of_ne hm.1.1.1 fun h => ?_
    subst h
    have h1 : K * (η - c) ^ 2 ≤ 0 := by linarith
    have h2 : η = c := by
      nlinarith [sq_nonneg (η - c), mul_nonneg hK0.le (sq_nonneg (η - c))]
    subst h2
    exact hyneg.ne hzero
  have habove : ∀ θ' ∈ Ioc θ 0, 0 < F (0, θ', η) := fun θ' hθ' => by
    by_contra h
    have := hmax (show (θ', η) ∈ A from ⟨⟨⟨hθy.le.trans hθ'.1.le, hθ'.2⟩, hm.1.2⟩, not_lt.1 h⟩)
    simp only [Set.mem_ofPred_eq] at this
    linarith [hθ'.1]
  have hdiff : HasFDerivAt F (fderiv ℝ F (0, θ, η)) (0, θ, η) :=
    ((hFd.contDiffAt (e.open_target.mem_nhds htgt)).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ F (0, θ, η)
  have hup : HasDerivAt (fun t => F (0, t, η)) (D (0, 1, 0)) θ :=
    hdiff.comp_hasDerivAt_of_eq θ ((hasDerivAt_const θ (0 : ℝ)).prodMk
      ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ η)) :
        HasDerivAt (fun t => ((0 : ℝ), t, η)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) θ) rfl
  have hge : 0 ≤ D (0, 1, 0) := by
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hup).mono_left
      (nhdsWithin_mono θ fun t (ht : t ∈ Ioi θ) => ne_of_gt ht)) ?_
    filter_upwards [Ioc_mem_nhdsGT hθ0] with t ht
    rw [slope_def_field, hzero, sub_zero]
    exact div_nonneg (habove t ht).le (by linarith [ht.1])
  refine ⟨θ, η, hθy, hθ0, hη, hzero, habove, lt_of_le_of_ne hge fun h0 => ?_⟩
  -- otherwise both derivatives along the edge vanish
  set γ : ℝ → ℝ × ℝ × ℝ := fun t => (0, θ + K * ((η + t - c) ^ 2 - (η - c) ^ 2), η + t)
  have hγd : HasDerivAt γ (0, K * (2 * (η - c)), 1) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (HasDerivAt.prodMk ?_
      ((hasDerivAt_id (0 : ℝ)).const_add η))
    have h := ((((hasDerivAt_id (0 : ℝ)).const_add η).sub_const c).pow 2).sub_const ((η - c) ^ 2)
    simpa using (h.const_mul K).const_add θ
  have hγ0 : γ 0 = (0, θ, η) := by simp [γ]
  have hloc : IsLocalMin (fun t => F (γ t)) 0 := by
    have hc : Continuous γ := by fun_prop
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).2.1 ∈ Ioo y 0 :=
      (continuous_fst.comp (continuous_snd.comp hc)).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (by simp [γ, hθy, hθ0]))
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), |(γ t).2.2 - c| < r :=
      ((continuous_snd.comp (continuous_snd.comp hc)).sub continuous_const).abs.continuousAt
        |>.eventually (gt_mem_nhds (by simpa [γ] using hη))
    filter_upwards [h1, h2] with t h1 h2
    rw [hγ0, hzero]
    by_contra h
    have h3 := hlt_contra (γ t).2.1 (γ t).2.2 h1.1.le h1.2 h2.le (not_le.1 h)
    simp only [γ] at h3
    linarith
  have hk := hloc.hasDerivAt_eq_zero ((hγ0 ▸ hdiff : HasFDerivAt F D (γ 0)).comp_hasDerivAt 0 hγd)
  have hθd : D (0, 1, 0) = 0 := h0.symm
  have hηd : D (0, 0, 1) = 0 := by
    have h : ((0 : ℝ), K * (2 * (η - c)), (1 : ℝ)) =
        (K * (2 * (η - c))) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
    rwa [h, map_add, map_smul, hθd, smul_zero, zero_add] at hk
  set x := e.symm ((0 : ℝ), θ, η)
  have hxs : x ∈ e.source := e.map_target htgt
  have hex : e x = ((0 : ℝ), θ, η) := e.right_inv htgt
  have hxh : P.height x = 0 := by rw [← C.fst_eq x hxs, hex]
  have hxs0 : s x = 0 := (mul_eq_zero.1 hzero).resolve_left C.ne_zero
  have hmd : e.MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) :=
    ⟨C.contMDiffOn.mdifferentiableOn (by simp), C.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  obtain ⟨v₀, hv₀⟩ := hs.transverse x hxh hxs0 ((0 : ℝ), (1 : ℝ))
  obtain ⟨u, hu⟩ := hmd.symm.mfderiv_surjective (e.map_source hxs)
    (show TangentSpace (𝓡 3) (e.symm (e x)) from v₀)
  have hpair : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, s z)) x :=
    ((P.isCompactSide.contMDiff.prodMk_space hs.contMDiff) x).mdifferentiableAt (by simp)
  have hd2 : fderiv ℝ ((fun z => (P.height z, s z)) ∘ e.symm) (e x) u = ((0 : ℝ), (1 : ℝ)) :=
    (fderiv_comp_symm C.contMDiffOn_symm hxs hpair u).trans
      ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, s z)) x) hu).trans hv₀)
  have heq : (fun z => (P.height z, s z)) ∘ e.symm =ᶠ[𝓝 (e x)] fun w => (w.1, a⁻¹ * F w) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hxs)] with w hw
    have h := C.fst_eq _ (e.map_target hw)
    rw [e.right_inv hw] at h
    simp [F, ← h, C.ne_zero]
  rw [heq.fderiv_eq, hex, ((hasFDerivAt_fst).prodMk (hdiff.const_mul a⁻¹)).fderiv] at hd2
  obtain ⟨hu1, hu2⟩ := Prod.ext_iff.1 hd2
  have hu1' : u.1 = 0 := hu1
  have hu3 : u = u.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + u.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
    Prod.ext (by simpa using hu1') (Prod.ext (by simp) (by simp))
  have hDu : D u = 0 := by rw [hu3, map_add, map_smul, map_smul, hθd, hηd]; simp
  have : a⁻¹ * D u = 1 := hu2
  rw [hDu, mul_zero] at this
  exact zero_ne_one this

/-- About such a zero there are a depth and a width for which the push has, at every height, only
zeros where the sign increases with `θ`, and at the end crosses transversally on each side. -/
private theorem exists_window {F : ℝ × ℝ × ℝ → ℝ} {T : Set (ℝ × ℝ × ℝ)} (hT : IsOpen T)
    (hFd : ContDiffOn ℝ ∞ F T) {χ₀ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ₀)
    (hχI : ∀ u, χ₀ u ∈ Icc (0 : ℝ) 1) (hχ0 : χ₀ 0 = 1) (hχout : ∀ u, 1 ≤ |u| → χ₀ u = 0)
    (hχd : ∀ u, u ≠ 0 → |u| < 1 → u * deriv χ₀ u < 0) {θ η₁ c r₁ L₀ : ℝ} (hθ0 : θ < 0)
    (hθL : -θ < L₀) (hη₁ : |η₁ - c| < r₁)
    (hin : ∀ t η, |t| ≤ L₀ → |η - c| < r₁ → ((0 : ℝ), t, η) ∈ T)
    (hzero : F ((0 : ℝ), θ, η₁) = 0)
    (habove : ∀ t ∈ Ioc θ 0, 0 < F ((0 : ℝ), t, η₁))
    (hD : 0 < fderiv ℝ F ((0 : ℝ), θ, η₁) ((0 : ℝ), (1 : ℝ), (0 : ℝ))) :
    ∃ L w : ℝ, 0 < L ∧ L < L₀ ∧ 0 < w ∧ (∀ η, |η - η₁| ≤ w → |η - c| < r₁) ∧
      F ((0 : ℝ), -L, η₁) < 0 ∧
      (∀ η, |η - η₁| ≤ w → ∀ k ∈ Icc (0 : ℝ) 1, F ((0 : ℝ), -(L * k), η) = 0 →
        0 < fderiv ℝ F ((0 : ℝ), -(L * k), η) ((0 : ℝ), (1 : ℝ), (0 : ℝ))) ∧
      ∀ η, |η - η₁| ≤ w → ∃ g' : ℝ,
        HasDerivAt (fun x => F ((0 : ℝ), -(L * χ₀ ((x - η₁) / w)), x)) g' η ∧
        g' = fderiv ℝ F ((0 : ℝ), -(L * χ₀ ((η - η₁) / w)), η)
          ((0 : ℝ), -(L * (deriv χ₀ ((η - η₁) / w) / w)), (1 : ℝ)) ∧
        (F ((0 : ℝ), -(L * χ₀ ((η - η₁) / w)), η) = 0 →
          (η₁ < η ∧ 0 < g') ∨ (η < η₁ ∧ g' < 0)) := by
  have htgt : ((0 : ℝ), θ, η₁) ∈ T := hin θ η₁ (abs_le.2 ⟨by linarith, by linarith⟩) hη₁
  have hFda : ∀ v ∈ T, HasFDerivAt F (fderiv ℝ F v) v := fun v hv =>
    ((hFd.contDiffAt (hT.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  set Dt : ℝ × ℝ × ℝ → ℝ := fun v => fderiv ℝ F v ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  set De : ℝ × ℝ × ℝ → ℝ := fun v => fderiv ℝ F v ((0 : ℝ), (0 : ℝ), (1 : ℝ))
  have hFc : ∀ v ∈ T, ContinuousAt F v := fun v hv =>
    hFd.continuousOn.continuousAt (hT.mem_nhds hv)
  set m := Dt ((0 : ℝ), θ, η₁) / 2
  set M := |De ((0 : ℝ), θ, η₁)| + 1
  have hm0 : 0 < m := half_pos hD
  have hdc : ∀ u, ContinuousAt (fun v => fderiv ℝ F v u) ((0 : ℝ), θ, η₁) := fun u =>
    (((hFd.continuousOn_fderiv_of_isOpen hT (by simp)).continuousAt
      (hT.mem_nhds htgt)).clm_apply continuousAt_const)
  have hnear : ∀ᶠ v in 𝓝 ((0 : ℝ), θ, η₁), v ∈ T ∧ m < Dt v ∧ |De v| < M := by
    refine (hT.eventually_mem htgt).and
      (((hdc _).eventually (lt_mem_nhds (half_lt_self hD))).and ?_)
    exact ((hdc ((0 : ℝ), (0 : ℝ), (1 : ℝ))).abs).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε₀, hε₀, hbox⟩ := Metric.eventually_nhds_iff.1 hnear
  have hbox' : ∀ t η, |t - θ| < ε₀ → |η - η₁| < ε₀ →
      ((0 : ℝ), t, η) ∈ T ∧ m < Dt ((0 : ℝ), t, η) ∧
        |De ((0 : ℝ), t, η)| < M := fun t η ht hη => hbox (by
    simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, max_lt_iff]
    exact ⟨hε₀, ht, hη⟩)
  set ε := min (ε₀ / 4) (min (-θ / 4) ((L₀ + θ) / 4))
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε1 : ε ≤ ε₀ / 4 := min_le_left _ _
  have hε2 : ε ≤ -θ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ (L₀ + θ) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set L := -θ + 2 * ε with hLdef
  have hL : 0 < L := by linarith
  have hLy : L < L₀ := by linarith
  have hmono : ∀ η, |η - η₁| < ε₀ →
      StrictMonoOn (fun t => F ((0 : ℝ), t, η)) (Icc (θ - 2 * ε) (θ + ε)) := fun η hη => by
    have hd : ∀ t ∈ Icc (θ - 2 * ε) (θ + ε),
        HasDerivAt (fun t => F ((0 : ℝ), t, η)) (Dt ((0 : ℝ), t, η)) t := fun t ht =>
      (hFda _ (hbox' t η (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        hη).1).comp_hasDerivAt_of_eq t ((hasDerivAt_const t (0 : ℝ)).prodMk
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t η))) rfl
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact hm0.trans (hbox' t η (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hη).2.1
  have hbelow : F ((0 : ℝ), θ - ε, η₁) < 0 := lt_of_lt_of_eq (hmono η₁ (by simpa using hε₀)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (show θ - ε < θ by linarith)) hzero
  have hwin : ∀ᶠ η in 𝓝 η₁, F ((0 : ℝ), θ - ε, η) < 0 ∧
      ∀ t ∈ Icc (θ + ε) 0, 0 < F ((0 : ℝ), t, η) := by
    refine Eventually.and ?_ (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_)
    · have h : ContinuousAt (fun η => F ((0 : ℝ), θ - ε, η)) η₁ :=
        ContinuousAt.comp (g := F) (hFc _
          (hin _ _ (abs_le.2 ⟨by linarith, by linarith⟩) hη₁)) (by fun_prop)
      exact h.eventually (gt_mem_nhds hbelow)
    · have h : ContinuousAt (fun p : ℝ × ℝ => F ((0 : ℝ), p.2, p.1)) (η₁, t) :=
        ContinuousAt.comp (g := F) (hFc _
          (hin t η₁ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hη₁)) (by fun_prop)
      exact h.eventually (lt_mem_nhds (habove t ⟨by linarith [ht.1], ht.2⟩))
  obtain ⟨w₀, hw₀, hwin⟩ := Metric.eventually_nhds_iff.1 hwin
  set Band : Set ℝ := Icc (-1) 1 ∩ χ₀ ⁻¹' Icc ((-θ - ε) / L) ((-θ + ε) / L)
  have hb0 : 0 < (-θ - ε) / L := div_pos (by linarith) hL
  have hb1 : (-θ + ε) / L < 1 := (div_lt_one hL).2 (by linarith)
  have hBand : IsCompact Band :=
    isCompact_Icc.inter_right (isClosed_Icc.preimage hχ.continuous)
  obtain ⟨δ₀, hδ₀, hslope⟩ := hBand.exists_forall_le'
    (f := fun u => -(u * deriv χ₀ u))
    (continuous_id.mul (hχ.continuous_deriv (by simp))).neg.continuousOn (a := 0) fun u hu => by
      have h0 : u ≠ 0 := fun h => by
        have := hu.2.2
        rw [h, hχ0] at this
        linarith
      have h1 : |u| < 1 := lt_of_not_ge fun h => by
        have := hu.2.1
        rw [hχout u h] at this
        linarith
      exact neg_pos.2 (hχd u h0 h1)
  have hM : 0 < M := by positivity
  obtain ⟨w, hw, hwε, hww₀, hwr, hwM⟩ : ∃ w > 0, w < ε₀ ∧ w < w₀ ∧ w < r₁ - |η₁ - c| ∧
      M * w < L * δ₀ * m := by
    have hQ : 0 < L * δ₀ * m / M := by positivity
    set w₁ := min (min ε₀ w₀) (min (r₁ - |η₁ - c|) (L * δ₀ * m / M))
    have hw₁ : 0 < w₁ := lt_min (lt_min hε₀ hw₀) (lt_min (by linarith) hQ)
    refine ⟨w₁ / 2, by linarith, ?_, ?_, ?_, ?_⟩
    · linarith [((min_le_left _ _).trans (min_le_left _ _) : w₁ ≤ ε₀)]
    · linarith [((min_le_left _ _).trans (min_le_right _ _) : w₁ ≤ w₀)]
    · linarith [((min_le_right _ _).trans (min_le_left _ _) : w₁ ≤ r₁ - |η₁ - c|)]
    · have h : w₁ / 2 < L * δ₀ * m / M := by
        linarith [((min_le_right _ _).trans (min_le_right _ _) : w₁ ≤ L * δ₀ * m / M)]
      linarith [(lt_div_iff₀ hM).1 h]
  have hnearc : ∀ η, |η - η₁| ≤ w → |η - c| < r₁ := fun η hη => by
    linarith [abs_sub_le η η₁ c]
  have hband : ∀ η, |η - η₁| ≤ w → ∀ k ∈ Icc (0 : ℝ) 1, F ((0 : ℝ), -(L * k), η) = 0 →
      |-(L * k) - θ| < ε ∧ k ∈ Icc ((-θ - ε) / L) ((-θ + ε) / L) := by
    intro η hη k hk h0
    obtain ⟨hlo, hhi⟩ := hwin (show dist η η₁ < w₀ by rw [Real.dist_eq]; linarith)
    have h1 : -(L * k) < θ + ε := lt_of_not_ge fun h =>
      (hhi _ ⟨h, by nlinarith [hk.1]⟩).ne' h0
    have h2 : θ - ε < -(L * k) := lt_of_not_ge fun h => by
      have hmem : -(L * k) ∈ Icc (θ - 2 * ε) (θ + ε) := ⟨by nlinarith [hk.2], by linarith⟩
      have := (hmono η (by linarith)).monotoneOn hmem ⟨by linarith, by linarith⟩ h
      linarith
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hL]; linarith
    · rw [le_div_iff₀ hL]; linarith
  set g : ℝ → ℝ := fun η => F ((0 : ℝ), -(L * χ₀ ((η - η₁) / w)), η)
  set g' : ℝ → ℝ := fun η => -(L * (deriv χ₀ ((η - η₁) / w) / w)) *
      Dt ((0 : ℝ), -(L * χ₀ ((η - η₁) / w)), η) + De ((0 : ℝ), -(L * χ₀ ((η - η₁) / w)), η)
  have hgd : ∀ η, |η - η₁| ≤ w → HasDerivAt g (g' η) η := fun η hη => by
    have hk := hχI ((η - η₁) / w)
    have hc1 : HasDerivAt (fun η => χ₀ ((η - η₁) / w)) (deriv χ₀ ((η - η₁) / w) / w) η := by
      have h := ((hχ.differentiable (by simp)) ((η - η₁) / w)).hasDerivAt.comp_of_eq η
        (((hasDerivAt_id' η).sub_const η₁).div_const w) rfl
      exact h.congr_deriv (mul_one_div _ _)
    have h := (hFda _ (hin (-(L * χ₀ ((η - η₁) / w))) η
      (abs_le.2 ⟨by nlinarith [hk.2], by nlinarith [hk.1]⟩)
      (hnearc η hη))).comp_hasDerivAt_of_eq η
        ((hasDerivAt_const η (0 : ℝ)).prodMk (((hc1.const_mul L).fun_neg).prodMk
          (hasDerivAt_id' η))) rfl
    refine h.congr_deriv ?_
    rw [show (((0 : ℝ), -(L * (deriv χ₀ ((η - η₁) / w) / w)), (1 : ℝ)) : ℝ × ℝ × ℝ) =
        (-(L * (deriv χ₀ ((η - η₁) / w) / w))) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, smul_eq_mul]
  have hsteep : ∀ η, |η - η₁| ≤ w → g η = 0 →
      (η₁ < η ∧ 0 < g' η) ∨ (η < η₁ ∧ g' η < 0) := by
    intro η hη h0
    obtain ⟨hnθ, hk⟩ := hband η hη _ (hχI _) h0
    set u := (η - η₁) / w with hu
    have hu1 : |u| ≤ 1 := by rw [hu, abs_div, abs_of_pos hw, div_le_one hw]; exact hη
    have hsl : δ₀ ≤ -(u * deriv χ₀ u) := hslope u ⟨abs_le.1 hu1, hk⟩
    obtain ⟨-, hDt, hDe⟩ := hbox' (-(L * χ₀ u)) η (hnθ.trans (by linarith)) (hη.trans_lt hwε)
    rcases steep_sign hu1 hsl hδ₀ hL hw hm0 hDt hDe hwM with h | h
    · exact Or.inl ⟨sub_pos.1 ((div_pos_iff_of_pos_right hw).1 h.1), h.2⟩
    · exact Or.inr ⟨sub_neg.1 (by simpa [hu, div_lt_iff₀ hw] using h.1), h.2⟩
  refine ⟨L, w, hL, hLy, hw, hnearc, ?_, fun η hη k hk h0 => ?_, fun η hη => ?_⟩
  · have := hmono η₁ (by simpa using hε₀) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
      (show θ - 2 * ε < θ - ε by linarith)
    simp only at this
    rw [show -L = θ - 2 * ε by linarith]
    linarith
  · exact hm0.trans (hbox' _ _ (by linarith [(hband η hη k hk h0).1]) (by linarith)).2.1
  · refine ⟨g' η, hgd η hη, ?_, hsteep η hη⟩
    rw [show (((0 : ℝ), -(L * (deriv χ₀ ((η - η₁) / w) / w)), (1 : ℝ)) : ℝ × ℝ × ℝ) =
        (-(L * (deriv χ₀ ((η - η₁) / w) / w))) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, smul_eq_mul]

/-- A function that is negative in the middle of a window, positive outside it and steep at its
zeros, upwards on the right and downwards on the left, is negative exactly on one interval. -/
private theorem exists_sign_pattern {g g' : ℝ → ℝ} {η₁ w c R : ℝ} (hw : 0 < w)
    (hgd : ∀ η, |η - η₁| ≤ w → HasDerivAt g (g' η) η)
    (hsteep : ∀ η, |η - η₁| ≤ w → g η = 0 → (η₁ < η ∧ 0 < g' η) ∨ (η < η₁ ∧ g' η < 0))
    (hgmid : g η₁ < 0) (hgL : 0 < g (η₁ - w)) (hgR : 0 < g (η₁ + w))
    (hgout : ∀ η, w ≤ |η - η₁| → |η - c| < R → 0 < g η) :
    ∃ α β, (η₁ - w < α ∧ α < η₁) ∧ (η₁ < β ∧ β < η₁ + w) ∧
      ∀ η, |η - c| < R → (g η < 0 ↔ η ∈ Ioo α β) ∧ (g η = 0 ↔ η = α ∨ η = β) := by
  have hcont : ∀ p q, η₁ - w ≤ p → q ≤ η₁ + w → ContinuousOn g (Icc p q) := fun p q hp hq η hη =>
    (hgd η (abs_le.2 ⟨by linarith [hη.1], by linarith [hη.2]⟩)).continuousAt.continuousWithinAt
  obtain ⟨β, hβ, hβ0⟩ := intermediate_value_Icc (show η₁ ≤ η₁ + w by linarith)
    (hcont _ _ (by linarith) le_rfl) ⟨hgmid.le, hgR.le⟩
  obtain ⟨α, hα, hα0⟩ := intermediate_value_Icc' (show η₁ - w ≤ η₁ by linarith)
    (hcont _ _ le_rfl (by linarith)) ⟨hgmid.le, hgL.le⟩
  have hαlt : η₁ - w < α ∧ α < η₁ :=
    ⟨lt_of_le_of_ne hα.1 fun h => hgL.ne' (h ▸ hα0),
      lt_of_le_of_ne hα.2 fun h => hgmid.ne (h ▸ hα0)⟩
  have hβlt : η₁ < β ∧ β < η₁ + w :=
    ⟨lt_of_le_of_ne hβ.1 fun h => hgmid.ne (h ▸ hβ0),
      lt_of_le_of_ne hβ.2 fun h => hgR.ne' (h ▸ hβ0)⟩
  refine ⟨α, β, hαlt, hβlt, fun η hηc => ?_⟩
  have hright := fun x (hx : x ∈ Icc η₁ (η₁ + w)) =>
    hgd x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hleft := fun x (hx : x ∈ Icc (η₁ - w) η₁) =>
    hgd x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hrz : ∀ x ∈ Icc η₁ (η₁ + w), g x = 0 → 0 < g' x := fun x hx h0 => by
    rcases hsteep x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) h0 with h | h
    · exact h.2
    · exact absurd h.1 hx.1.not_gt
  have hlz : ∀ x ∈ Icc (η₁ - w) η₁, -g x = 0 → 0 < -g' x := fun x hx h0 => by
    rcases hsteep x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) (neg_eq_zero.1 h0)
      with h | h
    · exact absurd h.1 hx.2.not_gt
    · exact neg_pos.2 h.2
  have hsgn : (η ∈ Ioo α β → g η < 0) ∧ (η < α ∨ β < η → 0 < g η) := by
    refine ⟨fun hη => ?_, fun hη => ?_⟩
    · rcases le_total η η₁ with h | h
      · have := pos_of_deriv_pos_at_zeros (g := fun x => -g x) (fun x hx => (hleft x hx).neg) hlz
          hα (by simpa using hα0) η ⟨hη.1, h⟩
        linarith
      · exact neg_of_deriv_pos_at_zeros hright hrz hβ hβ0 η ⟨h, hη.2⟩
    · by_cases hwin' : |η - η₁| < w
      · have hw' := abs_lt.1 hwin'
        rcases hη with h | h
        · have := neg_of_deriv_pos_at_zeros (g := fun x => -g x) (fun x hx => (hleft x hx).neg)
            hlz hα (by simpa using hα0) η ⟨by linarith, h⟩
          linarith
        · exact pos_of_deriv_pos_at_zeros hright hrz hβ hβ0 η ⟨h, by linarith⟩
      · exact hgout η (not_lt.1 hwin') hηc
  rcases lt_trichotomy η α with h | h | h
  · have := hsgn.2 (Or.inl h)
    exact ⟨iff_of_false this.not_gt fun h' => h.not_gt h'.1, iff_of_false this.ne' (by
      rintro (h' | h') <;> linarith [hαlt.2, hβlt.1])⟩
  · subst h
    exact ⟨iff_of_false hα0.not_lt fun h' => lt_irrefl _ h'.1, iff_of_true hα0 (Or.inl rfl)⟩
  · rcases lt_trichotomy η β with h' | h' | h'
    · have := hsgn.1 ⟨h, h'⟩
      exact ⟨iff_of_true this ⟨h, h'⟩, iff_of_false this.ne (by
        rintro (h'' | h'') <;> linarith)⟩
    · subst h'
      exact ⟨iff_of_false hβ0.not_lt fun h'' => lt_irrefl _ h''.2,
        iff_of_true hβ0 (Or.inr rfl)⟩
    · have := hsgn.2 (Or.inr h')
      exact ⟨iff_of_false this.not_gt fun h'' => h'.not_gt h''.2, iff_of_false this.ne' (by
        rintro (h'' | h'') <;> linarith)⟩

variable [T2Space N]

/-- The amount of the push. -/
private def pushAmount (b χ₀ : ℝ → ℝ) (η₁ w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  b p.1 * b p.2.1 * χ₀ ((p.2.2 - η₁) / w)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The push is a shift in the chart that keeps the height. -/
private theorem isChartShift_push (C : P.IsRimChart φ a e c R) {b : ContDiffBump (0 : ℝ)}
    (hb : b.rOut ≤ R / 4) {B L : ℝ} (hB : ∀ x, ‖fderiv ℝ b x‖ ≤ B) (hL : 0 < L) (hLR : L ≤ R / 4)
    (hBL : |B| * L < 1) {χ₀ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ₀) (hχI : ∀ u, χ₀ u ∈ Icc (0 : ℝ) 1)
    (hχout : ∀ u, 1 ≤ |u| → χ₀ u = 0) {η₁ w : ℝ} (hw : 0 < w)
    (hnearc : ∀ η, |η - η₁| ≤ w → |η - c| < R / 4) :
    IsChartShift e (pushAmount b χ₀ η₁ w) ((0 : ℝ), -L, (0 : ℝ)) ∧
      (∀ t x, P.height (chartShift e (pushAmount b χ₀ η₁ w) ((0 : ℝ), -L, (0 : ℝ)) t x) =
        P.height x) ∧
      (∀ p u, fderiv ℝ (pushAmount b χ₀ η₁ w) p ((0 : ℝ), u, (0 : ℝ)) =
        b p.1 * χ₀ ((p.2.2 - η₁) / w) * fderiv ℝ b p.2.1 u) ∧
      ∀ p ∈ tsupport (pushAmount b χ₀ η₁ w),
        p ∈ ball ((0 : ℝ), (0 : ℝ), c) R ∧ |p.2.2 - η₁| ≤ w := by
  have hR := C.pos
  set χ : ℝ × ℝ × ℝ → ℝ := pushAmount b χ₀ η₁ w with hχdef
  set d : ℝ × ℝ × ℝ := (0, -L, 0)
  set K : Set (ℝ × ℝ × ℝ) :=
    Icc (-(R / 4)) (R / 4) ×ˢ Icc (-(R / 4)) (R / 4) ×ˢ Icc (η₁ - w) (η₁ + w)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsupK : Function.support χ ⊆ K := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (mul_ne_zero_iff.1 hp).imp_left mul_ne_zero_iff.1
    refine ⟨?_, ?_, ?_⟩
    · have : |p.1| < R / 4 := by
        by_contra h
        exact h1 (b.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]; linarith [not_lt.1 h]))
      exact ⟨(abs_lt.1 this).1.le, (abs_lt.1 this).2.le⟩
    · have : |p.2.1| < R / 4 := by
        by_contra h
        exact h2 (b.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]; linarith [not_lt.1 h]))
      exact ⟨(abs_lt.1 this).1.le, (abs_lt.1 this).2.le⟩
    · have : |(p.2.2 - η₁) / w| < 1 := lt_of_not_ge fun h => h3 (hχout _ h)
      rw [abs_div, abs_of_pos hw, div_lt_one hw, abs_lt] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have htK : tsupport χ ⊆ K := closure_minimal hsupK hK.isClosed
  have hKball : ∀ p ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, p + t • d ∈ ball ((0 : ℝ), (0 : ℝ), c) R := by
    rintro p ⟨h1, h2, h3⟩ t ht
    have := hnearc p.2.2 (abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩)
    simp only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, d, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    exact ⟨abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩,
      abs_lt.2 ⟨by nlinarith [h2.1, ht.2], by nlinarith [h2.2, ht.1]⟩, by linarith⟩
  have hK0 : ∀ p ∈ K, p ∈ ball ((0 : ℝ), (0 : ℝ), c) R := fun p hp => by
    simpa using hKball p hp 0 (left_mem_Icc.2 zero_le_one)
  have hχd : ContDiff ℝ ∞ χ := ((b.contDiff.comp contDiff_fst).mul
    (b.contDiff.comp (contDiff_fst.comp contDiff_snd))).mul
      (hχ.comp (((contDiff_snd.comp contDiff_snd).sub contDiff_const).div_const w))
  have hχline : ∀ p u, fderiv ℝ χ p ((0 : ℝ), u, (0 : ℝ)) =
      b p.1 * χ₀ ((p.2.2 - η₁) / w) * (fderiv ℝ b p.2.1 u) := fun p u => by
    have h1 : HasDerivAt (fun t : ℝ => (p.1, p.2.1 + t * u, p.2.2)) ((0 : ℝ), u, (0 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) p.1).prodMk ((((hasDerivAt_id' (0 : ℝ)).mul_const u).const_add
        p.2.1 |>.congr_deriv (one_mul u)).prodMk (hasDerivAt_const (0 : ℝ) p.2.2))
    have h2 := ((hχd.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
      (by simp)
    have h3 : HasDerivAt (fun t : ℝ => b p.1 * b (p.2.1 + t * u) * χ₀ ((p.2.2 - η₁) / w))
        (b p.1 * fderiv ℝ b p.2.1 u * χ₀ ((p.2.2 - η₁) / w)) 0 :=
      ((((b.contDiff (n := 1)).differentiable (by simp) p.2.1).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((((hasDerivAt_id' (0 : ℝ)).mul_const u).const_add p.2.1).congr_deriv (one_mul u))
        (by simp)).const_mul (b p.1)).mul_const _
    rw [h2.unique h3]
    ring
  have H : IsChartShift e χ d := by
    refine ⟨C.contMDiffOn, C.contMDiffOn_symm, hχd, fun p => ⟨mul_nonneg (mul_nonneg b.nonneg
      b.nonneg) (hχI _).1, mul_le_one₀ (mul_le_one₀ b.le_one b.nonneg b.le_one) (hχI _).1
      (hχI _).2⟩, hK.of_isClosed_subset (isClosed_tsupport χ) htK,
      fun p hp => C.ball_subset (hK0 p (htK hp)),
      fun p hp t ht => C.ball_subset (hKball p (htK hp) t ht), fun p => ?_⟩
    rw [hχline p (-L)]
    have h1 : |fderiv ℝ b p.2.1 (-L)| ≤ |B| * L := by
      have := (fderiv ℝ b p.2.1).le_opNorm (-L)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hL] at this
      exact this.trans (mul_le_mul_of_nonneg_right ((hB _).trans (le_abs_self B)) hL.le)
    have h2 := hBL
    have h4 : |b p.1 * χ₀ ((p.2.2 - η₁) / w) * fderiv ℝ b p.2.1 (-L)| ≤ |B| * L := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg b.nonneg (hχI _).1)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (mul_le_one₀ b.le_one (hχI _).1 (hχI _).2)).trans h1
    linarith [neg_abs_le (b p.1 * χ₀ ((p.2.2 - η₁) / w) * fderiv ℝ b p.2.1 (-L))]
  refine ⟨H, fun t x => ?_, hχline, fun p hp => ⟨hK0 p (htK hp),
    abs_le.2 ⟨by linarith [(htK hp).2.2.1], by linarith [(htK hp).2.2.2]⟩⟩⟩
  by_cases hx : x ∈ e.source
  · obtain ⟨hs', he⟩ := H.map_mem_source hx t
    rw [← C.fst_eq _ hs', he, ← C.fst_eq x hx]
    simp [d]
  · rw [chartShift, if_neg hx]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- In a rim chart the height and `Im φ` are linear. -/
private theorem fderiv_rim_coordinates (C : P.IsRimChart φ a e c R) {x : N} (hx : x ∈ e.source)
    (u : ℝ × ℝ × ℝ) : fderiv ℝ (P.height ∘ e.symm) (e x) u = u.1 ∧
      fderiv ℝ ((fun y => (φ y).im) ∘ e.symm) (e x) u = a⁻¹ * u.2.1 := by
  have h1 : P.height ∘ e.symm =ᶠ[𝓝 (e x)] Prod.fst := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
    rw [comp_apply, ← C.fst_eq _ (e.map_target hz), e.right_inv hz]
  have h2 : (fun y => (φ y).im) ∘ e.symm =ᶠ[𝓝 (e x)] fun z => a⁻¹ * z.2.1 := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
    have h := C.snd_eq _ (e.map_target hz)
    rw [e.right_inv hz] at h
    rw [comp_apply, h, ← mul_assoc, inv_mul_cancel₀ C.ne_zero, one_mul]
  constructor
  · rw [h1.fderiv_eq, fderiv_fst]; rfl
  · rw [h2.fderiv_eq, ((hasFDerivAt_fst.comp (e x) hasFDerivAt_snd).const_mul a⁻¹ :
      HasFDerivAt (fun z : ℝ × ℝ × ℝ => a⁻¹ * z.2.1) _ (e x)).fderiv]
    rfl

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The derivative of a pushed sign in the coordinates. -/
private theorem fderiv_shifted (C : P.IsRimChart φ a e c R) {s : N → ℝ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) {χ : ℝ × ℝ × ℝ → ℝ} {d : ℝ × ℝ × ℝ}
    (H : IsChartShift e χ d) {t : ℝ} {x : N} (hxs : x ∈ e.source) {v : ℝ × ℝ × ℝ}
    (hv : e (chartShift e χ d t x) = v) (u : ℝ × ℝ × ℝ) :
    fderiv ℝ ((fun y => s (chartShift e χ d t y)) ∘ e.symm) (e x) u =
      a⁻¹ * fderiv ℝ (fun z => a * s (e.symm z)) v
        (u + (Real.smoothTransition t * fderiv ℝ χ (e x) u) • d) := by
  set G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z => z + (Real.smoothTransition t * χ z) • d
  set F : ℝ × ℝ × ℝ → ℝ := fun z => a * s (e.symm z)
  have heq : (fun y => s (chartShift e χ d t y)) ∘ e.symm =ᶠ[𝓝 (e x)]
      fun z => a⁻¹ * F (G z) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hxs)] with z hz
    simp only [comp_apply, F, chartShift, if_pos (e.map_target hz), e.right_inv hz, G]
    rw [← mul_assoc, inv_mul_cancel₀ C.ne_zero, one_mul]
  have hG : HasFDerivAt G (fderiv ℝ G (e x)) (e x) :=
    ((differentiable_id.add (((H.contDiff.differentiable (by simp)).const_mul _).smul_const d))
      (e x)).hasFDerivAt
  have hGx : G (e x) = v := (H.map_mem_source hxs t).2.symm.trans hv
  have htg : G (e x) ∈ e.target := H.add_mem_target (e.map_source hxs) t
  have hF : HasFDerivAt F (fderiv ℝ F (G (e x))) (G (e x)) :=
    (((contMDiffOn_const.mul (hs.comp_contMDiffOn C.contMDiffOn_symm)).contDiffOn.contDiffAt
      (e.open_target.mem_nhds htg)).differentiableAt (by simp)).hasFDerivAt
  have hFG : HasFDerivAt (fun z => a⁻¹ * F (G z))
      (a⁻¹ • (fderiv ℝ F (G (e x))).comp (fderiv ℝ G (e x))) (e x) :=
    (hF.comp (e x) hG).const_mul a⁻¹
  rw [heq.fderiv_eq, hFG.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, G,
    H.fderiv_apply]
  rw [show e x + (Real.smoothTransition t * χ (e x)) • d = v from hGx]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- At a crossing made by a push the height, the sign and `Im φ` are independent. -/
private theorem surjective_pushed (C : P.IsRimChart φ a e c R) (hφ : P.IsSheet φ) {s : N → ℝ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) {x : N} (hxs : x ∈ e.source) {A : ℝ × ℝ × ℝ →L[ℝ] ℝ}
    (hA : ∀ u, fderiv ℝ (s ∘ e.symm) (e x) u = a⁻¹ * A u)
    (hne : A ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, s y, (φ y).im)) x) := by
  set T : N → ℝ × ℝ × ℝ := fun y => (P.height y, s y, (φ y).im)
  have hT : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) T x :=
    ((P.isCompactSide.contMDiff.prodMk_space (hs.prodMk_space hφ.contMDiff_im)) x
      ).mdifferentiableAt (by simp)
  have hcomp : ∀ (f : N → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      DifferentiableAt ℝ (f ∘ e.symm) (e x) := fun f hf =>
    (((hf.comp_contMDiffOn C.contMDiffOn_symm).contDiffOn).contDiffAt
      (e.open_target.mem_nhds (e.map_source hxs))).differentiableAt (by simp)
  have hTd : ∀ u, fderiv ℝ (T ∘ e.symm) (e x) u = (u.1, a⁻¹ * A u, a⁻¹ * u.2.1) := fun u => by
    rw [show T ∘ e.symm = fun z => ((P.height ∘ e.symm) z, (s ∘ e.symm) z,
      ((fun y => (φ y).im) ∘ e.symm) z) from rfl,
      ((hcomp _ P.isCompactSide.contMDiff).hasFDerivAt.prodMk
        ((hcomp _ hs).hasFDerivAt.prodMk (hcomp _ hφ.contMDiff_im).hasFDerivAt)).fderiv]
    exact Prod.ext (fderiv_rim_coordinates C hxs u).1
      (Prod.ext (hA u) (fderiv_rim_coordinates C hxs u).2)
  intro z
  set u₁ : ℝ × ℝ × ℝ := (z.1, a * z.2.2, 0)
  set l := (a * z.2.1 - A u₁) / A ((0 : ℝ), (0 : ℝ), (1 : ℝ))
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) e.symm (e x)
    (u₁ + l • ((0 : ℝ), (0 : ℝ), (1 : ℝ))), ?_⟩
  refine (fderiv_comp_symm C.contMDiffOn_symm hxs hT _).symm.trans ((hTd _).trans ?_)
  refine Prod.ext (by simp [u₁]) (Prod.ext ?_ ?_)
  · show a⁻¹ * A (u₁ + l • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) = z.2.1
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, add_sub_cancel, ← mul_assoc,
      inv_mul_cancel₀ C.ne_zero, one_mul]
  · simp [u₁, ← mul_assoc, inv_mul_cancel₀ C.ne_zero]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A sign that is negative and positive on the axis takes both signs on both sides of it, so each
component of the edge off the rim that meets the chart has both. -/
theorem IsRimChart.exists_sign_beside (C : P.IsRimChart φ a e c R) {s : N → ℝ} (hs : Continuous s)
    {η₁ η₂ : ℝ} (h₁ : |η₁ - c| < R) (h₂ : |η₂ - c| < R)
    (hg₁ : a * s (e.symm ((0 : ℝ), (0 : ℝ), η₁)) < 0)
    (hg₂ : 0 < a * s (e.symm ((0 : ℝ), (0 : ℝ), η₂))) {b' : ℝ} (hb' : b' ≠ 0) {x : N}
    (hxs : x ∈ e.source) (hxB : e x ∈ ball ((0 : ℝ), (0 : ℝ), c) R)
    (hxF : x ∈ P.edge \ P.rim φ) :
    ∃ p ∈ connectedComponentIn (P.edge \ P.rim φ) x, b' * s p < 0 := by
  have hσ : (e x).2.1 ≠ 0 := fun h =>
    hxF.2 ((C.mem_rim_iff x hxs).2 ⟨(C.fst_eq x hxs).trans hxF.1, h⟩)
  obtain ⟨η, hη, hsgn⟩ : ∃ η, |η - c| < R ∧
      b' / a * (a * s (e.symm ((0 : ℝ), (0 : ℝ), η))) < 0 := by
    rcases lt_or_gt_of_ne (div_ne_zero hb' C.ne_zero) with h | h
    · exact ⟨η₂, h₂, mul_neg_of_neg_of_pos h hg₂⟩
    · exact ⟨η₁, h₁, mul_neg_of_pos_of_neg h hg₁⟩
  rw [← mul_assoc, div_mul_cancel₀ _ C.ne_zero] at hsgn
  have hv := (C.symm_mem_rim hη).1
  have hc1 : ContinuousAt (fun v => b' * s (e.symm v)) ((0 : ℝ), (0 : ℝ), η) :=
    continuousAt_const.mul (hs.continuousAt.comp (e.continuousAt_symm (C.ball_subset hv)))
  have hc2 : ContinuousAt (fun t : ℝ => ((0 : ℝ), t * (e x).2.1, η)) 0 := by fun_prop
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((0 : ℝ), t * (e x).2.1, η) ∈ ball ((0 : ℝ), (0 : ℝ), c) R ∧
      b' * s (e.symm ((0 : ℝ), t * (e x).2.1, η)) < 0 := by
    refine ((hc2.eventually_mem (isOpen_ball.mem_nhds (by simpa using hv))).and
      ((ContinuousAt.comp (g := fun v => b' * s (e.symm v))
        (by simpa using hc1) hc2).eventually (gt_mem_nhds ?_))).filter_mono nhdsWithin_le_nhds
    simpa using hsgn
  obtain ⟨t, ⟨htb, hts⟩, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  set p := e.symm ((0 : ℝ), t * (e x).2.1, η)
  have hps : p ∈ e.source := e.map_target (C.ball_subset htb)
  have hep : e p = ((0 : ℝ), t * (e x).2.1, η) := e.right_inv (C.ball_subset htb)
  have hpe : p ∈ P.edge := by
    show P.height p = 0
    rw [← C.fst_eq p hps, hep]
  have hne : (e p).2.1 ≠ 0 := by rw [hep]; exact mul_ne_zero (ne_of_gt ht) hσ
  refine ⟨p, ?_, hts⟩
  rw [C.connectedComponentIn_eq hxs hps hxB (hep ▸ htb) hxF.1 hpe (by
      rw [hep]
      show 0 < (e x).2.1 * (t * (e x).2.1)
      rw [mul_left_comm]
      exact mul_pos ht (mul_self_pos.2 hσ))]
  exact mem_connectedComponentIn ⟨hpe, fun h => hne ((C.mem_rim_iff p hps).1 h).2⟩

/-- **Pushing a suture over the rim.** If the sign times `a` is positive on the rim in a chart and
somewhere negative in the components just under its centre, a finger move supported in the chart
makes it negative on one interval of the rim about the centre and nowhere else in the chart. -/
theorem IsRimChart.exists_move_push (C : P.IsRimChart φ a e c R) (hφ : P.IsSheet φ) {s : N → ℝ}
    (hs : P.IsCrossingSign φ s) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ η, |η - c| < R → 0 < a * s (e.symm ((0 : ℝ), (0 : ℝ), η)))
    (hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ),
      ∃ w ∈ connectedComponentIn (P.edge \ P.rim φ) (e.symm ((0 : ℝ), t, c)), a * s w < 0) :
    ∃ (s' : N → ℝ) (α β : ℝ),
      P.IsFingerMove φ (e.source ∩ e ⁻¹' ball ((0 : ℝ), (0 : ℝ), c) R) s s' ∧
      c - r < α ∧ α < β ∧ β < c + r ∧ ∀ η, |η - c| < R →
        (a * s' (e.symm ((0 : ℝ), (0 : ℝ), η)) < 0 ↔ η ∈ Ioo α β) ∧
        (s' (e.symm ((0 : ℝ), (0 : ℝ), η)) = 0 ↔ η = α ∨ η = β) := by
  have hR := C.pos
  let b : ContDiffBump (0 : ℝ) := ⟨R / 8, R / 4, by linarith, by linarith⟩
  obtain ⟨B, hB⟩ := (b.contDiff (n := 1).continuous_fderiv one_ne_zero
    ).bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  set y₀ : ℝ := min (R / 8) (1 / (|B| + 1))
  have hy₀ : 0 < y₀ := lt_min (by linarith) (by positivity)
  have hyR : y₀ ≤ R / 8 := min_le_left _ _
  obtain ⟨y, hyw, hy1, hy2⟩ :=
    (hneg.and (Ioo_mem_nhdsLT (show -y₀ < (0 : ℝ) by linarith))).exists
  obtain ⟨s₁, hm₁, hs₁y⟩ := hs.exists_move_neg hφ hyw
  have hs₁ := hm₁.isCrossingSign
  have haxis : ∀ η, |η - c| < R →
      s₁ (e.symm ((0 : ℝ), (0 : ℝ), η)) = s (e.symm ((0 : ℝ), (0 : ℝ), η)) := fun η hη =>
    (hm₁.eventuallyEq _ (C.symm_mem_rim hη).2 (notMem_empty _)).self_of_nhds
  set r₁ := min r (R / 4)
  have hr₁ : 0 < r₁ := lt_min hr (by linarith)
  have hr₁R : r₁ ≤ R / 4 := min_le_right _ _
  obtain ⟨θ, η₁, hθy, hθ0, hη₁, hzero, habove, hD⟩ := exists_good_zero C hs₁ hr₁ (by linarith)
    hy2 (by linarith) (fun η hη => by
      rw [haxis η (by linarith)]; exact hpos η (by linarith)) hs₁y
  obtain ⟨χ₀, hχ, hχI, hχ0, hχout, hχd⟩ := exists_profile
  set F : ℝ × ℝ × ℝ → ℝ := fun v => a * s₁ (e.symm v)
  have hin : ∀ t η, |t| ≤ y₀ → |η - c| < r₁ → ((0 : ℝ), t, η) ∈ e.target := fun t η ht hη =>
    C.ball_subset (by
      simp only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_zero, max_lt_iff]
      exact ⟨hR, by linarith, by linarith⟩)
  obtain ⟨L, w, hL, hLy, hw, hnearc, hmid, hup, hprof⟩ := exists_window (F := F) e.open_target
    (contMDiffOn_const.mul (hs₁.contMDiff.comp_contMDiffOn C.contMDiffOn_symm)).contDiffOn
    hχ hχI hχ0 hχout hχd hθ0 (show -θ < y₀ by linarith) hη₁ hin hzero habove hD
  choose! g' hgd hg'eq hsteep using hprof
  have hBL : |B| * L < 1 := by
    have h3 : y₀ * (|B| + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [abs_nonneg B]
  obtain ⟨H, hh, hline, hsupp⟩ := isChartShift_push C (b := b) le_rfl hB hL (by linarith) hBL
    hχ hχI hχout hw fun η hη => (hnearc η hη).trans_le hr₁R
  set χ := pushAmount b χ₀ η₁ w
  set d : ℝ × ℝ × ℝ := ((0 : ℝ), -L, (0 : ℝ))
  have hb01 : b (0 : ℝ) = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  have hχaxis : ∀ η, χ ((0 : ℝ), (0 : ℝ), η) = χ₀ ((η - η₁) / w) := fun η => by
    simp [χ, pushAmount, hb01]
  set s' : N → ℝ := fun x => s₁ (chartShift e χ d 1 x)
  have hread : ∀ η, |η - c| < R → a * s' (e.symm ((0 : ℝ), (0 : ℝ), η)) =
      F ((0 : ℝ), -(L * χ₀ ((η - η₁) / w)), η) := fun η hη => by
    have hv := C.ball_subset (C.symm_mem_rim hη).1
    show a * s₁ (chartShift e χ d 1 (e.symm ((0 : ℝ), (0 : ℝ), η))) = _
    rw [chartShift, if_pos (e.map_target hv), e.right_inv hv, Real.smoothTransition.one, one_mul,
      hχaxis]
    simp [F, d, mul_comm]
  have hgout : ∀ η, w ≤ |η - η₁| → |η - c| < R →
      0 < F ((0 : ℝ), -(L * χ₀ ((η - η₁) / w)), η) := fun η hη hηc => by
    rw [hχout _ (by rw [abs_div, abs_of_pos hw]; exact (one_le_div hw).2 hη), mul_zero, neg_zero]
    show 0 < a * s₁ _
    rw [haxis η hηc]
    exact hpos η hηc
  have hendL : |η₁ - w - c| < R := (hnearc _ (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hw])).trans_le (by linarith)
  have hendR : |η₁ + w - c| < R := (hnearc _ (by
    rw [add_sub_cancel_left, abs_of_pos hw])).trans_le (by linarith)
  have hη₁R : |η₁ - c| < R := by linarith
  have hgR := hgout _ (by rw [add_sub_cancel_left, abs_of_pos hw]) hendR
  have hgmid : F ((0 : ℝ), -(L * χ₀ ((η₁ - η₁) / w)), η₁) < 0 := by
    rwa [sub_self, zero_div, hχ0, mul_one]
  obtain ⟨α, β, hα, hβ, hpat⟩ := exists_sign_pattern hw hgd hsteep hgmid
    (hgout _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hw]) hendL) hgR hgout
  have hsrc : ∀ x ∈ e.symm '' tsupport χ, x ∈ e.source ∧
      e x ∈ ball ((0 : ℝ), (0 : ℝ), c) R ∧ |(e x).2.2 - η₁| ≤ w := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' := C.ball_subset (hsupp v hv).1
    rw [e.right_inv hv']
    exact ⟨e.map_target hv', hsupp v hv⟩
  have hsm : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => s₁ (chartShift e χ d t y) := fun t =>
    hs₁.contMDiff.comp (H.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hpt : ∀ t x, x ∈ P.rim φ → x ∈ e.symm '' tsupport χ → s₁ (chartShift e χ d t x) = 0 →
      ∃ η, x ∈ e.source ∧ e x = ((0 : ℝ), (0 : ℝ), η) ∧ |η - η₁| ≤ w ∧
        e (chartShift e χ d t x) =
          ((0 : ℝ), -(L * (Real.smoothTransition t * χ₀ ((η - η₁) / w))), η) ∧
        F ((0 : ℝ), -(L * (Real.smoothTransition t * χ₀ ((η - η₁) / w))), η) = 0 := by
    intro t x hx hxK h0
    obtain ⟨hxs, -, hη⟩ := hsrc x hxK
    obtain ⟨h1, h2⟩ := (C.mem_rim_iff x hxs).1 hx
    have hex : e x = ((0 : ℝ), (0 : ℝ), (e x).2.2) := Prod.ext h1 (Prod.ext h2 rfl)
    obtain ⟨hms, hme⟩ := H.map_mem_source hxs t
    have hpt : e (chartShift e χ d t x) =
        ((0 : ℝ), -(L * (Real.smoothTransition t * χ₀ (((e x).2.2 - η₁) / w))), (e x).2.2) := by
      rw [hme, hex, hχaxis]
      simp [d, mul_comm]
    refine ⟨_, hxs, hex, hη, hpt, ?_⟩
    rw [← hpt]
    simp [F, e.left_inv hms, h0]
  have hbz : fderiv ℝ b (0 : ℝ) = 0 := by
    rw [(b.eventuallyEq_one_of_mem_ball (mem_ball_self b.rIn_pos)).fderiv_eq]
    simp
  have hallow : ∀ t, ∀ x ∈ P.rim φ, x ∈ e.symm '' tsupport χ → s₁ (chartShift e χ d t x) = 0 →
      ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v = (0 : ℝ) ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => s₁ (chartShift e χ d t y)) x v := by
    intro t x hx hxK h0
    obtain ⟨η, hxs, hex, hη, hv, hF0⟩ := hpt t x hx hxK h0
    have hDt := hup η hη _ ⟨mul_nonneg (Real.smoothTransition.nonneg t) (hχI _).1,
      mul_le_one₀ (Real.smoothTransition.le_one t) (hχI _).1 (hχI _).2⟩ hF0
    refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) e.symm (e x) ((0 : ℝ), a, (0 : ℝ)), ?_, ?_, ?_⟩
    · exact (fderiv_comp_symm C.contMDiffOn_symm hxs
        ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) _).symm.trans
          (fderiv_rim_coordinates C hxs _).1
    · refine lt_of_lt_of_eq (one_pos : (0 : ℝ) < 1) (Eq.trans ?_ (fderiv_comp_symm
        C.contMDiffOn_symm hxs ((hφ.contMDiff_im x).mdifferentiableAt (by simp)) _))
      rw [(fderiv_rim_coordinates C hxs _).2]
      exact (inv_mul_cancel₀ C.ne_zero).symm
    · refine lt_of_lt_of_eq hDt (Eq.trans ?_ (fderiv_comp_symm C.contMDiffOn_symm hxs
        ((hsm t x).mdifferentiableAt (by simp)) _))
      rw [fderiv_shifted C hs₁.contMDiff H hxs hv, hex, hline, hbz]
      simp only [zero_apply, mul_zero, zero_smul, add_zero]
      rw [show ((0 : ℝ), a, (0 : ℝ)) = a • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by simp, map_smul,
        smul_eq_mul, inv_mul_cancel_left₀ C.ne_zero]
  have hcross : ∀ x ∈ P.rim φ, x ∈ e.symm '' tsupport χ → s₁ (chartShift e χ d 1 x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, s₁ (chartShift e χ d 1 y), (φ y).im)) x) := by
    intro x hx hxK h0
    obtain ⟨η, hxs, hex, hη, hv, hF0⟩ := hpt 1 x hx hxK h0
    rw [Real.smoothTransition.one, one_mul] at hv hF0
    set v : ℝ × ℝ × ℝ := ((0 : ℝ), -(L * χ₀ ((η - η₁) / w)), η)
    refine surjective_pushed C hφ (hsm 1) hxs
      (A := (fderiv ℝ F v).comp
        (ContinuousLinearMap.id ℝ _ + (fderiv ℝ χ (e x)).smulRight d)) (fun u => ?_) ?_
    · rw [fderiv_shifted C hs₁.contMDiff H hxs hv, Real.smoothTransition.one, one_mul]
      rfl
    · have h1 : HasDerivAt (fun t : ℝ => ((0 : ℝ), (0 : ℝ), t)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) η :=
        (hasDerivAt_const η (0 : ℝ)).prodMk
          ((hasDerivAt_const η (0 : ℝ)).prodMk (hasDerivAt_id' η))
      have h2 := ((H.contDiff.differentiable (by simp)) (e x)).hasFDerivAt.comp_hasDerivAt_of_eq η
        h1 hex
      rw [show χ ∘ (fun t : ℝ => ((0 : ℝ), (0 : ℝ), t)) = fun t => χ₀ ((t - η₁) / w) from
        funext hχaxis] at h2
      have h3 : HasDerivAt (fun t => χ₀ ((t - η₁) / w)) (deriv χ₀ ((η - η₁) / w) / w) η :=
        (((hχ.differentiable (by simp)) ((η - η₁) / w)).hasDerivAt.comp_of_eq η
          (((hasDerivAt_id' η).sub_const η₁).div_const w) rfl).congr_deriv (mul_one_div _ _)
      show fderiv ℝ F v (((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
        fderiv ℝ χ (e x) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) • d) ≠ 0
      rw [h2.unique h3, show ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + (deriv χ₀ ((η - η₁) / w) / w) • d =
        ((0 : ℝ), -(L * (deriv χ₀ ((η - η₁) / w) / w)), (1 : ℝ)) by simp [d, mul_comm],
        ← hg'eq η hη]
      rcases hsteep η hη hF0 with h | h
      · exact h.2.ne'
      · exact h.2.ne
  have hkeep : ∀ (z : N) (b' : ℝ),
      (∃ x ∈ connectedComponentIn (P.edge \ P.rim φ) z, b' * s₁ x < 0) →
        ∃ x ∈ connectedComponentIn (P.edge \ P.rim φ) z, b' * s' x < 0 := by
    rintro z b' ⟨x, hx, hxb⟩
    by_cases hxK : x ∈ e.symm '' tsupport χ
    swap
    · refine ⟨x, hx, ?_⟩
      show b' * s₁ (chartShift e χ d 1 x) < 0
      rw [IsChartShift.apply_eq_self hxK]
      exact hxb
    obtain ⟨hxs, hxB, -⟩ := hsrc x hxK
    rw [_root_.connectedComponentIn_eq hx]
    exact C.exists_sign_beside (hsm 1).continuous hη₁R hendR (by rw [hread η₁ hη₁R]; exact hgmid)
      (by rw [hread _ hendR]; exact hgR) (fun h => by simp [h] at hxb) hxs hxB
      (connectedComponentIn_subset _ _ hx)
  have hm₂ : P.IsFingerMove φ (e.source ∩ e ⁻¹' ball ((0 : ℝ), (0 : ℝ), c) R) s₁ s' :=
    hs₁.isFingerMove_shift hφ.contMDiff_im H hh
      (fun x hx => ⟨(hsrc x hx.1).1, (hsrc x hx.1).2.1⟩) hallow hcross hkeep
  refine ⟨s', α, β, (hm₁.trans hm₂).mono (by rw [empty_union]; exact inter_subset_left), ?_, by linarith [hα.2, hβ.1], ?_,
    fun η hη => ?_⟩
  · linarith [(abs_lt.1 (hnearc α (abs_le.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩))).1,
      min_le_left r (R / 4)]
  · linarith [(abs_lt.1 (hnearc β (abs_le.2 ⟨by linarith [hβ.1], by linarith [hβ.2]⟩))).2,
      min_le_left r (R / 4)]
  · rw [← (hpat η hη).1, ← (hpat η hη).2, ← hread η hη, mul_eq_zero, or_iff_right C.ne_zero]
    exact ⟨Iff.rfl, Iff.rfl⟩

end Canon.Sutured.Piece
