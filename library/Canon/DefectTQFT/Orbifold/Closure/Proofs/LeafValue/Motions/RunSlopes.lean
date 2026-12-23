/-
Rises and turns of a curve pressed onto the level of a run.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RunLevel

/-!
# Rises and turns on the level of a run

A curve in the middle of a band with place `u` and height `T` gets by the squash the level at its
place and `ε` times its height.  For small `ε` it rises or falls as the staircase does where that
has a slope, and as the old height says where the staircase rests.  At a simple turn of the
staircase it turns once, nondegenerately.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_signChange`: one simple zero of a changing sign.
* `FurtherProofs.Orbifold.eventually_rise_add`: one sign along a path that is smooth there only.
* `FurtherProofs.Orbifold.eventually_rimTurn`: the turn at a rim.
-/

open Set Filter Topology FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- A function that is not negative on a compact set, plus a small multiple of one that is
positive at its zeros, is positive. -/
theorem eventually_pos_add {I : Set ℝ} (hI : IsCompact I) {f g : ℝ → ℝ} (hf : ContinuousOn f I)
    (hg : ContinuousOn g I) (h0 : ∀ s ∈ I, 0 ≤ f s) (hz : ∀ s ∈ I, f s = 0 → 0 < g s) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ I, 0 < f s + ε * g s := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact .of_forall fun ε s hs => hs.elim
  obtain ⟨s₀, hs₀, hmin⟩ := hI.exists_isMinOn hne
    (f := fun s => max (f s) (g s)) (hf.sup hg)
  have hm : 0 < max (f s₀) (g s₀) := by
    rcases (h0 s₀ hs₀).eq_or_lt with h | h
    · exact lt_max_of_lt_right (hz s₀ hs₀ h.symm)
    · exact lt_max_of_lt_left h
  obtain ⟨B, hB⟩ := hI.exists_bound_of_continuousOn hg
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * B < max (f s₀) (g s₀) :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (eventually_lt_nhds (by simpa using hm))
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ε hε (hε0 : 0 < ε) s hs
  have hle : max (f s₀) (g s₀) ≤ max (f s) (g s) := hmin hs
  rcases le_total (g s) (f s) with h | h
  · rw [max_eq_left h] at hle
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 (hB s hs)).1 hε0.le]
  · rw [max_eq_right h] at hle
    nlinarith [h0 s hs]

/-- A simple change of sign stays one under a small multiple of any other function. -/
theorem eventually_exists_signChange {s₁ s₀ s₂ : ℝ} (h₁ : s₁ < s₀) (h₂ : s₀ < s₂) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hl : ∀ s ∈ Ico s₁ s₀, 0 < f s) (hr : ∀ s ∈ Ioc s₀ s₂, f s < 0) (hd : deriv f s₀ < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ t ∈ Ioo s₁ s₂, f t + ε * g t = 0 ∧
      (∀ s ∈ Ico s₁ t, 0 < f s + ε * g s) ∧ (∀ s ∈ Ioc t s₂, f s + ε * g s < 0) ∧
      deriv f t + ε * deriv g t < 0 := by
  have hfd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hgd : Continuous (deriv g) := hg.continuous_deriv le_rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hfd.continuousAt.eventually (eventually_lt_nhds hd)).and
      (Ioo_mem_nhds h₁ h₂ : Ioo s₁ s₂ ∈ 𝓝 s₀))
  set a := s₀ - δ
  set b := s₀ + δ
  have hin : ∀ s ∈ Icc a b, deriv f s < 0 ∧ s ∈ Ioo s₁ s₂ := fun s hs =>
    hball (by rw [Real.closedBall_eq_Icc]; exact hs)
  have ha : s₁ < a := (hin a ⟨le_rfl, by linarith⟩).2.1
  have hb : b < s₂ := (hin b ⟨by linarith, le_rfl⟩).2.2
  have hgc := hg.continuous
  have hfc := hf.continuous
  filter_upwards [eventually_pos_add isCompact_Icc hfc.continuousOn hgc.continuousOn
      (I := Icc s₁ a) (fun s hs => (hl s ⟨hs.1, by linarith [hs.2]⟩).le)
      (fun s hs e => absurd e (hl s ⟨hs.1, by linarith [hs.2]⟩).ne'),
    eventually_pos_add isCompact_Icc (f := fun s => -f s) (g := fun s => -g s)
      hfc.neg.continuousOn hgc.neg.continuousOn (I := Icc b s₂)
      (fun s hs => neg_nonneg.2 (hr s ⟨by linarith [hs.1], hs.2⟩).le)
      (fun s hs e => absurd (neg_eq_zero.1 e) (hr s ⟨by linarith [hs.1], hs.2⟩).ne),
    eventually_pos_add isCompact_Icc (f := fun s => -deriv f s) (g := fun s => -deriv g s)
      hfd.neg.continuousOn hgd.neg.continuousOn (I := Icc a b)
      (fun s hs => neg_nonneg.2 (hin s hs).1.le)
      (fun s hs e => absurd (neg_eq_zero.1 e) (hin s hs).1.ne)] with ε hleft hright hmid
  set F : ℝ → ℝ := fun s => f s + ε * g s
  have hFd : ∀ s, HasDerivAt F (deriv f s + ε * deriv g s) s := fun s =>
    (hf.differentiable one_ne_zero s).hasDerivAt.add
      ((hg.differentiable one_ne_zero s).hasDerivAt.const_mul ε)
  have hanti : StrictAntiOn F (Icc a b) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun s _ => (hFd s).continuousAt.continuousWithinAt) fun s hs => by
      rw [(hFd s).deriv]
      linarith [hmid s (interior_subset hs)]
  have hFa : 0 < F a := hleft a ⟨ha.le, le_rfl⟩
  have hFb : F b < 0 := by
    have : 0 < -f b + ε * -g b := hright b ⟨le_rfl, hb.le⟩
    simp only [F]
    linarith
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' (by linarith : a ≤ b)
    (fun s _ => (hFd s).continuousAt.continuousWithinAt) ⟨hFb.le, hFa.le⟩
  refine ⟨t, (hin t ht).2, e, fun s hs => ?_, fun s hs => ?_, by linarith [hmid t ht]⟩
  · rcases le_or_gt s a with h | h
    · exact hleft s ⟨hs.1, h⟩
    · exact e.symm.trans_lt (hanti ⟨h.le, hs.2.le.trans ht.2⟩ ht hs.2)
  · rcases le_or_gt b s with h | h
    · linarith [hright s ⟨h, hs.2⟩]
    · exact (hanti ht ⟨ht.1.trans hs.1.le, h.le⟩ hs.1).trans_eq e

variable {A : ℝ} {φ u T : ℝ → ℝ}

/-- A function smooth near a compact set of times has a smooth one with its germs there. -/
theorem exists_contDiff_two_of_contDiffAt {I : Set ℝ} (hI : IsCompact I)
    (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) :
    ∃ v : ℝ → ℝ, ContDiff ℝ 2 v ∧ ∀ t ∈ I, v =ᶠ[𝓝 t] u := by
  have hU : IsOpen {t | ContDiffAt ℝ 2 u t} :=
    isOpen_iff_mem_nhds.2 fun t (ht : ContDiffAt ℝ 2 u t) => ht.eventually (by simp)
  obtain ⟨w, hw, -, hw1, S, hS, hSU, hw0⟩ :=
    Manifold.exists_contDiff_eq_one_near hI hU fun t ht => hu t ht
  refine ⟨fun t => w t * u t, contDiff_iff_contDiffAt.2 fun t => ?_, fun t ht => ?_⟩
  · by_cases h : t ∈ S
    · exact (hw.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt.mul (hSU h)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hS.isClosed.isOpen_compl.mem_nhds h) fun s hs => by simp [hw0 s hs])
  · exact (eventually_nhdsSet_iff_forall.1 hw1 t ht).mono fun s hs => by simp [hs]

/-- The velocity of a small multiple of a height on the height of a level. -/
theorem hasDerivAt_level_add {ε t : ℝ} (hφ : ContDiff ℝ ∞ φ) (hu : DifferentiableAt ℝ u t)
    (hT : DifferentiableAt ℝ T t) :
    HasDerivAt (fun s => A * φ (u s) + ε * T s)
      (A * deriv φ (u t) * deriv u t + ε * deriv T t) t :=
  (((((hφ.differentiable (by simp)) (u t)).hasDerivAt.comp t hu.hasDerivAt).const_mul A).add
    (hT.hasDerivAt.const_mul ε)).congr_deriv (by ring)

/-- **One sign along a path smooth at its times**: the level has the sign of `σ` along it or
rests, and where it rests the height of the path has it. -/
theorem eventually_rise_add {I : Set ℝ} {σ : ℝ} (hI : IsCompact I) (hφ : ContDiff ℝ ∞ φ)
    (hu : ∀ t ∈ I, ContDiffAt ℝ ∞ u t) (hT : ∀ t ∈ I, ContDiffAt ℝ ∞ T t)
    (h0 : ∀ t ∈ I, 0 ≤ σ * (A * deriv φ (u t) * deriv u t))
    (hz : ∀ t ∈ I, σ * (A * deriv φ (u t) * deriv u t) = 0 → 0 < σ * deriv T t) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ I, 0 < σ * deriv (fun t => A * φ (u t) + ε * T t) t := by
  obtain ⟨u', hu', heu⟩ := exists_contDiff_two_of_contDiffAt hI fun t ht =>
    (hu t ht).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨T', hT', heT⟩ := exists_contDiff_two_of_contDiffAt hI fun t ht =>
    (hT t ht).of_le (WithTop.coe_le_coe.2 le_top)
  have hdu := hu'.continuous_deriv (by norm_num)
  have hdT := hT'.continuous_deriv (by norm_num)
  have e : ∀ t ∈ I, u' t = u t ∧ deriv u' t = deriv u t ∧ deriv T' t = deriv T t := fun t ht =>
    ⟨(heu t ht).self_of_nhds, (heu t ht).deriv_eq, (heT t ht).deriv_eq⟩
  filter_upwards [eventually_pos_add hI (f := fun t => σ * (A * deriv φ (u' t) * deriv u' t))
    (g := fun t => σ * deriv T' t)
    (continuous_const.mul ((continuous_const.mul ((hφ.continuous_deriv (by simp)).comp
      hu'.continuous)).mul hdu)).continuousOn (continuous_const.mul hdT).continuousOn
    (fun t ht => by rw [(e t ht).1, (e t ht).2.1]; exact h0 t ht)
    (fun t ht h => by
      rw [(e t ht).2.2]
      rw [(e t ht).1, (e t ht).2.1] at h
      exact hz t ht h)] with ε hε t ht
  rw [(hasDerivAt_level_add hφ ((hu t ht).differentiableAt (by simp))
    ((hT t ht).differentiableAt (by simp))).deriv, ← (e t ht).2.1, ← (e t ht).2.2, ← (e t ht).1]
  linarith [hε t ht]

/-- Once past a place from which it moves on, a path stays past it. -/
theorem lt_of_deriv_pos_of_le {v t₁ t₂ : ℝ} (ht : t₁ < t₂) (hc : ContinuousOn u (Icc t₁ t₂))
    (hpos : ∀ t ∈ Icc t₁ t₂, v ≤ u t → 0 < deriv u t) (hv : v ≤ u t₁) : u t₁ < u t₂ := by
  by_contra h
  push Not at h
  have hd : 0 < deriv u t₁ := hpos t₁ (left_mem_Icc.2 ht.le) hv
  have hev : ∀ᶠ s in 𝓝[>] t₁, u t₁ < u s := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1
        (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt).mono_left
          (nhdsWithin_mono _ fun s (hs : t₁ < s) => hs.ne') |>.eventually (eventually_gt_nhds hd),
      self_mem_nhdsWithin] with s hs (hs' : t₁ < s)
    rw [slope_def_field, lt_div_iff₀ (by linarith), zero_mul] at hs
    linarith
  obtain ⟨s, hs, hs'⟩ := (hev.and (Ioo_mem_nhdsGT ht)).exists
  obtain ⟨M, hM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht.le) hc
  have hbig : u t₁ < u M := hs.trans_le (hmax (Ioo_subset_Icc_self hs'))
  have h₁ : t₁ < M := hM.1.lt_of_ne fun e => by rw [e] at hbig; exact lt_irrefl _ hbig
  have h₂ : M < t₂ := hM.2.lt_of_ne fun e => by rw [← e] at h; exact not_lt.2 h hbig
  exact (hpos M hM (hv.trans hbig.le)).ne' ((hmax.isLocalMax (Icc_mem_nhds h₁ h₂)).deriv_eq_zero)

/-- **The turn at a rim**: the path goes on across past `hi`; the level rises to `b`, falls to
`hi` and rests, so for small `ε` the height turns once, past `last`, and ends under the height it
had there. -/
theorem eventually_rimTurn {last b hi tip : ℝ} (hA : 0 < A) (htip : 0 < tip)
    (hφ : ContDiff ℝ ∞ φ) (hlb : last < b) (hbh : b < hi)
    (hu : ∀ t ∈ Icc 0 tip, ContDiffAt ℝ ∞ u t) (hT : ∀ t ∈ Icc 0 tip, ContDiffAt ℝ ∞ T t)
    (h₀ : u 0 < last) (h₁ : hi < u tip) (hmono : ∀ t ∈ Icc 0 tip, last ≤ u t → 0 < deriv u t)
    (hrise : ∀ t ∈ Icc 0 tip, u t < b →
      0 ≤ deriv φ (u t) * deriv u t ∧ (deriv φ (u t) * deriv u t = 0 → 0 < deriv T t))
    (hup : ∀ v ∈ Ico last b, 0 < deriv φ v) (hb0 : deriv φ b = 0)
    (hb2 : deriv (deriv φ) b < 0) (hdown : ∀ v ∈ Ioo b hi, deriv φ v < 0)
    (hrest : ∀ v, hi ≤ v → deriv φ v = 0) (hlow : φ hi < φ last)
    (hfall : ∀ t ∈ Icc 0 tip, hi ≤ u t → deriv T t < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ t₀ ∈ Ioo 0 tip,
      last < u t₀ ∧
      (∀ t ∈ Ico 0 t₀, 0 < deriv (fun t => A * φ (u t) + ε * T t) t) ∧
      (∀ t ∈ Ioc t₀ tip, deriv (fun t => A * φ (u t) + ε * T t) t < 0) ∧
      iteratedDeriv 2 (fun t => A * φ (u t) + ε * T t) t₀ ≠ 0 ∧
      ∀ t ∈ Icc 0 t₀, u t = last → A * φ (u tip) + ε * T tip < A * φ (u t) + ε * T t := by
  have huc : ContinuousOn u (Icc 0 tip) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hinc : ∀ s ∈ Icc 0 tip, ∀ t ∈ Icc 0 tip, last ≤ u s → s < t → u s < u t :=
    fun s hs t ht hv hst => lt_of_deriv_pos_of_le hst (huc.mono (Icc_subset_Icc hs.1 ht.2))
      (fun r hr => hmono r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩) hv
  obtain ⟨tl, htl, hutl⟩ := intermediate_value_Ioo htip.le huc
    (⟨h₀, (hlb.trans hbh).trans h₁⟩ : last ∈ Ioo (u 0) (u tip))
  obtain ⟨tb, htb, hutb⟩ := intermediate_value_Ioo htl.2.le
    (huc.mono (Icc_subset_Icc htl.1.le le_rfl))
    (⟨by rw [hutl]; exact hlb, hbh.trans h₁⟩ : b ∈ Ioo (u tl) (u tip))
  have hb' : tb ∈ Icc 0 tip := ⟨(htl.1.trans htb.1).le, htb.2.le⟩
  obtain ⟨th, hth, huth⟩ := intermediate_value_Ioo htb.2.le
    (huc.mono (Icc_subset_Icc hb'.1 le_rfl))
    (⟨by rw [hutb]; exact hbh, h₁⟩ : hi ∈ Ioo (u tb) (u tip))
  set s₁ := (tl + tb) / 2 with hs₁
  set s₂ := (tb + th) / 2 with hs₂
  have h₁b : tl < s₁ ∧ s₁ < tb := ⟨by linarith [htb.1], by linarith [htb.1]⟩
  have h₂b : tb < s₂ ∧ s₂ < th := ⟨by linarith [hth.1], by linarith [hth.1]⟩
  have hin : ∀ {t}, tl ≤ t → t ≤ th → t ∈ Icc 0 tip := fun ha hb =>
    ⟨htl.1.le.trans ha, hb.trans hth.2.le⟩
  have hlt : ∀ t ∈ Icc 0 tip, t < tb → u t < b := fun t ht h => by
    rcases lt_or_ge (u t) last with hl | hl
    · exact hl.trans hlb
    · exact (hinc t ht tb hb' hl h).trans_eq hutb
  have hgt : ∀ t ∈ Icc 0 tip, tb < t → b < u t := fun t ht h =>
    hutb.symm.trans_lt (hinc tb hb' t ht (hlb.le.trans_eq hutb.symm) h)
  obtain ⟨u', hu', heu⟩ := exists_contDiff_two_of_contDiffAt isCompact_Icc fun t ht =>
    (hu t ht).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨T', hT', heT⟩ := exists_contDiff_two_of_contDiffAt isCompact_Icc fun t ht =>
    (hT t ht).of_le (WithTop.coe_le_coe.2 le_top)
  have e : ∀ t ∈ Icc 0 tip, u' t = u t ∧ deriv u' t = deriv u t ∧ deriv T' t = deriv T t :=
    fun t ht => ⟨(heu t ht).self_of_nhds, (heu t ht).deriv_eq, (heT t ht).deriv_eq⟩
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
  have hdu : ContDiff ℝ 1 (deriv u') := hu'.deriv'
  set f : ℝ → ℝ := fun t => A * deriv φ (u' t) * deriv u' t
  set G : ℝ → ℝ := deriv T'
  have hf : ContDiff ℝ 1 f :=
    (contDiff_const.mul ((hφ'.of_le (by simp)).comp (hu'.of_le (by norm_num)))).mul hdu
  have hG : ContDiff ℝ 1 G := hT'.deriv'
  have hfd : deriv f tb < 0 := by
    have h := ((((hφ'.differentiable (by simp) (u' tb)).hasDerivAt.comp tb
      (hu'.differentiable (by norm_num) tb).hasDerivAt).const_mul A).mul
      (hdu.differentiable one_ne_zero tb).hasDerivAt)
    rw [show deriv f tb = _ from h.deriv]
    simp only [Function.comp]
    rw [(e tb hb').1, (e tb hb').2.1, hutb, hb0]
    have hd := hmono tb hb' (hlb.le.trans_eq hutb.symm)
    nlinarith [mul_neg_of_pos_of_neg hA hb2, mul_pos hd hd]
  have hl : ∀ t ∈ Ico s₁ tb, 0 < f t := fun t ht => by
    have hm : t ∈ Icc 0 tip := hin (h₁b.1.le.trans ht.1) (ht.2.trans hth.1).le
    have hv : last < u t :=
      hutl.symm.trans_lt (hinc tl (hin le_rfl (htb.1.trans hth.1).le) t hm hutl.ge
        (h₁b.1.trans_le ht.1))
    simp only [f]
    rw [(e t hm).1, (e t hm).2.1]
    exact mul_pos (mul_pos hA (hup _ ⟨hv.le, hlt t hm ht.2⟩)) (hmono t hm hv.le)
  have hr : ∀ t ∈ Ioc tb s₂, f t < 0 := fun t ht => by
    have hm : t ∈ Icc 0 tip := hin (htb.1.trans ht.1).le (ht.2.trans h₂b.2.le)
    have hv := hgt t hm ht.1
    have hh : u t < hi := (hinc t hm th (hin (htb.1.trans hth.1).le le_rfl) (hlb.trans hv).le
      (ht.2.trans_lt h₂b.2)).trans_eq huth
    simp only [f]
    rw [(e t hm).1, (e t hm).2.1]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA (hdown _ ⟨hv, hh⟩))
      (hmono t hm (hlb.trans hv).le)
  have hflat : φ (u tip) = φ hi := by
    refine constant_of_has_deriv_right_zero hφ.continuous.continuousOn (fun v hv => ?_) (u tip)
      (right_mem_Icc.2 h₁.le)
    rw [← hrest v hv.1]
    exact (hφ.differentiable (by simp) v).hasDerivAt.hasDerivWithinAt
  have hs₁m : Icc 0 s₁ ⊆ Icc 0 tip := Icc_subset_Icc le_rfl ((h₁b.2.trans htb.2).le)
  have hs₂m : Icc s₂ tip ⊆ Icc 0 tip := Icc_subset_Icc (hb'.1.trans h₂b.1.le) le_rfl
  have hend : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (T tip - T tl) < A * (φ last - φ hi) :=
    ((continuous_id.mul continuous_const).continuousAt.eventually
      (eventually_lt_nhds (by simpa using mul_pos hA (sub_pos.2 hlow)))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hend,
    eventually_rise_add (σ := 1) (A := A) (I := Icc 0 s₁) isCompact_Icc hφ
      (fun t ht => hu t (hs₁m ht)) (fun t ht => hT t (hs₁m ht))
      (fun t ht => by
        have h := (hrise t (hs₁m ht) (hlt t (hs₁m ht) (ht.2.trans_lt h₁b.2))).1
        rw [one_mul, mul_assoc]
        positivity)
      (fun t ht h => by
        rw [one_mul, mul_assoc, mul_eq_zero] at h
        rw [one_mul]
        exact (hrise t (hs₁m ht) (hlt t (hs₁m ht) (ht.2.trans_lt h₁b.2))).2
          (h.resolve_left hA.ne')),
    eventually_rise_add (σ := -1) (A := A) (I := Icc s₂ tip) isCompact_Icc hφ
      (fun t ht => hu t (hs₂m ht)) (fun t ht => hT t (hs₂m ht))
      (fun t ht => by
        have hv := hgt t (hs₂m ht) (h₂b.1.trans_le ht.1)
        have hd := hmono t (hs₂m ht) (hlb.trans hv).le
        rcases lt_or_ge (u t) hi with hh | hh
        · nlinarith [mul_pos hA hd, hdown _ ⟨hv, hh⟩]
        · simp [hrest _ hh])
      (fun t ht h => by
        have hv := hgt t (hs₂m ht) (h₂b.1.trans_le ht.1)
        have hd := hmono t (hs₂m ht) (hlb.trans hv).le
        rcases lt_or_ge (u t) hi with hh | hh
        · nlinarith [mul_pos hA hd, hdown _ ⟨hv, hh⟩]
        · linarith [hfall t (hs₂m ht) hh]),
    eventually_exists_signChange h₁b.2 h₂b.1 hf hG hl hr hfd]
    with ε hε hfirst hlast ⟨t₀, ht₀, _, hbefore, hafter, hd₀⟩
  have ht₀' : t₀ ∈ Icc 0 tip := hin (h₁b.1.trans ht₀.1).le (ht₀.2.trans h₂b.2).le
  have htl' : tl ∈ Icc 0 tip := hin le_rfl (htb.1.trans hth.1).le
  have hH : ∀ t ∈ Icc 0 tip,
      deriv (fun t => A * φ (u t) + ε * T t) t = f t + ε * G t := fun t ht => by
    rw [(hasDerivAt_level_add hφ ((hu t ht).differentiableAt (by simp))
      ((hT t ht).differentiableAt (by simp))).deriv]
    simp only [f, G, (e t ht).1, (e t ht).2.1, (e t ht).2.2]
  refine ⟨t₀, ⟨(htl.1.trans h₁b.1).trans ht₀.1, (ht₀.2.trans h₂b.2).trans hth.2⟩,
    hutl.symm.trans_lt (hinc tl htl' t₀ ht₀' hutl.ge (h₁b.1.trans ht₀.1)),
    fun t ht => ?_, fun t ht => ?_, ?_, fun t ht hut => ?_⟩
  · rcases le_or_gt t s₁ with h | h
    · simpa using hfirst t ⟨ht.1, h⟩
    · rw [hH t ⟨ht.1, ht.2.le.trans ht₀'.2⟩]
      exact hbefore t ⟨h.le, ht.2⟩
  · rcases le_or_gt s₂ t with h | h
    · linarith [hlast t ⟨h, ht.2⟩]
    · rw [hH t ⟨ht₀'.1.trans ht.1.le, ht.2⟩]
      exact hafter t ⟨ht.1, h.le⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun t => A * φ (u t) + ε * T t) =ᶠ[𝓝 t₀] fun t => f t + ε * G t :=
      eventually_of_mem (Icc_mem_nhds ((htl.1.trans h₁b.1).trans ht₀.1)
        ((ht₀.2.trans h₂b.2).trans hth.2)) hH
    rw [hev.deriv_eq, ((hf.differentiable one_ne_zero t₀).hasDerivAt.fun_add
      ((hG.differentiable one_ne_zero t₀).hasDerivAt.const_mul ε)).deriv]
    exact hd₀.ne
  · have hm : t ∈ Icc 0 tip := ⟨ht.1, ht.2.trans ht₀'.2⟩
    obtain rfl : t = tl := by
      rcases lt_trichotomy t tl with h | h | h
      · linarith [hinc t hm tl htl' hut.ge h]
      · exact h
      · linarith [hinc tl htl' t hm hutl.ge h]
    rw [hflat, hutl]
    linarith

end FurtherProofs.Orbifold

end
