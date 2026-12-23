/-
Flow lines between the critical points of a handle slide in dimension three.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.OddSlide.Flow

/-!
# Flow lines of a handle slide in dimension three

A flow line between critical points of equal index runs only over `b = 0`, from `(0, 0, 0)` to
`(1, 0, 0)`.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.OddSlide

open HandleSlide (antitoneOn_of_exists antitoneOn_potential eq_of_potential_eq)

variable {lo hi b : ℝ} {x w : ℝ → ℝ}

/-- The potential of `w` does not rise along a path in the plane `x = 1`. -/
theorem antitoneOn_potential_one (hw : ContinuousOn w (Icc lo hi))
    (hd : ∀ T ∈ Ioo lo hi, ∃ C : ℝ, 0 < C ∧ HasDerivAt w (C * wdot b (x T) (w T)) T)
    (hx : ∀ T ∈ Ioo lo hi, x T = 1) : AntitoneOn (fun T ↦ w T ^ 4 / 4 - w T ^ 2 / 2) (Icc lo hi) :=
  antitoneOn_of_exists (by fun_prop) fun T hT ↦ by
    obtain ⟨C, hC, hwT⟩ := hd T hT
    refine ⟨-(C * (w T ^ 2 * (1 - w T ^ 2) ^ 2 / (1 + w T ^ 2))), neg_nonpos.2 (by positivity),
      (((hwT.pow 4).div_const 4).sub ((hwT.pow 2).div_const 2)).congr_deriv ?_⟩
    rw [hx T hT, wdot]
    push_cast
    ring

/-- From the time at which `x` is `1` and onwards it stays `1`, if it ends at `0` or `1`. -/
theorem eq_one (hx : ContinuousOn x (Icc lo hi))
    (hd : ∀ T ∈ Ioo lo hi, ∃ C : ℝ, 0 < C ∧ HasDerivAt x (C * (x T - x T ^ 2)) T)
    (h1 : x hi = 0 ∨ x hi = 1) {s : ℝ} (hs : s ∈ Icc lo hi) (hs1 : x s = 1) :
    x hi = 1 ∧ ∀ T ∈ Icc s hi, x T = 1 := by
  have hhi : hi ∈ Icc lo hi := right_mem_Icc.2 (hs.1.trans hs.2)
  have h := antitoneOn_potential hx hd hs hhi hs.2
  have h1 : x hi = 1 := h1.resolve_left fun h0 ↦ by
    simp only [hs1, h0] at h
    norm_num at h
  refine ⟨h1, fun T hT ↦ ?_⟩
  rcases hT.1.eq_or_lt with rfl | hT1
  · exact hs1
  rcases hT.2.eq_or_lt with rfl | hT2
  · exact h1
  obtain ⟨e1, e2⟩ := eq_of_potential_eq hx hd hs hhi (by rw [hs1, h1]) ⟨hT1, hT2⟩
  rw [hs1] at e2
  nlinarith

/-- A path that ends at a saddle runs in the strip. -/
theorem path_strip (hx : ContinuousOn x (Icc lo hi))
    (hw : ContinuousOn w (Icc lo hi))
    (hd : ∀ T ∈ Ioo lo hi, ∃ C : ℝ, 0 < C ∧ HasDerivAt x (C * (x T - x T ^ 2)) T ∧
      HasDerivAt w (C * wdot b (x T) (w T)) T)
    (h1 : x hi = 0 ∨ x hi = 1) (h1' : w hi = 0) {T : ℝ} (hT : T ∈ Icc lo hi) :
    0 < 1 - x T ^ 2 * w T ^ 2 := by
  by_contra! hneg
  have hs : ContinuousOn (fun T ↦ 1 - x T ^ 2 * w T ^ 2) (Icc lo hi) := by fun_prop
  have hcl : IsCompact {T ∈ Icc lo hi | 1 - x T ^ 2 * w T ^ 2 ≤ 0} :=
    isCompact_Icc.of_isClosed_subset (hs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      fun _ h ↦ h.1
  obtain ⟨s, ⟨hs1, hs2⟩, hmax⟩ := hcl.exists_isGreatest ⟨T, hT, hneg⟩
  have hshi : s < hi := hs1.2.lt_of_ne fun h ↦ by
    rw [h, h1'] at hs2
    norm_num at hs2
  have hpos {r : ℝ} (hr : r ∈ Ioc s hi) : 0 < 1 - x r ^ 2 * w r ^ 2 := by
    by_contra! h
    exact (hmax ⟨⟨hs1.1.trans hr.1.le, hr.2⟩, h⟩).not_gt hr.1
  have hs0 : 1 - x s ^ 2 * w s ^ 2 = 0 := by
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hshi.le (hs.mono (Icc_subset_Icc_left hs1.1))
      ⟨hs2, by simp [h1']⟩
    rw [← hr0, le_antisymm (hmax ⟨⟨hs1.1.trans hr.1, hr.2⟩, hr0.le⟩) hr.1]
  -- a first integral after the time `s`
  have hJ {r : ℝ} (hr : r ∈ Ioo s hi) : (x r - x r ^ 2) * (w r / (1 - x r ^ 2 * w r ^ 2)) -
      b * (x r ^ 2 / 2 - x r ^ 3 / 3) = -(b * (x hi ^ 2 / 2 - x hi ^ 3 / 3)) := by
    have hsub : Icc r hi ⊆ Icc lo hi := Icc_subset_Icc_left (hs1.1.trans hr.1.le)
    have hc : ContinuousOn (fun r ↦ (x r - x r ^ 2) * (w r / (1 - x r ^ 2 * w r ^ 2)) -
        b * (x r ^ 2 / 2 - x r ^ 3 / 3)) (Icc r hi) := by
      have hx := hx.mono hsub
      have hw := hw.mono hsub
      exact ((hx.sub (hx.pow 2)).mul (hw.div (hs.mono hsub) fun t ht ↦
        (hpos ⟨hr.1.trans_le ht.1, ht.2⟩).ne')).sub (by fun_prop)
    have hI : ∀ t ∈ Ioo r hi, HasDerivAt (fun r ↦ (x r - x r ^ 2) *
        (w r / (1 - x r ^ 2 * w r ^ 2)) - b * (x r ^ 2 / 2 - x r ^ 3 / 3)) 0 t := fun t ht ↦ by
      obtain ⟨C, -, hxt, hwt⟩ := hd t ⟨(hs1.1.trans_lt hr.1).trans ht.1, ht.2⟩
      refine (((hxt.sub (hxt.pow 2)).mul (hasDerivAt_Y hxt hwt
        (hpos ⟨hr.1.trans ht.1, ht.2.le⟩).ne')).sub ((((hxt.pow 2).div_const 2).sub
          ((hxt.pow 3).div_const 3)).const_mul b)).congr_deriv ?_
      simp only [Pi.sub_apply, Pi.pow_apply]
      push_cast
      ring
    have hl := left_mem_Icc.2 hr.2.le
    have hr' := right_mem_Icc.2 hr.2.le
    have e1 := antitoneOn_of_exists hc (fun t ht ↦ ⟨0, le_rfl, hI t ht⟩) hl hr' hr.2.le
    have e2 := antitoneOn_of_exists hc.neg
      (fun t ht ↦ ⟨0, le_rfl, (hI t ht).neg.congr_deriv neg_zero⟩) hl hr' hr.2.le
    simp only [Pi.neg_apply, h1', zero_div, mul_zero, zero_sub] at e1 e2
    linarith
  have hg : EqOn (fun r ↦ (x r - x r ^ 2) * w r) (fun r ↦ (1 - x r ^ 2 * w r ^ 2) *
      (b * (x r ^ 2 / 2 - x r ^ 3 / 3) - b * (x hi ^ 2 / 2 - x hi ^ 3 / 3))) (Icc s hi) := by
    have hx := hx.mono (Icc_subset_Icc_left hs1.1)
    have hw := hw.mono (Icc_subset_Icc_left hs1.1)
    refine EqOn.of_subset_closure (s := Ioo s hi) (fun r hr ↦ ?_) (by fun_prop) (by fun_prop)
      Ioo_subset_Icc_self (closure_Ioo hshi.ne).ge
    have := hJ hr
    have hne := (hpos (Ioo_subset_Ioc_self hr)).ne'
    field_simp at this
    linear_combination this / 6
  have hg0 := hg (left_mem_Icc.2 hshi.le)
  simp only [hs0, zero_mul] at hg0
  have hxs : x s = 1 := by linear_combination -(x s * w s) * hg0 - (1 - x s) * hs0
  obtain ⟨h1, hx1⟩ := eq_one hx (fun T hT ↦ (hd T hT).imp fun C h ↦ ⟨h.1, h.2.1⟩) h1 hs1 hxs
  have := antitoneOn_potential_one (hw.mono (Icc_subset_Icc_left hs1.1))
    (fun T hT ↦ (hd T ⟨hs1.1.trans_lt hT.1, hT.2⟩).imp fun C h ↦ ⟨h.1, h.2.2⟩)
    (fun T hT ↦ hx1 T (Ioo_subset_Icc_self hT)) (left_mem_Icc.2 hshi.le) (right_mem_Icc.2 hshi.le)
    hshi.le
  have hw2 : w s ^ 2 = 1 := by
    rw [hxs] at hs0
    linarith
  simp only [h1', show w s ^ 4 = (w s ^ 2) ^ 2 by ring, hw2] at this
  norm_num at this

variable {σ : PathSegment Tot}

/-- A flow line between critical points, in coordinates. -/
theorem isFlowLine_coord (hσ : σ.IsFlowLine ξ) (h0 : (σ.toFun σ.lo).2 ∈ crit) :
    ∃ b, (∀ T ∈ Icc σ.lo σ.hi, (σ.toFun T).proj = b ∧ (σ.toFun T).2 2 = 0) ∧
      (∀ i, ContinuousOn (fun T ↦ (σ.toFun T).2 i) (Icc σ.lo σ.hi)) ∧
      ∀ T ∈ Ioo σ.lo σ.hi, ∃ C : ℝ, 0 < C ∧
        HasDerivAt (fun T ↦ (σ.toFun T).2 0) (C * ((σ.toFun T).2 0 - (σ.toFun T).2 0 ^ 2)) T ∧
        HasDerivAt (fun T ↦ (σ.toFun T).2 1)
          (C * wdot b ((σ.toFun T).2 0) ((σ.toFun T).2 1)) T := by
  obtain ⟨⟨⟨hle, hc, -⟩, b, hb⟩, -, hd⟩ := hσ
  have hc' (i : Fin 3) : ContinuousOn (fun T ↦ (σ.toFun T).2 i) (Icc σ.lo σ.hi) :=
    (continuous_apply i).comp_continuousOn (HandleSlide.continuous_snd.comp_continuousOn hc)
  have hD (T : ℝ) (hT : T ∈ Ioo σ.lo σ.hi) : ∃ C : ℝ, 0 < C ∧
      HasDerivAt (fun T ↦ (σ.toFun T).2 0) (C * ((σ.toFun T).2 0 - (σ.toFun T).2 0 ^ 2)) T ∧
      HasDerivAt (fun T ↦ (σ.toFun T).2 1) (C * wdot b ((σ.toFun T).2 0) ((σ.toFun T).2 1)) T ∧
      HasDerivAt (fun T ↦ (σ.toFun T).2 2) (-(C * (σ.toFun T).2 2)) T := by
    obtain ⟨C, hC, hD⟩ := hd T hT
    have hD := hasDerivAt_pi.1 hD
    refine ⟨C, hC, (hD 0).congr_deriv ?_, (hD 1).congr_deriv ?_, (hD 2).congr_deriv ?_⟩
    · simp [ξ]
      ring
    · simp [ξ, hb T (Ioo_subset_Icc_self hT)]
    · simp [ξ]
  refine ⟨b, fun T hT ↦ ⟨hb T hT, ?_⟩, hc', fun T hT ↦ ?_⟩
  · have := antitoneOn_of_exists (g := fun r ↦ (σ.toFun r).2 2 ^ 2) ((hc' 2).pow 2) (fun r hr ↦ by
      obtain ⟨C, hC, -, -, hvr⟩ := hD r hr
      refine ⟨-(2 * C * (σ.toFun r).2 2 ^ 2), neg_nonpos.2 (by positivity),
        (hvr.pow 2).congr_deriv ?_⟩
      push_cast
      ring) (left_mem_Icc.2 hle) hT hT.1
    simp only [(mem_crit_iff.1 h0).2] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using this) (sq_nonneg _))
  · obtain ⟨C, hC, h⟩ := hD T hT
    exact ⟨C, hC, h.1, h.2.1⟩

/-- A flow line between critical points starts at a saddle. -/
theorem start_eq_zero (hσ : σ.IsFlowLine ξ) (hlt : σ.lo < σ.hi) (h0 : (σ.toFun σ.lo).2 ∈ crit)
    (h1 : (σ.toFun σ.hi).2 ∈ crit) : (σ.toFun σ.lo).2 1 = 0 := by
  obtain ⟨b, hb, hc, hD⟩ := isFlowLine_coord hσ h0
  have hl := left_mem_Icc.2 hlt.le
  have hr := right_mem_Icc.2 hlt.le
  by_contra hne
  obtain ⟨hx0, hw0⟩ : (σ.toFun σ.lo).2 0 = 1 ∧ (σ.toFun σ.lo).2 1 ^ 2 = 1 := by
    rcases (mem_crit_iff.1 h0).1 with h | ⟨h0, h | h | h⟩
    exacts [absurd h.2 hne, absurd h hne, ⟨h0, by rw [h]; norm_num⟩, ⟨h0, by rw [h]; norm_num⟩]
  obtain ⟨hx1, hx⟩ := eq_one (hc 0) (fun T hT ↦ (hD T hT).imp fun C h ↦ ⟨h.1, h.2.1⟩)
    ((mem_crit_iff.1 h1).1.imp (·.1) (·.1)) hl hx0
  have hU := antitoneOn_potential_one (hc 1) (fun T hT ↦ (hD T hT).imp fun C h ↦ ⟨h.1, h.2.2⟩)
    fun T hT ↦ hx T (Ioo_subset_Icc_self hT)
  have hw (T : ℝ) (hT : T ∈ Icc σ.lo σ.hi) : 1 - (σ.toFun T).2 1 ^ 2 = 0 := by
    have := hU hl hT hT.1
    simp only [show (σ.toFun σ.lo).2 1 ^ 4 = ((σ.toFun σ.lo).2 1 ^ 2) ^ 2 by ring, hw0] at this
    nlinarith [sq_nonneg (1 - (σ.toFun T).2 1 ^ 2)]
  have hw' (T : ℝ) (hT : T ∈ Ioo σ.lo σ.hi) : HasDerivAt (fun T ↦ (σ.toFun T).2 1) 0 T := by
    obtain ⟨C, -, -, h⟩ := hD T hT
    refine h.congr_deriv ?_
    rw [hx T (Ioo_subset_Icc_self hT), wdot]
    simp [hw T (Ioo_subset_Icc_self hT)]
  have e1 := antitoneOn_of_exists (hc 1) (fun t ht ↦ ⟨0, le_rfl, hw' t ht⟩) hl hr hlt.le
  have e2 := antitoneOn_of_exists (hc 1).neg
    (fun t ht ↦ ⟨0, le_rfl, (hw' t ht).neg.congr_deriv neg_zero⟩) hl hr hlt.le
  refine hlt.ne (hσ.1.1.2.2 hl hr (HandleSlide.ext ((hb _ hl).1.trans (hb _ hr).1.symm)
    (funext (forall_three.2 ⟨hx0.trans hx1.symm, le_antisymm (neg_le_neg_iff.1 e2) e1,
      (hb _ hl).2.trans (hb _ hr).2.symm⟩))))

/-- A flow line between the saddles runs over `0` from `(0, 0, 0)` to `(1, 0, 0)`, and on it the
other coordinates are zero. -/
theorem isFlowLine_iff (hσ : σ.IsFlowLine ξ) (hlt : σ.lo < σ.hi) (h0 : (σ.toFun σ.lo).2 ∈ crit)
    (h0' : (σ.toFun σ.lo).2 1 = 0) (h1 : (σ.toFun σ.hi).2 ∈ crit) (h1' : (σ.toFun σ.hi).2 1 = 0) :
    HandleSlide.IsLink ξ ![0, 0, 0] ![1, 0, 0] σ ∧
      ∀ T ∈ Icc σ.lo σ.hi, σ.toFun T = ⟨0, ![(σ.toFun T).2 0, 0, 0]⟩ := by
  obtain ⟨b, hb, hc, hD⟩ := isFlowLine_coord hσ h0
  have hx0 := (mem_crit_iff.1 h0).1.imp (·.1) (·.1)
  have hx1 := (mem_crit_iff.1 h1).1.imp (·.1) (·.1)
  have hs {T : ℝ} (hT : T ∈ Icc σ.lo σ.hi) := path_strip (hc 0) (hc 1) hD hx1 h1' hT
  obtain ⟨e0, e1, rfl, hy⟩ := HandleSlide.path_core hlt (hc 0)
    (y := fun T ↦ (σ.toFun T).2 1 / (1 - (σ.toFun T).2 0 ^ 2 * (σ.toFun T).2 1 ^ 2))
    ((hc 1).div (continuousOn_const.sub (((hc 0).pow 2).mul ((hc 1).pow 2)))
      fun T hT ↦ (hs hT).ne')
    (fun T hT ↦ (hD T hT).imp fun C h ↦ ⟨h.1, h.2.1, hasDerivAt_Y h.2.1 h.2.2
      (hs (Ioo_subset_Icc_self hT)).ne'⟩)
    (fun s hs' t ht h h' ↦ hσ.1.1.2.2 hs' ht (HandleSlide.ext ((hb s hs').1.trans (hb t ht).1.symm)
      (funext (forall_three.2 ⟨h, by
        rw [← wOf_unique (hs hs'), ← wOf_unique (hs ht), h', h],
          (hb s hs').2.trans (hb t ht).2.symm⟩)))) hx0
    (by simp [h0']) hx1 (by simp [h1'])
  have key {T : ℝ} (hT : T ∈ Icc σ.lo σ.hi) : σ.toFun T = ⟨0, ![(σ.toFun T).2 0, 0, 0]⟩ :=
    HandleSlide.ext (hb T hT).1 (funext (forall_three.2
      ⟨rfl, (div_eq_zero_iff.1 (hy T hT)).resolve_right (hs hT).ne', (hb T hT).2⟩))
  refine ⟨⟨hσ, hlt, ?_, ?_⟩, fun T hT ↦ key hT⟩
  · rw [key (left_mem_Icc.2 hlt.le), e0]
  · rw [key (right_mem_Icc.2 hlt.le), e1]

/-- The flow line over `0` from `(0, 0, 0)` to `(1, 0, 0)`. -/
def link : PathSegment Tot := ⟨0, 1, fun t ↦ ⟨0, ![t, 0, 0]⟩⟩

theorem isLink_link : HandleSlide.IsLink ξ ![0, 0, 0] ![1, 0, 0] link := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ![t, 0, 0]) ![1, 0, 0] t :=
    hasDerivAt_pi.2 (forall_three.2 ⟨hasDerivAt_id t, hasDerivAt_const t 0, hasDerivAt_const t 0⟩)
  have hc : ContDiff ℝ ∞ fun t : ℝ ↦ (![t, 0, 0] : Fin 3 → ℝ) :=
    contDiff_pi.2 (forall_three.2 ⟨contDiff_id, contDiff_const, contDiff_const⟩)
  refine ⟨⟨⟨⟨zero_le_one, ?_, fun s _ t _ h ↦ ?_⟩, 0, fun _ _ ↦ rfl⟩,
    PathSegment.isRegular_of_hasDerivAt hc (fun t _ ↦ hd t) fun _ t _ h ↦ ?_, fun t ht ↦ ?_⟩,
    zero_lt_one, rfl, rfl⟩
  · exact (HandleSlide.continuous_mk.comp (continuous_const.prodMk hc.continuous)).continuousOn
  · exact congrFun (congrArg (fun z : Tot ↦ z.2) h) 0
  · simpa using congrFun h 0
  · have ht : 0 < t - t ^ 2 := by
      have h0 : 0 < t := ht.1
      have h1 : t < 1 := ht.2
      nlinarith
    refine ⟨1 / (t - t ^ 2), by positivity, (hd t).congr_deriv (funext (forall_three.2
      ⟨?_, ?_, ?_⟩))⟩
    · change 1 = -(1 / (t - t ^ 2) * (t ^ 2 - t))
      rw [← mul_neg, neg_sub, one_div_mul_cancel ht.ne']
    · simp [ξ, link, wdot]
    · simp [ξ, link]

theorem eq_of_isLink (hσ : HandleSlide.IsLink ξ ![0, 0, 0] ![1, 0, 0] σ) :
    ∀ T ∈ Icc σ.lo σ.hi, σ.toFun T = ⟨0, ![(σ.toFun T).2 0, 0, 0]⟩ :=
  (isFlowLine_iff hσ.1 hσ.2.1 (by rw [hσ.2.2.1]; simp [crit]) (by rw [hσ.2.2.1]; rfl)
    (by rw [hσ.2.2.2]; simp [crit]) (by rw [hσ.2.2.2]; rfl)).2

theorem isSlide : HandleSlide.IsSlide f ξ crit ind ![0, 0, 0] ![1, 0, 0] where
  countable := (show crit.Finite by unfold crit; exact toFinite _).countable
  mem_iff := mem_fiberwiseCriticalSet_iff
  left_mem := by simp [crit]
  right_mem := by simp [crit]
  ne := fun h ↦ zero_ne_one (congrFun h 0)
  ind_le := fun σ hσ hlt h0 h1 ↦ by
    rw [ind, ind, if_pos (start_eq_zero hσ hlt h0 h1)]
    split_ifs <;> simp
  isLink := fun σ hσ hlt h0 h1 h ↦ (isFlowLine_iff hσ hlt h0 (start_eq_zero hσ hlt h0 h1) h1 (by
    rw [ind, ind, if_pos (start_eq_zero hσ hlt h0 h1)] at h
    by_contra h'
    simp [h'] at h)).1
  reparam := fun σ τ hσ hτ ↦ by
    have hc : Continuous fun z : Tot ↦ z.2 0 := (continuous_apply 0).comp HandleSlide.continuous_snd
    exact HandleSlide.reparam_of_injOn (S := {z : Tot | z = ⟨0, ![z.2 0, 0, 0]⟩})
      (x := fun z ↦ z.2 0)
      (fun z hz w hw h ↦ by rw [show z = _ from hz, show w = _ from hw]; simp only [h])
      hσ.2.1 hτ.2.1 (eq_of_isLink hσ) (eq_of_isLink hτ) hσ.1.1.1.2.2 hτ.1.1.1.2.2
      (hc.comp_continuousOn hσ.1.1.1.2.1)
      (hc.comp_continuousOn hτ.1.1.1.2.1) (hτ.2.2.1.trans hσ.2.2.1.symm)
      (hτ.2.2.2.trans hσ.2.2.2.symm)
  exists_isLink := ⟨link, isLink_link⟩
  le := by
    simp [f]
    norm_num

end ComplementaryLemmas.ZPath.OddSlide
