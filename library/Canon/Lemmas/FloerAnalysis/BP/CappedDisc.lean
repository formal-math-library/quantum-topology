/-
Paths between two points of a capped disc of a surface.
-/
import Canon.Lemmas.FloerAnalysis.BP.LogHomotopy
import Canon.Lemmas.Jordan.Arc
import Mathlib.Analysis.Complex.Circle

/-!
# Two marks in a capped disc

A disc of a surface whose rim bounds a second disc in a space makes with it a map of the sphere.
If only two points of the sphere go to a set which paths have to avoid, the paths between the two
points in the open disc are all homotopic off that set to the straight segment.

## Main results

* `FloerAnalysis.BP.mem_image_ball_of_avoids`: paths off the rim stay in the disc.
* `FloerAnalysis.BP.isAvoidingHomotopic_segment`: the homotopy.
-/

noncomputable section

open Set Filter Function Topology Metric Bornology
open scoped ComplexConjugate

namespace FloerAnalysis.BP

variable {S X : Type*} [TopologicalSpace S] [T2Space S] [TopologicalSpace X] {χ : ℂ → S} {c : ℂ}

/-- A path which misses the rim of a disc and has a point inside stays inside. -/
theorem mem_image_ball_of_avoids (hχ : ContinuousOn χ (closedBall c 1))
    (ho : IsOpen (χ '' ball c 1)) {σ : ℝ → S} (hσ : ContinuousOn σ (Icc 0 1))
    (hrim : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ χ '' sphere c 1) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hin : σ s₀ ∈ χ '' ball c 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : σ s ∈ χ '' ball c 1 := by
  have hcl : IsClosed (χ '' closedBall c 1) :=
    ((isCompact_closedBall c 1).image_of_continuousOn hχ).isClosed
  have key : ∀ r ∈ Icc (0 : ℝ) 1, σ r ∈ χ '' closedBall c 1 → σ r ∈ χ '' ball c 1 := by
    rintro r hr ⟨z, hz, hzr⟩
    rcases (mem_closedBall.1 hz).lt_or_eq with h | h
    · exact ⟨z, h, hzr⟩
    · exact absurd ⟨z, h, hzr⟩ (hrim r hr)
  by_contra hout
  obtain ⟨x, ⟨r, hr, rfl⟩, hx, hx'⟩ := isPreconnected_Icc.image σ hσ (χ '' ball c 1)
    (χ '' closedBall c 1)ᶜ ho hcl.isOpen_compl
    (by
      rintro _ ⟨r, hr, rfl⟩
      exact (em (σ r ∈ χ '' closedBall c 1)).imp (key r hr) id)
    ⟨σ s₀, mem_image_of_mem σ hs₀, hin⟩
    ⟨σ s, mem_image_of_mem σ hs, fun h => hout (key s hs h)⟩
  exact hx' (image_mono ball_subset_closedBall hx)

/-- The coordinate which sends the two marks `∓ 1 / 2` of the unit disc to `0` and infinity. -/
private def markCoord (u : ℂ) : ℂ :=
  (1 / 2 + u) / (1 / 2 - u)

/-- The point with the coordinate `w`. -/
private def markPoint (w : ℂ) : ℂ :=
  (w - 1) / (2 * (w + 1))

private theorem markPoint_markCoord {u : ℂ} (hu : u ≠ 1 / 2) : markPoint (markCoord u) = u := by
  have h : (1 / 2 : ℂ) - u ≠ 0 := sub_ne_zero.2 hu.symm
  have h1 : markCoord u - 1 = 2 * u / (1 / 2 - u) := by
    rw [markCoord, div_sub_one h]
    ring
  have h2 : markCoord u + 1 = 1 / (1 / 2 - u) := by
    rw [markCoord, div_add_one h]
    ring
  rw [markPoint, h1, h2, mul_one_div, div_div_div_cancel_right₀ h, mul_div_cancel_left₀ _ two_ne_zero]

/-- The condition on the coordinates of the points of the closed disc. -/
private theorem norm_markPoint_le {w : ℂ} :
    ‖w - 1‖ ≤ 2 * ‖w + 1‖ ↔ w + 1 ≠ 0 ∧ ‖markPoint w‖ ≤ 1 := by
  constructor
  · intro h
    have hne : w + 1 ≠ 0 := fun h0 => by
      rw [h0, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
      rw [h] at h0
      norm_num at h0
    refine ⟨hne, ?_⟩
    rwa [markPoint, norm_div, norm_mul, Complex.norm_ofNat, div_le_one (by positivity)]
  · rintro ⟨hne, h⟩
    rwa [markPoint, norm_div, norm_mul, Complex.norm_ofNat, div_le_one (by positivity)] at h

/-- **Paths between the two marks of a capped disc** are homotopic to the straight segment. -/
theorem isAvoidingHomotopic_segment {A B : Set X} (hχ : ContinuousOn χ (closedBall c 1))
    (hinj : InjOn χ (closedBall c 1)) {e : S → X} (he : Continuous e) (heA : ∀ x, e x ∈ A)
    {F : C(closedBall (0 : ℂ) 1, X)} (hF : range F ⊆ A \ B)
    (hFrim : ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (χ (c + u)))
    (hmarks : ∀ z ∈ closedBall c 1, e (χ z) ∈ B → z = c - 1 / 2 ∨ z = c + 1 / 2) {σ : ℝ → S}
    (hσ : ContinuousOn σ (Icc 0 1)) (hin : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ χ '' ball c 1)
    (hσ0 : σ 0 = χ (c - 1 / 2)) (hσ1 : σ 1 = χ (c + 1 / 2))
    (hσB : ∀ s ∈ Ioo (0 : ℝ) 1, e (σ s) ∉ B) (hend : e (χ (c - 1 / 2)) ∈ B ∧ e (χ (c + 1 / 2)) ∈ B) :
    IsAvoidingHomotopic A B (fun s => e (χ (c - 1 / 2 + s))) (e ∘ σ) := by
  classical
  -- the cap
  let pr : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _⟩
  have hprc : Continuous pr := Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀ fun z => by positivity).smul continuous_id) _
  have hpr : ∀ z : ℂ, ‖z‖ ≤ 1 → (pr z : ℂ) = z := fun z hz => by simp [pr, max_eq_left hz]
  set Γ : ℂ → X := fun w => if ‖w - 1‖ ≤ 2 * ‖w + 1‖ then e (χ (c + markPoint w))
    else F (pr (2 * conj (w + 1) / conj (w - 1))) with hΓ
  have hdisc : ∀ {w : ℂ}, ‖w - 1‖ ≤ 2 * ‖w + 1‖ → c + markPoint w ∈ closedBall c 1 := fun h => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (norm_markPoint_le.1 h).2
  have hΓc : Continuous Γ := by
    refine continuous_if ?_ ?_ ?_
    · intro w hw
      have heq : ‖w - 1‖ = 2 * ‖w + 1‖ :=
        frontier_le_subset_eq (by fun_prop) (by fun_prop) hw
      obtain ⟨hne, -⟩ := norm_markPoint_le.1 heq.le
      have hne' : w - 1 ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at heq
        exact hne (norm_le_zero_iff.1 (by linarith))
      have hu1 : ‖markPoint w‖ = 1 := by
        rw [markPoint, norm_div, norm_mul, Complex.norm_ofNat, heq, div_self (by positivity)]
      have hinv : (2 : ℂ) * conj (w + 1) / conj (w - 1) = markPoint w := by
        have h1 : markPoint w * conj (markPoint w) = 1 := by
          rw [Complex.mul_conj']
          simp [hu1]
        have h3 : ((2 : ℂ) * conj (w + 1) / conj (w - 1)) * conj (markPoint w) = 1 := by
          simp only [markPoint, map_div₀, map_mul, map_ofNat]
          have h4 : conj (w - 1) ≠ 0 := (map_ne_zero _).2 hne'
          have h5 : conj (w + 1) ≠ 0 := (map_ne_zero _).2 hne
          field_simp
        exact mul_right_cancel₀ (fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1)
          (h3.trans h1.symm)
      rw [hinv]
      exact (hFrim (pr (markPoint w)) ⟨markPoint w, mem_sphere_zero_iff_norm.2 hu1⟩
        (hpr _ hu1.le)).symm
    · rw [closure_eq_iff_isClosed.2 (isClosed_le (by fun_prop) (by fun_prop))]
      refine he.comp_continuousOn (hχ.comp ?_ fun w hw => hdisc hw)
      exact continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun w hw => mul_ne_zero two_ne_zero (norm_markPoint_le.1 hw).1)
    · refine F.continuous.comp_continuousOn (hprc.comp_continuousOn (ContinuousOn.div
        (by fun_prop) (by fun_prop) fun w hw => ?_))
      rw [map_ne_zero, sub_ne_zero]
      rintro rfl
      have h1 : (1 : ℂ) ∈ {w : ℂ | 2 * ‖w + 1‖ ≤ ‖w - 1‖} :=
        closure_minimal (fun v hv => (not_le.1 hv).le) (isClosed_le (by fun_prop) (by fun_prop)) hw
      norm_num at h1
  have hΓA : ∀ w, Γ w ∈ A := fun w => by
    by_cases h : ‖w - 1‖ ≤ 2 * ‖w + 1‖
    · simp only [hΓ, if_pos h]
      exact heA _
    · simp only [hΓ, if_neg h]
      exact (hF (mem_range_self _)).1
  have hΓB : ∀ w, w ≠ 0 → Γ w ∉ B := fun w hw hm => by
    by_cases h : ‖w - 1‖ ≤ 2 * ‖w + 1‖
    · simp only [hΓ, if_pos h] at hm
      obtain ⟨hne, -⟩ := norm_markPoint_le.1 h
      rcases hmarks _ (hdisc h) hm with heq | heq
      · refine hw ?_
        have h' : markPoint w = -(1 / 2) := by linear_combination heq
        rw [markPoint, div_eq_iff (mul_ne_zero two_ne_zero hne)] at h'
        linear_combination (1 / 2 : ℂ) * h'
      · have h' : markPoint w = 1 / 2 := by linear_combination heq
        rw [markPoint, div_eq_iff (mul_ne_zero two_ne_zero hne)] at h'
        exact two_ne_zero (α := ℂ) (by linear_combination -h')
    · simp only [hΓ, if_neg h] at hm
      exact (hF (mem_range_self _)).2 hm
  have hΓb : Tendsto Γ (cobounded ℂ) (𝓝 (e (χ (c + 1 / 2)))) := by
    have hev : ∀ᶠ w in cobounded ℂ, (3 : ℝ) ≤ ‖w‖ :=
      tendsto_norm_cobounded_atTop.eventually_ge_atTop 3
    have hlim : Tendsto markPoint (cobounded ℂ) (𝓝 (1 / 2)) := by
      have h1 : Tendsto (fun w : ℂ => (w + 1)⁻¹) (cobounded ℂ) (𝓝 0) := by
        refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
        refine tendsto_atTop_mono (fun w => ?_)
          (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_norm_cobounded_atTop)
        have := norm_sub_le (w + 1) 1
        simp at this ⊢
        linarith
      have h2 : Tendsto (fun w : ℂ => 1 / 2 - (w + 1)⁻¹) (cobounded ℂ) (𝓝 (1 / 2)) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℂ))).sub h1
      refine h2.congr' (hev.mono fun w hw => ?_)
      have hne : w + 1 ≠ 0 := fun h0 => by
        rw [eq_neg_of_add_eq_zero_left h0] at hw
        norm_num at hw
      rw [markPoint]
      field_simp
      ring
    have hmem : c + 1 / 2 ∈ closedBall c 1 := by simp; norm_num
    refine ((he.tendsto _).comp ((hχ _ hmem).tendsto.comp ((tendsto_nhdsWithin_iff.2
      ⟨by simpa using hlim.const_add c, hev.mono fun w hw => hdisc ?_⟩)))).congr'
      (hev.mono fun w hw => ?_)
    · have h1 := norm_sub_le w 1
      have h2 := norm_sub_le (w + 1) 1
      simp at h1 h2 ⊢
      linarith
    · have h1 := norm_sub_le w 1
      have h2 := norm_sub_le (w + 1) 1
      simp at h1 h2
      simp only [comp_apply, hΓ]
      rw [if_pos (by linarith)]
  -- the two paths in the coordinate
  set τ : ℝ → ℂ := fun s => invFunOn χ (closedBall c 1) (σ s) - c with hτ
  have hτc : ContinuousOn τ (Icc 0 1) :=
    ((Jordan.continuousOn_invFunOn (isCompact_closedBall c 1) hχ hinj).comp hσ
      fun s hs => image_mono ball_subset_closedBall (hin s hs)).sub continuousOn_const
  have hτσ : ∀ s ∈ Icc (0 : ℝ) 1, c + τ s ∈ ball c 1 ∧ χ (c + τ s) = σ s := fun s hs => by
    obtain ⟨z, hz, hzs⟩ := hin s hs
    have : invFunOn χ (closedBall c 1) (σ s) = z :=
      hzs ▸ hinj.leftInvOn_invFunOn (ball_subset_closedBall hz)
    simp [hτ, this, hz, hzs]
  have hendτ : ∀ (s : ℝ) (u : ℂ), s ∈ Icc (0 : ℝ) 1 → ‖u‖ ≤ 1 → σ s = χ (c + u) → τ s = u :=
    fun s u hs hu heq => add_left_cancel (hinj (ball_subset_closedBall (hτσ s hs).1)
      (by simpa [dist_eq_norm] using hu) ((hτσ s hs).2.trans heq))
  have hτ0 : τ 0 = -(1 / 2) := hendτ 0 _ (left_mem_Icc.2 zero_le_one) (by norm_num)
    (by rw [hσ0, ← sub_eq_add_neg])
  have hτ1 : τ 1 = 1 / 2 := hendτ 1 _ (right_mem_Icc.2 zero_le_one) (by norm_num) hσ1
  have hne : ∀ s ∈ Ioo (0 : ℝ) 1, τ s ≠ -(1 / 2) ∧ τ s ≠ 1 / 2 := fun s hs => by
    refine ⟨fun h => hσB s hs ?_, fun h => hσB s hs ?_⟩ <;>
      rw [← (hτσ s (Ioo_subset_Icc_self hs)).2, h]
    · rw [← sub_eq_add_neg]
      exact hend.1
    · exact hend.2
  have hlog : ∀ v : ℝ → ℂ, ContinuousOn v (Icc 0 1) →
      (∀ s ∈ Ioo (0 : ℝ) 1, v s ≠ -(1 / 2) ∧ v s ≠ 1 / 2) → v 0 = -(1 / 2) → v 1 = 1 / 2 →
      ∃ L : ℝ → ℂ, ContinuousOn L (Ioo 0 1) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, Complex.exp (L s) = markCoord (v s)) ∧
        Tendsto (fun s => (L s).re) (𝓝[>] 0) atBot ∧
        Tendsto (fun s => (L s).re) (𝓝[<] 1) atTop := by
    intro v hv hvne hv0 hv1
    have hnum : ∀ s ∈ Ioo (0 : ℝ) 1, (1 / 2 : ℂ) + v s ≠ 0 := fun s hs h0 =>
      (hvne s hs).1 (eq_neg_of_add_eq_zero_right h0)
    have hden : ∀ s ∈ Ioo (0 : ℝ) 1, (1 / 2 : ℂ) - v s ≠ 0 := fun s hs =>
      sub_ne_zero.2 (hvne s hs).2.symm
    obtain ⟨L, hL, hLe⟩ := exists_log (convex_Ioo 0 1) isOpen_Ioo
      (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) (f := fun s => markCoord (v s))
      (((continuousOn_const.add hv).mono Ioo_subset_Icc_self).div
        ((continuousOn_const.sub hv).mono Ioo_subset_Icc_self) hden)
      fun s hs => div_ne_zero (hnum s hs) (hden s hs)
    have hv0' : Tendsto v (𝓝[>] 0) (𝓝 (-(1 / 2))) :=
      hv0 ▸ (hv 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
    have hv1' : Tendsto v (𝓝[<] 1) (𝓝 (1 / 2)) :=
      hv1 ▸ (hv 1 (right_mem_Icc.2 zero_le_one)).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
    refine ⟨L, hL, hLe, ?_, ?_⟩
    · refine tendsto_re_atBot_of_exp ?_
        (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hLe)
      have := (hv0'.const_add (1 / 2 : ℂ)).div (hv0'.const_sub (1 / 2)) (by norm_num)
      simpa [markCoord, Pi.div_def] using this
    · refine tendsto_re_atTop_of_exp ?_ (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hLe)
      rw [← tendsto_norm_atTop_iff_cobounded]
      simp only [markCoord, norm_div]
      refine Tendsto.pos_mul_atTop (C := (1 : ℝ)) one_pos ?_ ?_
      · have := (hv1'.const_add (1 / 2 : ℂ)).norm
        rwa [add_halves, norm_one] at this
      · refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · simpa using (hv1'.const_sub (1 / 2 : ℂ)).norm
        · exact eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun s hs =>
            norm_pos_iff.2 (hden s hs)
  obtain ⟨L, hL, hLv, hL0, hL1⟩ := hlog τ hτc hne hτ0 hτ1
  obtain ⟨L', hL', hLv', hL0', hL1'⟩ := hlog (fun s => (s : ℂ) - 1 / 2) (by fun_prop)
    (fun s hs => by
      refine ⟨fun h => hs.1.ne' ?_, fun h => hs.2.ne ?_⟩ <;> have := congrArg Complex.re h <;>
        simp at this <;> linarith)
    (by simp) (by norm_num)
  have hΓ0 : Γ 0 = e (χ (c - 1 / 2)) := by
    simp only [hΓ]
    rw [if_pos (by norm_num)]
    norm_num [markPoint, sub_eq_add_neg]
  have hval : ∀ {u : ℂ}, u ≠ 1 / 2 → ‖u‖ ≤ 1 → Γ (markCoord u) = e (χ (c + u)) := by
    intro u hu hn
    have h0 : (1 / 2 : ℂ) - u ≠ 0 := sub_ne_zero.2 hu.symm
    have hne : markCoord u + 1 ≠ 0 := by
      rw [markCoord, div_add_one h0]
      exact div_ne_zero (by ring_nf; norm_num) h0
    simp only [hΓ]
    rw [if_pos (norm_markPoint_le.2 ⟨hne, by rwa [markPoint_markCoord hu]⟩), markPoint_markCoord hu]
  refine isAvoidingHomotopic_of_logs hΓc hΓb hΓA (heA _) hΓB hL' hL hL0' hL0 hL1' hL1
    (fun s hs => ?_) (fun s hs => ?_) ⟨?_, ?_, ?_, ?_⟩
  · have hn : ‖(s : ℂ) - 1 / 2‖ ≤ 1 := by
      rw [show (s : ℂ) - 1 / 2 = ((s - 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    have hs' : (s : ℂ) - 1 / 2 ≠ 1 / 2 := fun h => hs.2.ne (by
      have := congrArg Complex.re h
      simp at this
      linarith)
    rw [hLv' s hs, hval hs' hn]
    ring_nf
  · have hn : ‖τ s‖ ≤ 1 := by
      simpa [dist_eq_norm] using ball_subset_closedBall (hτσ s (Ioo_subset_Icc_self hs)).1
    rw [hLv s hs, hval (hne s hs).2 hn, (hτσ s (Ioo_subset_Icc_self hs)).2, comp_apply]
  · simp [hΓ0]
  · simp [hΓ0, hσ0]
  · push_cast
    ring_nf
  · simp [hσ1]

end FloerAnalysis.BP

end
