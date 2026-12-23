/-
Good unknowns of the triangle cut off at the three ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleSpaces
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.DeepZone
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.Signs.CutSection

/-!
# Good unknowns cut off at the ends of the triangle

A good unknown multiplied by a cut-off that is one up to `N` in the time of the strip and in the
height at the puncture, and zero beyond `N + 1`, is a good unknown that vanishes late at the three
ends.  The cut unknowns decay with one rate and converge pointwise with their differentials, so
they converge as sections of class `W^{1,p}`.

## Main definitions

* `FarFloer.Signs.triangleCutoff N`: the cut-off of the triangle.

## Main results

* `FarFloer.Signs.cut_mem_triangleSections`: cut unknowns are good.
* `FarFloer.Signs.tendsto_triangleSectionEmb_cut`: they converge as sections.
* `FarFloer.Signs.exists_triangleSection_vanishing`: good unknowns vanishing late are dense.
-/

open Set Filter MeasureTheory Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence
open scoped ContDiff Real Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {N : ℝ}

/-- One up to `N` in the time of the strip and in the height at the puncture, zero beyond
`N + 1`. -/
def triangleCutoff (N : ℝ) (x : ℝ × ℝ) : ℝ :=
  middleCutoff N x.2 * Real.smoothTransition ((cornerCoord x).2 + N + 1)

/-- The cut-off takes values in the unit interval. -/
theorem triangleCutoff_mem_Icc (N : ℝ) (x : ℝ × ℝ) : triangleCutoff N x ∈ Icc (0 : ℝ) 1 := by
  have h₀ := Real.smoothTransition.nonneg
  have h₁ := Real.smoothTransition.le_one
  exact ⟨mul_nonneg (mul_nonneg (h₀ _) (h₀ _)) (h₀ _),
    mul_le_one₀ (mul_le_one₀ (h₁ _) (h₀ _) (h₁ _)) (h₀ _) (h₁ _)⟩

/-- The cut-off is smooth on the triangle. -/
theorem contDiffOn_triangleCutoff (N : ℝ) : ContDiffOn ℝ ∞ (triangleCutoff N) triangleStrip :=
  ((contDiff_middleCutoff N).comp contDiff_snd).contDiffOn.mul
    (Real.smoothTransition.contDiff.comp_contDiffOn
      ((contDiff_snd.comp_contDiffOn contDiffOn_cornerCoord).add contDiffOn_const
        |>.add contDiffOn_const))

/-- The cut-off vanishes late at the three ends. -/
theorem triangleCutoff_eq_zero {x : ℝ × ℝ}
    (h : N + 1 ≤ |x.2| ∨ (cornerCoord x).2 ≤ -(N + 1)) : triangleCutoff N x = 0 := by
  rcases h with h | h
  · rw [triangleCutoff, middleCutoff_eq_zero h, zero_mul]
  · rw [triangleCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- Not late at the ends the cut-off is one. -/
theorem triangleCutoff_eq_one {x : ℝ × ℝ} (h₁ : |x.2| ≤ N) (h₂ : -N ≤ (cornerCoord x).2) :
    triangleCutoff N x = 1 := by
  rw [triangleCutoff, middleCutoff_eq_one h₁, Real.smoothTransition.one_of_one_le (by linarith),
    mul_one]

/-- A good unknown cut off at the ends is good. -/
theorem cut_mem_triangleSections {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ triangleSections d) (N : ℝ) :
    (fun x => triangleCutoff N x • f x) ∈ triangleSections d := by
  obtain ⟨⟨h0, hs, -, -, -⟩, he⟩ := hf
  refine ⟨⟨fun p hp => by simp [h0 p hp], (contDiffOn_triangleCutoff N).smul hs,
    convergesAtEnd_zero_of_eventually (R := N + 1) fun p _ hR => ?_,
    convergesAtEnd_zero_of_eventually (R := N + 1) fun p _ hR => ?_,
    convergesAtEnd_zero_of_eventually (R := max 1 (N + 2)) fun p hp hR => ?_⟩,
    fun t => ?_⟩
  · simp at hR
    simp [triangleCutoff_eq_zero (N := N) (x := p) (.inl (by linarith [neg_le_abs p.2]))]
  · simp at hR
    simp [triangleCutoff_eq_zero (N := N) (x := p) (.inl (by linarith [le_abs_self p.2]))]
  · simp at hR
    have := (cornerCoord_cornerPoint_le hp (by linarith [hR.1])).2
    simp [triangleCutoff_eq_zero (N := N) (x := cornerPoint p) (.inr (by linarith [hR.2]))]
  · exact ⟨fun k => by simp [(he t).1 k], fun k => by simp [(he t).2 k]⟩

/-- In the coordinate at the puncture the height is the time, and the time of the strip is
small there. -/
theorem cornerCoord_cornerInv {y : ℝ × ℝ} (hy : y ∈ strip)
    (hdeep : Real.exp (2 * π * y.2) < 1 / 12) :
    (cornerCoord (holoMap (cornerInv 0) y)).2 = y.2 ∧ |(holoMap (cornerInv 0) y).2| < 1 / 4 := by
  set w := equivRealProdCLM.symm y with hw
  have hre : w.re ∈ Icc (0 : ℝ) 1 := by
    simpa [hw, equivRealProdCLM_symm_apply] using hy.1
  have him : w.im = y.2 := by simp [hw, equivRealProdCLM_symm_apply]
  have hne : cexp (-(π * I * w)) ≠ 1 := fun h => by
    have h' := congrArg (‖·‖) h
    simp only [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at h'
    simp [him, Real.pi_ne_zero] at h'
    rw [h'] at hdeep
    norm_num at hdeep
  obtain ⟨h1, h2⟩ := Punctured.cornerMap_cornerInv_closed (c := (0 : ℝ)) hre hne
  have hsymm : equivRealProdCLM.symm (holoMap (cornerInv 0) y) = cornerInv 0 w :=
    ContinuousLinearEquiv.symm_apply_apply _ _
  refine ⟨?_, ?_⟩
  · have : cornerCoord (holoMap (cornerInv 0) y) = equivRealProdCLM w := by
      show equivRealProdCLM (cornerMap 0 (equivRealProdCLM.symm _)) = _
      rw [hsymm, h1]
    rw [this, hw, ContinuousLinearEquiv.apply_symm_apply]
  · have h := abs_sub_lt_of_cornerSize_lt (c := 0) (z := cornerInv 0 w)
      (by rw [h2, him]; linarith)
    rwa [← hsymm, sub_zero, equivRealProdCLM_symm_apply, show
      ((((holoMap (cornerInv 0) y).1 : ℂ) + (holoMap (cornerInv 0) y).2 * I)).im =
        (holoMap (cornerInv 0) y).2 by simp] at h

/-- Away from the puncture the height at it is above `-1`. -/
theorem neg_one_lt_cornerCoord {x : ℝ × ℝ}
    (h : 1 / 256 ≤ cornerSize 0 (equivRealProdCLM.symm x)) : -1 < (cornerCoord x).2 := by
  set a := ‖cornerExp 0 (equivRealProdCLM.symm x) - 1‖ with ha
  rw [cornerSize, normSq_eq_norm_sq, ← ha] at h
  have ha0 : 1 / 16 ≤ a := by nlinarith [norm_nonneg (cornerExp 0 (equivRealProdCLM.symm x) - 1)]
  have hl := Real.log_le_log (by norm_num) ha0
  rw [show (1 / 16 : ℝ) = (2 ^ 4 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at hl
  push_cast at hl
  show -1 < (cornerMap 0 (equivRealProdCLM.symm x)).im
  rw [im_cornerMap, ← ha, lt_div_iff₀ Real.pi_pos]
  nlinarith [Real.log_two_lt_d9, Real.pi_gt_three]

/-- **One decay for all cuts.** -/
theorem hasPuncturedDecay_cut {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ triangleSections d) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 < k ∧ Punctured.HasPuncturedDecay ({0} : Finset ℝ) K k f ∧
      ∀ N, 1 ≤ N → Punctured.HasPuncturedDecay ({0} : Finset ℝ) K k
        fun x => triangleCutoff N x • f x := by
  obtain ⟨K, k, hK, hk, h⟩ := hasPuncturedDecay_of_mem hf
  obtain ⟨C, hC⟩ := exists_slope_middleCutoff
  obtain ⟨D, hD⟩ := GLUA.exists_bound_deriv_smoothTransition
  set M := 1 + max |C| |D|
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (le_max_of_le_left (abs_nonneg C))
  refine ⟨M * K, k, mul_nonneg (zero_le_one.trans hM1) hK, hk, ?_, fun N hN => ?_⟩
  · have hw : ∀ {a e : ℝ}, 0 ≤ e → a ≤ K * e → a ≤ M * K * e := fun he ha =>
      ha.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK hM1) he)
    exact ⟨h.contDiffOn, h.edge_mem,
      fun x hx hb => (h.main_le x hx hb).imp (hw (Real.exp_nonneg _)) (hw (Real.exp_nonneg _)),
      fun c hc y hy hd =>
        (h.corner_le c hc y hy hd).imp (hw (Real.exp_nonneg _)) (hw (Real.exp_nonneg _))⟩
  obtain ⟨⟨-, hs, -⟩, he⟩ := cut_mem_triangleSections hf N
  refine ⟨?_, fun x hx hx' => Submodule.smul_mem _ _ (h.edge_mem x hx hx'),
    fun x hx hbig => ?_, fun c hc y hy hdeep => ?_⟩
  · rw [puncturedStrip_zero]
    exact hs.of_le (by exact_mod_cast le_top)
  · obtain ⟨b₀, b₁⟩ := h.main_le x hx hbig
    rw [puncturedStrip_zero] at hx
    have hh : -N < (cornerCoord x).2 := by
      linarith [neg_one_lt_cornerCoord (hbig 0 (Finset.mem_singleton_self 0))]
    have hev : (fun z => triangleCutoff N z • f z) =ᶠ[𝓝[strip] x]
        fun z => middleCutoff N z.2 • f z := by
      rw [← nhdsWithin_inter_of_mem' (s := strip) (t := ({0}ᶜ : Set (ℝ × ℝ)))
        (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hx.2))]
      filter_upwards [(contDiffOn_cornerCoord.continuousOn.snd x hx).eventually
        (lt_mem_nhds hh)] with z hz
      rw [triangleCutoff, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    have hdf : DifferentiableWithinAt ℝ f strip x := by
      have h1 := (h.contDiffOn x (by rwa [puncturedStrip_zero])).differentiableWithinAt one_ne_zero
      rw [puncturedStrip_zero] at h1
      exact (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hx.2)).1 h1
    have hcd : HasFDerivAt (fun z : ℝ × ℝ => middleCutoff N z.2)
        ((deriv (middleCutoff N) x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
      (((contDiff_middleCutoff N).differentiable (by simp)) x.2).hasDerivAt.comp_hasFDerivAt x
        hasFDerivAt_snd
    have hmid : |middleCutoff N x.2| ≤ 1 := by
      rw [middleCutoff, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _))]
      exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)
    obtain ⟨g₀, g₁⟩ := Punctured.norm_smul_jet_le (a := 1) (b := max |C| |D|) hx.1
      hcd.differentiableAt hdf hmid
      (by
        rw [hcd.fderiv, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans
          (((hC N x.2).trans (le_abs_self C)).trans (le_max_left _ _))) b₀ b₁
    refine ⟨?_, ?_⟩
    · rw [mul_assoc]
      exact ((congrArg norm (hev.self_of_nhdsWithin hx.1)).trans_le g₀)
    · rw [hev.fderivWithin_eq_of_mem hx.1, mul_assoc]
      exact g₁
  · obtain rfl := Finset.mem_singleton.1 hc
    obtain ⟨b₀, b₁⟩ := h.corner_le 0 (Finset.mem_singleton_self 0) y hy hdeep
    have hlt : Real.exp (2 * π * y.2) < 1 / 12 := hdeep.trans_lt (by norm_num)
    have hev : (fun w => triangleCutoff N (holoMap (cornerInv 0) w) •
          f (holoMap (cornerInv 0) w)) =ᶠ[𝓝[strip] y]
        fun w => Real.smoothTransition (w.2 + N + 1) • f (holoMap (cornerInv 0) w) :=
      mem_of_superset (inter_mem_nhdsWithin _ (Punctured.isOpen_deep.mem_nhds hlt)) fun w hw => by
        obtain ⟨e₁, e₂⟩ := cornerCoord_cornerInv hw.1 hw.2
        show triangleCutoff N _ • _ = _
        rw [triangleCutoff, middleCutoff_eq_one (by linarith), one_mul, e₁]
    have hτm := fun w (hw : w ∈ strip) (hd : Real.exp (2 * π * w.2) < 1 / 12) =>
      (Punctured.cornerInv_mem isSpaced_zero (Finset.mem_singleton_self (0 : ℝ)) hw hd).1
    have hy0 : y.2 < 0 := by
      have : Real.exp (2 * π * y.2) < 1 := hlt.trans (by norm_num)
      nlinarith [Real.exp_lt_one_iff.1 this, Real.pi_pos]
    have hdf : DifferentiableWithinAt ℝ (fun w => f (holoMap (cornerInv 0) w)) strip y :=
      ((h.contDiffOn _ (hτm y hy hlt)).comp_of_preimage_mem_nhdsWithin y
        (Punctured.contDiffAt_cornerInv hy0).contDiffWithinAt
        (mem_nhdsWithin.2 ⟨_, Punctured.isOpen_deep, hlt,
          fun w hw => hτm w hw.2 hw.1⟩)).differentiableWithinAt one_ne_zero
    have hcd : HasFDerivAt (fun w : ℝ × ℝ => Real.smoothTransition (w.2 + N + 1))
        ((deriv Real.smoothTransition (y.2 + N + 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp))
        (y.2 + N + 1)).hasDerivAt.comp_hasFDerivAt y (f := fun w : ℝ × ℝ => w.2 + N + 1)
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add_const N).add_const 1)
    obtain ⟨g₀, g₁⟩ := Punctured.norm_smul_jet_le (a := 1) (b := max |C| |D|) hy
      hcd.differentiableAt hdf
      (abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (y.2 + N + 1)],
        Real.smoothTransition.le_one _⟩)
      (by
        rw [hcd.fderiv, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans
          (((hD _).trans (le_abs_self D)).trans (le_max_right _ _))) b₀ b₁
    refine ⟨?_, ?_⟩
    · rw [mul_assoc]
      exact ((congrArg norm (hev.self_of_nhdsWithin hy)).trans_le g₀)
    · rw [hev.fderivWithin_eq_of_mem hy, mul_assoc]
      exact g₁

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Convergence.**  A good unknown is the limit of its cuts as sections. -/
theorem tendsto_triangleSectionEmb_cut (hp : 2 < p) (hp' : p ≠ ⊤)
    (f : triangleSectionSubmodule d) :
    Tendsto (fun N : ℝ => triangleSectionEmb (p := p) hp hp'
        ⟨fun x => triangleCutoff N x • (f : ℝ × ℝ → Fin d → ℂ) x, cut_mem_triangleSections f.2 N⟩)
      atTop (𝓝 (triangleSectionEmb hp hp' f)) := by
  obtain ⟨K, k, hK, hk, h, hcut⟩ := hasPuncturedDecay_cut f.2
  have hone : ∀ x ∈ openStrip, ∀ᶠ N : ℝ in atTop,
      (fun z => triangleCutoff N z • (f : ℝ × ℝ → Fin d → ℂ) z) =ᶠ[𝓝 x] f.1 := by
    intro x hx
    filter_upwards [eventually_gt_atTop |x.2|, eventually_gt_atTop (-(cornerCoord x).2)]
      with N h₁ h₂
    have hc : ContinuousAt (fun z => (cornerCoord z).2) x :=
      (contDiffOn_cornerCoord.continuousOn.snd x (openStrip_subset_triangleStrip hx)).continuousAt
        (mem_of_superset (isOpen_openStrip.mem_nhds hx) fun z hz =>
          openStrip_subset_triangleStrip hz)
    filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.eventually (gt_mem_nhds h₁),
      hc.eventually (lt_mem_nhds (show -N < _ by linarith))] with z h₃ h₄
    rw [triangleCutoff_eq_one h₃.le h₄.le, one_smul]
  refine Punctured.tendsto_section_of_decay hp' hK hk h
    ((eventually_ge_atTop 1).mono fun N hN => hcut N hN)
    (fun x hx => tendsto_nhds_of_eventually_eq ((hone x hx).mono fun N hN => hN.eq_of_nhds))
    (fun x hx => tendsto_nhds_of_eventually_eq ((hone x hx).mono fun N hN => hN.fderiv_eq))
    (Eventually.of_forall fun N => ?_) ?_
  · rw [rep_triangleSectionEmb]
    exact fun _ _ => rfl
  · rw [rep_triangleSectionEmb]
    exact fun _ _ => rfl

/-- **Good unknowns that vanish late at the three ends are dense.** -/
theorem exists_triangleSection_vanishing (hp : 2 < p) (hp' : p ≠ ⊤)
    (f : triangleSectionSubmodule d) {r : ℝ}
    (hf : ∀ q ∈ triangleStrip, ‖(f : ℝ × ℝ → Fin d → ℂ) q‖ ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ g : triangleSectionSubmodule d,
      (∀ q ∈ triangleStrip, ‖(g : ℝ × ℝ → Fin d → ℂ) q‖ ≤ r) ∧
      (∀ q : ℝ × ℝ, N + 1 ≤ |q.2| ∨ (cornerCoord q).2 ≤ -(N + 1) →
        (g : ℝ × ℝ → Fin d → ℂ) q = 0) ∧
      ‖triangleSectionEmb (p := p) hp hp' g - triangleSectionEmb hp hp' f‖ ≤ δ := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 (tendsto_triangleSectionEmb_cut hp hp' f)) δ hδ)
  refine ⟨N₀, fun N hN => ⟨⟨_, cut_mem_triangleSections f.2 N⟩, fun q hq => ?_, fun q hq => ?_,
    (dist_eq_norm _ _).symm.trans_le (hN₀ N hN).le⟩⟩
  · simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (triangleCutoff_mem_Icc N q).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (triangleCutoff_mem_Icc N q).2).trans (hf q hq)
  · simp [triangleCutoff_eq_zero hq]

end FarFloer.Signs
