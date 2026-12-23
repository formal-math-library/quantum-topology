/-
The rectangles of a surface beyond their long sides.
-/
import Canon.Lemmas.Clasper.RoundPiece.Straighten
import Canon.Lemmas.Clasper.RoundPiece.Surface
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The rectangles of a surface beyond their long sides

The maps of the rectangles of a surface are changed beyond the long sides so that the pieces lie on
the other side of the lines through the short sides.

## Main results

* `Clasper.IsRoundSurface.exists_side`
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {nl nd nn ne : ℕ} {F : Type*} [TopologicalSpace F] [ChartedSpace ℂ F]
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {ψ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → F} {β : Fin ne → ℂ → F}

/-- Near a short side the piece is one side of a graph. -/
theorem IsRoundSurface.exists_shear [T2Space F] (h : IsRoundSurface ends ψ β)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    ∃ κ : ℝ → ℝ, (∀ y, |y| ≤ 1 → κ y = 0 ∧ ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ κ y') ∧
      ∀ w ∈ roundBand, w.re = 0 → ∀ᶠ w' in 𝓝 w,
        β (ends x).1 (flipRect (ends x).2 (w' + κ w'.im)) ∈
          ψ (endConstituent x) '' roundPiece (endConstituent x) ↔ w'.re ≤ 0 := by
  obtain ⟨N, hN, hRN, hinj, hd⟩ := h.exists_nhd (endConstituent x)
  obtain ⟨f, hf⟩ := h.exists_edgeGerm x hN hRN hinj hd
  have hS : ∀ w : ℂ, w.re = 0 → |w.im| ≤ 1 → w ∈ roundBand := fun w hw hw' =>
    ⟨hw.ge, by rw [hw]; norm_num, hw'⟩
  let u : ℂ → ℝ := fun w => ‖f w‖ ^ 2 - 1
  have hu : ∀ w : ℂ, w.re = 0 → |w.im| ≤ 1 → ∀ᶠ w' in 𝓝 w, ContDiffAt ℝ ∞ u w' := fun w hw hw' => by
    obtain ⟨Φ, h1, h2⟩ := (hf w (hS w hw hw') hw).1
    filter_upwards [Φ.open_source.mem_nhds h1] with w' h3
    have h4 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f w' := ⟨Φ, h3, h2⟩
    exact (h4.contMDiffAt.contDiffAt.norm_sq ℝ).sub contDiffAt_const
  have h0 : ∀ w : ℂ, w.re = 0 → |w.im| ≤ 1 → u w = 0 := fun w hw hw' => by
    simp only [u, (hf w (hS w hw hw') hw).2.1]
    norm_num
  have h1 : ∀ w : ℂ, w.re = 0 → |w.im| ≤ 1 → 0 < fderiv ℝ u w 1 := fun w hw hw' => by
    have hm := hS w hw hw'
    obtain ⟨hl, hn, hev⟩ := hf w hm hw
    have hud : DifferentiableAt ℝ u w :=
      (hu w hw hw').self_of_nhds.differentiableAt (by simp)
    have hne : fderiv ℝ u w 1 ≠ 0 := fun h2 => by
      obtain ⟨v, hv⟩ : ∃ v : ℂ, fderiv ℝ f w v = f w := by
        rw [← mfderiv_eq_fderiv]
        exact (hl.mfderivToContinuousLinearEquiv (by simp)).surjective (f w)
      have h3 : fderiv ℝ u w v = 2 := by
        have h4 := (hl.contMDiffAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        rw [(h4.norm_sq.sub_const 1).fderiv]
        simp [hv, hn]
      have h5 : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
      rw [h5, map_add, map_smul, map_smul, h2, fderiv_I_eq_zero h0 hw hw' hud] at h3
      norm_num at h3
    refine lt_of_le_of_ne (not_lt.1 fun h2 => ?_) hne.symm
    have hline : HasDerivAt (fun t : ℝ => w + (t : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).const_add w
    have h3 : HasDerivAt (fun t : ℝ => u (w + (t : ℂ))) (fderiv ℝ u w 1) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (l := u) 0 ?_ hline
      simpa using hud.hasFDerivAt
    have h4 := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun t : ℝ => u (w + (t : ℂ)))
      (x₀ := 0) (by rw [h3.deriv]; exact h2) (by simpa using h0 w hw hw')
    have h5 : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝[>] 0) (𝓝 w) := by
      simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨h6, -, -, h7⟩, ht0, ht1⟩ := (((h4.filter_mono nhdsWithin_le_nhds).and
      (h5.eventually hev)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
    rw [sign_neg (show (0 : ℝ) - t < 0 by linarith), sign_eq_neg_one_iff, sub_neg,
      sq_lt_one_iff₀ (norm_nonneg _)] at h6
    obtain ⟨ζ, hζ, e⟩ := h7.2 h6.le
    have h8 : w + (t : ℂ) ∈ roundBand := ⟨by simp [hw, ht0.le], by simp [hw, ht1.le], by simpa⟩
    have h9 := (h.meets _ _ _ (flipRect_mem h8) ζ hζ e.symm).2
    revert h9
    cases (ends x).2 <;> simp [flipRect, hw, ht0.ne', ht1.ne, sub_eq_zero, ht1.ne']
  obtain ⟨κ, hκ, hκu⟩ := exists_straightening hu h0 h1
  refine ⟨κ, hκ, fun w hw hw0 => ?_⟩
  have hT : ContinuousAt (fun w' : ℂ => w' + (κ w'.im : ℂ)) w := by
    have h2 := (hκ w.im hw.2.2).2.self_of_nhds.continuousAt
    exact continuousAt_id.add (Complex.continuous_ofReal.continuousAt.comp
      (ContinuousAt.comp (g := κ) h2 Complex.continuous_im.continuousAt))
  have hTw : w + (κ w.im : ℂ) = w := by simp [(hκ w.im hw.2.2).1]
  rw [ContinuousAt, hTw] at hT
  filter_upwards [hT.eventually (hf w hw hw0).2.2, hκu w hw0 hw.2.2] with w' h2 h3
  rw [h2.2.2, ← sign_nonpos_iff (a := w'.re), ← h3, sign_nonpos_iff]
  simp only [u, sub_nonpos]
  rw [sq_le_one_iff₀ (norm_nonneg _)]

/-- The rectangle is convex and has interior points. -/
theorem uniqueDiffOn_roundBand : UniqueDiffOn ℝ roundBand := by
  have h : roundBand = Icc 0 1 ×ℂ Icc (-1) 1 := by
    ext w
    simp [roundBand, Complex.mem_reProdIm, abs_le, and_assoc]
  rw [h]
  refine uniqueDiffOn_convex (((convex_Icc 0 1).linear_preimage Complex.reLm).inter
    ((convex_Icc (-1) 1).linear_preimage Complex.imLm)) ?_
  rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
  exact ⟨⟨1 / 2, 0⟩, by norm_num, by norm_num⟩

/-- **The rectangles beyond their long sides.**  The maps of the rectangles can be changed outside
the rectangles so that the pieces lie on the other side of the lines through the short sides. -/
theorem IsRoundSurface.exists_side [T2Space F] (h : IsRoundSurface ends ψ β) :
    ∃ β' : Fin ne → ℂ → F, (∀ e, EqOn (β' e) (β e) roundBand) ∧ IsRoundSurface ends ψ β' ∧
      ∀ x, ∀ w ∈ roundBand, w.re = 0 → ∀ᶠ w' in 𝓝 w,
        β' (ends x).1 (flipRect (ends x).2 w') ∈
          ψ (endConstituent x) '' roundPiece (endConstituent x) ↔ w'.re ≤ 0 := by
  choose κ hκ hκβ using h.exists_shear
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (2 - 4 * t)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hχ1 : ∀ t, t ≤ 1 / 4 → χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hχ0 : ∀ t, 1 / 2 ≤ t → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  let θ : Fin ne → ℂ → ℂ := fun e w => w + (χ w.re * κ (ends.symm (e, false)) w.im : ℝ) -
    (χ (1 - w.re) * κ (ends.symm (e, true)) (-w.im) : ℝ)
  have hθ : ∀ e, ∀ w ∈ roundBand, θ e w = w := fun e w hw => by
    have h1 : |(-w.im)| ≤ 1 := by
      rw [abs_neg]
      exact hw.2.2
    simp [θ, (hκ _ _ hw.2.2).1, (hκ _ _ h1).1]
  have hθs : ∀ e, ∀ w ∈ roundBand, ∀ᶠ w' in 𝓝 w, ContDiffAt ℝ ∞ (θ e) w' := fun e w hw => by
    have h1 : |(-w.im)| ≤ 1 := by
      rw [abs_neg]
      exact hw.2.2
    filter_upwards [Complex.continuous_im.continuousAt.eventually
      (hκ (ends.symm (e, false)) _ hw.2.2).2, Complex.continuous_im.neg.continuousAt.eventually
      (hκ (ends.symm (e, true)) _ h1).2] with w' h2 h3
    have hre : ContDiffAt ℝ ∞ Complex.re w' := Complex.reCLM.contDiff.contDiffAt
    have him : ContDiffAt ℝ ∞ Complex.im w' := Complex.imCLM.contDiff.contDiffAt
    exact (contDiffAt_id.add (Complex.ofRealCLM.contDiff.contDiffAt.comp w'
      ((hχ.contDiffAt.comp w' hre).mul (h2.comp w' him)))).sub
        (Complex.ofRealCLM.contDiff.contDiffAt.comp w'
          ((hχ.contDiffAt.comp w' (contDiffAt_const.sub hre)).mul (h3.comp w' him.neg)))
  have hθd : ∀ e, ∀ w ∈ roundBand, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (θ e) w :=
    fun e w hw => by
      refine isLocalDiffeomorphAt_of_det_pos (hθs e w hw) ?_
      have h1 : DifferentiableAt ℝ (θ e) w :=
        (hθs e w hw).self_of_nhds.differentiableAt (by simp)
      have h2 : fderiv ℝ (θ e) w = ContinuousLinearMap.id ℝ ℂ := by
        rw [← h1.fderivWithin (uniqueDiffOn_roundBand w hw),
          fderivWithin_congr (f := id) (hθ e) (hθ e w hw)]
        exact fderivWithin_id (uniqueDiffOn_roundBand w hw)
      rw [h2]
      simp [ContinuousLinearMap.det]
  have hβ' : ∀ e, EqOn (fun w => β e (θ e w)) (β e) roundBand := fun e w hw =>
    congrArg (β e) (hθ e w hw)
  refine ⟨fun e w => β e (θ e w), hβ', ⟨h.piece_diffeo, h.piece_inj, fun e w hw => ?_,
    fun e e' w hw w' hw' he => ?_, fun x w hw hw0 => ?_, fun e c w hw ζ hζ he => ?_⟩,
    fun x w hw hw0 => ?_⟩
  · refine IsLocalDiffeomorphAt.comp _ _ (hθd e w hw) ?_
    rw [hθ e w hw]
    exact h.band_diffeo e w hw
  · exact h.band_inj e e' w hw w' hw' ((hβ' e hw).symm.trans (he.trans (hβ' e' hw')))
  · have h1 := h.attached x w hw hw0
    rwa [← hβ' _ (flipRect_mem hw)] at h1
  · exact h.meets e c w hw ζ hζ ((hβ' e hw).symm.trans he)
  · filter_upwards [hκβ x w hw hw0, Complex.continuous_re.continuousAt.eventually
      (gt_mem_nhds (show w.re < 1 / 4 by rw [hw0]; norm_num))] with w' h1 h2
    have h3 : θ (ends x).1 (flipRect (ends x).2 w') = flipRect (ends x).2 (w' + κ x w'.im) := by
      obtain ⟨⟨e, b⟩, rfl⟩ := ends.symm.surjective x
      rw [Equiv.apply_symm_apply]
      cases b
      · simp [θ, flipRect, hχ1 _ (le_of_lt h2), hχ0 (1 - w'.re) (by linarith)]
      · simp [θ, flipRect, hχ1 _ (le_of_lt h2), hχ0 (1 - w'.re) (by linarith)]
        ring
    rw [h3]
    exact h1

end Clasper
