/-
Straightening a curve along a side of a rectangle.
-/
import Canon.Lemmas.Clasper.RoundPiece.Cut

/-!
# Straightening a curve along a side of a rectangle

A smooth curve in the plane contains a side of a rectangle.  Beyond the ends of the side it is moved
into the line through the side by a shear which leaves the rectangle alone.

## Main results

* `Clasper.exists_straightening`
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- The zero set of a function of the plane is a graph near a regular point. -/
theorem exists_graph {u : ℂ → ℝ} {z : ℂ} (hu : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ u w) (h0 : u z = 0)
    (h1 : 0 < fderiv ℝ u z 1) (hI : fderiv ℝ u z Complex.I = 0) :
    ∃ κ : ℝ → ℝ, (∀ᶠ y in 𝓝 z.im, ContDiffAt ℝ ∞ κ y) ∧
      ∀ᶠ w in 𝓝 z, u w = 0 ↔ κ w.im = w.re := by
  let G : ℂ → ℂ := fun w => ⟨u w, w.im⟩
  have hG : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ G w := hu.mono fun w hw =>
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp w
      (hw.prodMk Complex.imCLM.contDiff.contDiffAt)
  have hG' : HasFDerivAt G ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((fderiv ℝ u z).prod Complex.imCLM)) z :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
      ((hu.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk Complex.imCLM.hasFDerivAt)
  have hdet : 0 < (fderiv ℝ G z).det := by
    rw [hG'.fderiv, det_eq_of_re_eq_zero (by simp [hI])]
    simpa using h1
  obtain ⟨Φ, hz, hΦ⟩ := isLocalDiffeomorphAt_of_det_pos hG hdet
  have hc : ContDiff ℝ ∞ fun y : ℝ => (⟨0, y⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hGz : (⟨0, z.im⟩ : ℂ) = Φ z := by
    rw [← hΦ hz]
    simp [G, h0]
  have hzt : (⟨0, z.im⟩ : ℂ) ∈ Φ.target := hGz ▸ Φ.map_source hz
  have htgt : ∀ᶠ y : ℝ in 𝓝 z.im, (⟨0, y⟩ : ℂ) ∈ Φ.target :=
    hc.continuous.continuousAt.eventually (Φ.open_target.mem_nhds hzt)
  refine ⟨fun y => (Φ.invFun ⟨0, y⟩).re, ?_, ?_⟩
  · filter_upwards [htgt] with y hy
    exact Complex.reCLM.contDiff.contDiffAt.comp y
      ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy)).contDiffAt.comp y
        hc.contDiffAt)
  · filter_upwards [Φ.open_source.mem_nhds hz, Complex.continuous_im.continuousAt.eventually htgt]
      with w hw hw'
    constructor
    · intro h
      have h2 : (⟨0, w.im⟩ : ℂ) = Φ w := by
        rw [← hΦ hw]
        simp [G, h]
      rw [h2]
      exact congrArg Complex.re (Φ.left_inv hw)
    · intro h
      have h2 : G (Φ.invFun ⟨0, w.im⟩) = ⟨0, w.im⟩ :=
        (hΦ (Φ.map_target hw')).trans (Φ.right_inv hw')
      have h3 : Φ.invFun ⟨0, w.im⟩ = w := Complex.ext h (congrArg Complex.im h2 :)
      rw [h3] at h2
      exact congrArg Complex.re h2

/-- A function which vanishes on a vertical line and increases across it has the sign of the
abscissa. -/
theorem eventually_sign_eq_sign_re {v : ℂ → ℝ} {z : ℂ} (hv : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ v w)
    (hz : z.re = 0) (h0 : ∀ᶠ w in 𝓝 z, w.re = 0 → v w = 0) (h1 : 0 < fderiv ℝ v z 1) :
    ∀ᶠ w in 𝓝 z, SignType.sign (v w) = SignType.sign w.re := by
  have hc : ContinuousAt (fun w => fderiv ℝ v w 1) z :=
    (hv.self_of_nhds.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (hv.and (h0.and (hc.eventually (lt_mem_nhds h1))))
  filter_upwards [ball_mem_nhds z hr] with w hw
  have hmem : ∀ t ∈ uIcc 0 w.re, (⟨t, w.im⟩ : ℂ) ∈ ball z r := fun t ht => by
    rw [mem_ball_iff_norm] at hw ⊢
    refine lt_of_le_of_lt ?_ hw
    have h2 := abs_le_iff_mul_self_le.1 (abs_sub_left_of_mem_uIcc ht)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simpa [hz] using h2
  have hmono : StrictMonoOn (fun t : ℝ => v ⟨t, w.im⟩) (uIcc 0 w.re) := by
    have hd : ∀ t ∈ uIcc 0 w.re, HasDerivAt (fun t : ℝ => v ⟨t, w.im⟩) (fderiv ℝ v ⟨t, w.im⟩ 1) t :=
      fun t ht => by
        have hl : HasDerivAt (fun t : ℝ => (⟨t, w.im⟩ : ℂ)) 1 t := by
          have h2 := Complex.ofRealCLM.hasDerivAt (x := t) |>.add_const (⟨0, w.im⟩ : ℂ)
          refine (h2.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv (by simp)
          apply Complex.ext <;> simp
        exact ((hb _ (hmem t ht)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl
    refine strictMonoOn_of_deriv_pos (convex_uIcc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hd t (interior_subset ht)).deriv]
    exact (hb _ (hmem t (interior_subset ht))).2.2
  have h2 : v ⟨0, w.im⟩ = 0 := (hb _ (hmem 0 left_mem_uIcc)).2.1 rfl
  have h3 : v ⟨w.re, w.im⟩ = v w := rfl
  rcases lt_trichotomy w.re 0 with h | h | h
  · have h4 := hmono right_mem_uIcc left_mem_uIcc h
    rw [sign_neg h, sign_neg (h2 ▸ h4)]
  · rw [h, sign_zero, ← h3, h, h2, sign_zero]
  · have h4 := hmono left_mem_uIcc right_mem_uIcc h
    rw [sign_pos h, sign_pos (h2 ▸ h4)]

/-- The derivative of a point which moves along the imaginary axis. -/
theorem hasDerivAt_mk_zero (y : ℝ) : HasDerivAt (fun y : ℝ => (⟨0, y⟩ : ℂ)) Complex.I y := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
  refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv (by simp)
  apply Complex.ext <;> simp

/-- A function which vanishes on the left side of the rectangle is stationary along it, at the ends
too. -/
theorem fderiv_I_eq_zero {u : ℂ → ℝ} (h0 : ∀ w : ℂ, w.re = 0 → |w.im| ≤ 1 → u w = 0) {w : ℂ}
    (hw : w.re = 0) (hw' : |w.im| ≤ 1) (hu : DifferentiableAt ℝ u w) :
    fderiv ℝ u w Complex.I = 0 := by
  have hw0 : (⟨0, w.im⟩ : ℂ) = w := Complex.ext hw.symm rfl
  have h2 : HasDerivAt (fun y : ℝ => u ⟨0, y⟩) (fderiv ℝ u w Complex.I) w.im := by
    refine HasFDerivAt.comp_hasDerivAt (l := u) w.im ?_ (hasDerivAt_mk_zero w.im)
    rw [hw0]
    exact hu.hasFDerivAt
  have hmem : w.im ∈ Icc (-1 : ℝ) 1 := abs_le.1 hw'
  have h3 : HasDerivWithinAt (fun y : ℝ => u ⟨0, y⟩) 0 (Icc (-1) 1) w.im :=
    (hasDerivWithinAt_const w.im _ (0 : ℝ)).congr (fun y hy => h0 _ rfl (abs_le.2 hy))
      (h0 _ rfl hw')
  exact (uniqueDiffOn_Icc (by norm_num) w.im hmem).eq_deriv _ h2.hasDerivWithinAt h3

/-- **Straightening a curve along a side of a rectangle.**  A function vanishes on the left side of
the rectangle `0 ≤ Re w ≤ 1`, `|Im w| ≤ 1` and increases across it.  After a shear which fixes the
rectangle it vanishes on the line through this side, near the side. -/
theorem exists_straightening {u : ℂ → ℝ}
    (hu : ∀ w : ℂ, w.re = 0 → |w.im| ≤ 1 → ∀ᶠ w' in 𝓝 w, ContDiffAt ℝ ∞ u w')
    (h0 : ∀ w : ℂ, w.re = 0 → |w.im| ≤ 1 → u w = 0)
    (h1 : ∀ w : ℂ, w.re = 0 → |w.im| ≤ 1 → 0 < fderiv ℝ u w 1) :
    ∃ κ : ℝ → ℝ, (∀ y, |y| ≤ 1 → κ y = 0 ∧ ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ κ y') ∧
      ∀ w : ℂ, w.re = 0 → |w.im| ≤ 1 → ∀ᶠ w' in 𝓝 w,
        SignType.sign (u (w' + κ w'.im)) = SignType.sign w'.re := by
  -- near every point of the side the zero set is a graph
  have hgraph : ∀ t : ℝ, |t| ≤ 1 → ∃ κ : ℝ → ℝ, (∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ κ y) ∧
      (∀ᶠ w in 𝓝 (⟨0, t⟩ : ℂ), u w = 0 ↔ κ w.im = w.re) ∧ ∀ᶠ y in 𝓝 t, |y| ≤ 1 → κ y = 0 :=
    fun t ht => by
      obtain ⟨κ, h2, h3⟩ := exists_graph (z := ⟨0, t⟩) (hu _ rfl ht) (h0 _ rfl ht) (h1 _ rfl ht)
        (fderiv_I_eq_zero h0 rfl ht ((hu _ rfl ht).self_of_nhds.differentiableAt (by simp)))
      refine ⟨κ, h2, h3, ?_⟩
      filter_upwards [(hasDerivAt_mk_zero t).continuousAt.eventually h3] with y hy hy'
      exact hy.1 (h0 _ rfl hy')
  obtain ⟨κ₁, h2, h3, h4⟩ := hgraph 1 (by simp)
  obtain ⟨κ₂, h5, h6, h7⟩ := hgraph (-1) (by simp)
  let κ : ℝ → ℝ := fun y => if 1 < y then κ₁ y else if y < -1 then κ₂ y else 0
  have hκ0 : ∀ y, |y| ≤ 1 → κ y = 0 := fun y hy => by
    simp only [κ, if_neg (abs_le.1 hy).2.not_gt, if_neg (abs_le.1 hy).1.not_gt]
  have hκ : ∀ t : ℝ, |t| ≤ 1 → ∃ κ' : ℝ → ℝ, κ =ᶠ[𝓝 t] κ' ∧ (∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ κ' y) ∧
      ∀ᶠ w in 𝓝 (⟨0, t⟩ : ℂ), u w = 0 ↔ κ' w.im = w.re := fun t ht => by
    rcases eq_or_ne t 1 with rfl | ht1
    · refine ⟨κ₁, ?_, h2, h3⟩
      filter_upwards [h4, lt_mem_nhds (show (-1 : ℝ) < 1 by norm_num)] with y hy hy'
      by_cases h : 1 < y
      · exact if_pos h
      · have h' : |y| ≤ 1 := abs_le.2 ⟨hy'.le, not_lt.1 h⟩
        rw [hκ0 y h', hy h']
    rcases eq_or_ne t (-1) with rfl | ht2
    · refine ⟨κ₂, ?_, h5, h6⟩
      filter_upwards [h7, gt_mem_nhds (show (-1 : ℝ) < 1 by norm_num)] with y hy hy'
      by_cases h : y < -1
      · simp only [κ, if_neg (not_lt.2 (le_of_lt hy')), if_pos h]
      · have h' : |y| ≤ 1 := abs_le.2 ⟨not_lt.1 h, le_of_lt hy'⟩
        rw [hκ0 y h', hy h']
    · obtain ⟨κ', h8, h9, h10⟩ := hgraph t ht
      refine ⟨κ', ?_, h8, h9⟩
      have ht' : |t| < 1 := lt_of_le_of_ne ht fun h => by
        rcases (abs_eq (by norm_num)).1 h with h | h
        exacts [ht1 h, ht2 h]
      filter_upwards [h10, continuous_abs.continuousAt.eventually (gt_mem_nhds ht')] with y hy hy'
      rw [hκ0 y (le_of_lt hy'), hy (le_of_lt hy')]
  refine ⟨κ, fun y hy => ⟨hκ0 y hy, ?_⟩, fun w hw hw' => ?_⟩
  · obtain ⟨κ', h8, h9, -⟩ := hκ y hy
    filter_upwards [h8.eventuallyEq_nhds, h9] with y' h10 h11 using h11.congr_of_eventuallyEq h10
  · obtain ⟨κ', h8, h9, h10⟩ := hκ w.im hw'
    have hw0 : (⟨0, w.im⟩ : ℂ) = w := Complex.ext hw.symm rfl
    rw [hw0] at h10
    have hsm : ∀ᶠ w' in 𝓝 w, ContDiffAt ℝ ∞ (fun w' : ℂ => w' + (κ w'.im : ℂ)) w' := by
      filter_upwards [Complex.continuous_im.continuousAt.eventually h8.eventuallyEq_nhds,
        Complex.continuous_im.continuousAt.eventually h9] with w' h11 h12
      exact contDiffAt_id.add (Complex.ofRealCLM.contDiff.contDiffAt.comp w'
        ((h12.congr_of_eventuallyEq h11).comp w' Complex.imCLM.contDiff.contDiffAt))
    have hT : ContinuousAt (fun w' : ℂ => w' + (κ w'.im : ℂ)) w := hsm.self_of_nhds.continuousAt
    have hTw : w + (κ w.im : ℂ) = w := by simp [hκ0 _ hw']
    rw [ContinuousAt, hTw] at hT
    have hsm' : ∀ᶠ w' in 𝓝 w, ContDiffAt ℝ ∞ (fun w' : ℂ => u (w' + (κ w'.im : ℂ))) w' := by
      filter_upwards [hsm, hT.eventually (hu w hw hw')] with w' h11 h12 using h12.comp w' h11
    refine eventually_sign_eq_sign_re hsm' hw ?_ ?_
    · filter_upwards [hT.eventually h10, Complex.continuous_im.continuousAt.eventually h8]
        with w' h11 h12 h13
      refine h11.2 ?_
      simp [h13, ← h12]
    · have hline : HasDerivAt (fun t : ℝ => w + (t : ℂ)) 1 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).const_add w
      have h11 : HasDerivAt (fun t : ℝ => u (w + (t : ℂ))) (fderiv ℝ u w 1) 0 := by
        refine HasFDerivAt.comp_hasDerivAt (l := u) 0 ?_ hline
        simpa using ((hu w hw hw').self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have h12 : HasDerivAt (fun t : ℝ => u (w + (t : ℂ) + (κ (w + (t : ℂ)).im : ℂ)))
          (fderiv ℝ (fun w' : ℂ => u (w' + (κ w'.im : ℂ))) w 1) 0 := by
        refine HasFDerivAt.comp_hasDerivAt (l := fun w' : ℂ => u (w' + (κ w'.im : ℂ))) 0 ?_ hline
        simpa using (hsm'.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have h13 : (fun t : ℝ => u (w + (t : ℂ) + (κ (w + (t : ℂ)).im : ℂ))) =
          fun t : ℝ => u (w + (t : ℂ)) := by
        ext t
        simp [hκ0 _ hw']
      rw [h13] at h12
      rw [h12.unique h11]
      exact h1 w hw hw'

end Clasper
