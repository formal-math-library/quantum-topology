/-
The coordinate at the puncture of the triangle on the closed strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart

/-!
# The coordinate at the puncture on the closed strip

The coordinate at the puncture is smooth up to the edges of the punctured strip, its abscissa is
`1` on the lower and `0` on the upper part of the left edge, and a negative enough height means
that the point is close to the puncture.

## Main results

* `FloerAnalysis.contDiffOn_cornerCoord`, `FloerAnalysis.cornerCoord_fst_lower`,
  `FloerAnalysis.cornerCoord_fst_upper`, `FloerAnalysis.exists_corner_small`.
-/

open Complex Set Metric HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- On the closed upper half plane without zero the logarithm is that of the half plane turned
back to the right one. -/
theorem log_eq_log_neg_I_mul {q : ℂ} (hq : 0 ≤ q.im) (hne : q ≠ 0) :
    log q = log (-I * q) + π / 2 * I := by
  have hre : 0 ≤ (-I * q).re := by simpa using hq
  have harg := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre)
  have h0 : -I * q ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hne
  have him : (log (-I * q) + π / 2 * I).im = arg (-I * q) + π / 2 := by simp [log_im]
  have h := log_exp (x := log (-I * q) + π / 2 * I)
    (by rw [him]; linarith [Real.pi_pos, harg.1]) (by rw [him]; linarith [Real.pi_pos, harg.2])
  rw [exp_add, exp_log h0, exp_pi_div_two_mul_I] at h
  rwa [show -I * q * I = q by linear_combination (-q) * I_mul_I] at h

/-- Points of the punctured strip as complex numbers. -/
theorem equivRealProd_symm_mem {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    (equivRealProdCLM.symm p).re ∈ Icc (0 : ℝ) 1 ∧
      cornerSize 0 (equivRealProdCLM.symm p) ≠ 0 := by
  have hre : (equivRealProdCLM.symm p).re ∈ Icc (0 : ℝ) 1 := by
    simpa [equivRealProdCLM_symm_apply, strip] using hp.1.1
  refine ⟨hre, fun h => hp.2 ?_⟩
  rw [cornerSize_eq_zero_iff hre] at h
  rw [mem_singleton_iff, ← equivRealProdCLM.apply_symm_apply p, h]
  simp [equivRealProdCLM_apply, Prod.ext_iff]

/-- The coordinate at the puncture extends smoothly to an open set around the punctured strip. -/
theorem exists_extension_cornerCoord : ∃ (O : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ × ℝ), IsOpen O ∧
    triangleStrip ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn g cornerCoord triangleStrip := by
  set q : ℝ × ℝ → ℂ := fun p => -I * (cornerExp 0 (equivRealProdCLM.symm p) - 1)
  set g : ℝ × ℝ → ℝ × ℝ := fun p => equivRealProdCLM (1 + I / π * (log (q p) + π / 2 * I))
  have hc : ContDiff ℝ ∞ q :=
    contDiff_const.mul (((by unfold cornerExp; fun_prop :
      ContDiff ℂ ∞ (cornerExp 0)).restrict_scalars ℝ |>.comp
      equivRealProdCLM.symm.contDiff).sub contDiff_const)
  refine ⟨q ⁻¹' slitPlane, g, isOpen_slitPlane.preimage hc.continuous, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨hre, hsz⟩ := equivRealProd_symm_mem hp
    rw [mem_preimage, mem_slitPlane_iff]
    have him : 0 ≤ (cornerExp 0 (equivRealProdCLM.symm p) - 1).im := by
      simpa using im_cornerExp_nonneg hre
    rcases him.lt_or_eq with h | h
    · exact Or.inl (by simpa [q] using h)
    · refine Or.inr fun h0 => hsz ?_
      have h1 : cornerExp 0 (equivRealProdCLM.symm p) - 1 = 0 := Complex.ext (by
        simp [q] at h0 ⊢
        linarith) h.symm
      simp [cornerSize, h1]
  · exact (equivRealProdCLM.contDiff.contDiffAt.comp p (contDiffAt_const.add
      (contDiffAt_const.mul ((((contDiffAt_log hp).restrict_scalars ℝ).comp p
        hc.contDiffAt).add contDiffAt_const)))).contDiffWithinAt
  · obtain ⟨hr, hs⟩ := equivRealProd_symm_mem hp
    simp only [cornerCoord, holoMap, g, q, cornerMap]
    rw [← log_eq_log_neg_I_mul (by simpa using im_cornerExp_nonneg hr)
      fun h => hs (by simp [cornerSize, h])]

/-- The coordinate at the puncture is smooth up to the edges of the punctured strip. -/
theorem contDiffOn_cornerCoord : ContDiffOn ℝ ∞ cornerCoord triangleStrip := by
  obtain ⟨O, g, -, hO, hg, he⟩ := exists_extension_cornerCoord
  exact (hg.mono hO).congr fun p hp => (he hp).symm

/-- The abscissa at the puncture is one on the lower part of the left edge. -/
theorem cornerCoord_fst_lower {t : ℝ} (ht : t < 0) : (cornerCoord (0, t)).1 = 1 := by
  have he : cornerExp 0 (equivRealProdCLM.symm (0, t)) - 1 =
      ((Real.exp (-(π * t)) - 1 : ℝ) : ℂ) := by
    rw [cornerExp_eq]
    simp [equivRealProdCLM_symm_apply]
  show (cornerMap 0 (equivRealProdCLM.symm (0, t))).re = 1
  rw [re_cornerMap, he, log_im, arg_ofReal_of_nonneg, zero_div, sub_zero]
  rw [sub_nonneg]
  exact Real.one_le_exp (by nlinarith [Real.pi_pos])

/-- The abscissa at the puncture is zero on the upper part of the left edge. -/
theorem cornerCoord_fst_upper {t : ℝ} (ht : 0 < t) : (cornerCoord (0, t)).1 = 0 := by
  have he : cornerExp 0 (equivRealProdCLM.symm (0, t)) - 1 =
      ((Real.exp (-(π * t)) - 1 : ℝ) : ℂ) := by
    rw [cornerExp_eq]
    simp [equivRealProdCLM_symm_apply]
  show (cornerMap 0 (equivRealProdCLM.symm (0, t))).re = 0
  rw [re_cornerMap, he, log_im, arg_ofReal_of_neg, div_self Real.pi_ne_zero, sub_self]
  rw [sub_neg, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-- A negative enough height at the puncture means closeness to it. -/
theorem exists_corner_small {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ triangleStrip, (cornerCoord p).2 < -R → ‖p‖ < ε := by
  set f : ℝ × ℝ → ℝ := fun p => ‖cornerExp 0 (equivRealProdCLM.symm p) - 1‖
  have hf : Continuous f := by simp only [f, cornerExp]; fun_prop
  set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1) \ ball 0 ε
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).diff isOpen_ball
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ p ∈ K, m ≤ f p := by
    refine hK.exists_forall_le' hf.continuousOn fun p hp => norm_pos_iff.2 fun h => hp.2 ?_
    have hp' : p ∈ triangleStrip := ⟨⟨hp.1.1, trivial⟩, fun h0 => hp.2 (by
      rw [mem_singleton_iff.1 h0]; exact mem_ball_self hε)⟩
    exact absurd (by simp [cornerSize, h]) (equivRealProd_symm_mem hp').2
  refine ⟨max 0 (max (1 / 2) (-(Real.log m / π))), le_max_left _ _, fun p hp hlt => ?_⟩
  obtain ⟨hre, hsz⟩ := equivRealProd_symm_mem hp
  have hpos : 0 < f p := norm_pos_iff.2 fun h => hsz (by simp [cornerSize, h])
  have h2 : (cornerCoord p).2 = Real.log (f p) / π := im_cornerMap (c := 0) _
  rw [h2] at hlt
  have h3 : Real.log (f p) / π < -(1 / 2) :=
    hlt.trans_le (neg_le_neg ((le_max_left _ _).trans (le_max_right _ _)))
  have h4 : Real.log (f p) / π < Real.log m / π := hlt.trans_le (by
    linarith [(le_max_right (1 / 2 : ℝ) (-(Real.log m / π))).trans
      (le_max_right 0 (max (1 / 2 : ℝ) (-(Real.log m / π))))])
  have h5 : f p < m := (Real.log_lt_log_iff hpos hm).1 ((div_lt_div_iff_of_pos_right
    Real.pi_pos).1 h4)
  have h6 : f p < 1 / 2 := by
    have hl : Real.log (f p) < -1 := by
      rw [div_lt_iff₀ Real.pi_pos] at h3
      nlinarith [Real.pi_gt_three]
    have h7 : f p < Real.exp (-1) := (Real.log_lt_iff_lt_exp hpos).1 hl
    have h8 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hheight := abs_sub_lt_of_cornerSize_lt (c := 0) (z := equivRealProdCLM.symm p) (by
    rw [cornerSize, normSq_eq_norm_sq]
    change f p ^ 2 < 1 / 4
    nlinarith)
  by_contra hfar
  refine (hmK p ⟨⟨hp.1.1, ?_⟩, fun h => hfar (mem_ball_zero_iff.1 h)⟩).not_gt h5
  simp only [equivRealProdCLM_symm_apply, sub_zero] at hheight
  simp at hheight
  rw [abs_lt] at hheight
  exact ⟨by linarith [hheight.1], by linarith [hheight.2]⟩

end FloerAnalysis
