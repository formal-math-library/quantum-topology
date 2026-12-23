/-
Gauges of the punctured strip from their limits in the ends.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.TRI.GaugeTransfer
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFramedGauge
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# Gauges from their limits in the ends

A smooth field of invertible maps on the punctured strip, preserving exactly the real vectors on
the edges, whose values and derivatives have limits in the two ends of the strip and in the
coordinates at the punctures, is with its inverse a change of frame of sections.

## Main definitions and results

* `FloerAnalysis.Punctured.HasFrameLimits`: limits in an end.
* `FloerAnalysis.Punctured.isScaledGauge_of_frameLimits`: the two gauges.
-/

open Set Filter Metric HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {l : Filter ℝ} {g : ℝ × ℝ → RealLinearMaps d}

/-- In the end `l` the field `g` is differentiable, and it and its derivative converge at each
abscissa, the value to an invertible map. -/
structure HasFrameLimits (l : Filter ℝ) (g : ℝ × ℝ → RealLinearMaps d) : Prop where
  differentiable : ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ᶠ w in (𝓝[Icc (0 : ℝ) 1] s) ×ˢ l, w ∈ strip ∧ DifferentiableWithinAt ℝ g strip w
  value : ∀ s ∈ Icc (0 : ℝ) 1, ∃ z, IsUnit z ∧ Tendsto g ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 z)
  deriv : ∀ s ∈ Icc (0 : ℝ) 1,
    ∃ z, Tendsto (fderivWithin ℝ g strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 z)

/-- The inverse field has limits too. -/
theorem HasFrameLimits.inverse (h : HasFrameLimits l g) :
    HasFrameLimits l fun w => Ring.inverse (g w) := by
  have hunit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ w in (𝓝[Icc (0 : ℝ) 1] s) ×ˢ l, IsUnit (g w) :=
    fun s hs => by
      obtain ⟨z, hz, hg⟩ := h.value s hs
      exact hg.eventually (Units.isOpen.mem_nhds hz)
  have hsmooth : ∀ {z : RealLinearMaps d}, IsUnit z →
      ContDiffAt ℝ 1 (Ring.inverse : RealLinearMaps d → RealLinearMaps d) z := fun hz => by
    rw [← hz.unit_spec]
    exact hz.unit.contDiffAt_ringInverse
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · filter_upwards [h.differentiable s hs, hunit s hs] with w hw hu
    exact ⟨hw.1, ((hsmooth hu).differentiableAt one_ne_zero).comp_differentiableWithinAt w hw.2⟩
  · obtain ⟨z, hz, hg⟩ := h.value s hs
    exact ⟨Ring.inverse z, hz.ringInverse, ((hsmooth hz).continuousAt.tendsto).comp hg⟩
  · obtain ⟨z, hz, hg⟩ := h.value s hs
    obtain ⟨z', hg'⟩ := h.deriv s hs
    refine ⟨(fderiv ℝ Ring.inverse z).comp z', ?_⟩
    refine ((isBoundedBilinearMap_comp.continuous.tendsto (fderiv ℝ Ring.inverse z, z')).comp
      ((((hsmooth hz).continuousAt_fderiv one_ne_zero).tendsto.comp hg).prodMk_nhds hg')).congr'
        ?_
    filter_upwards [h.differentiable s hs, hunit s hs] with w hw hu
    exact ((((hsmooth hu).differentiableAt one_ne_zero).hasFDerivAt.comp_hasFDerivWithinAt w
      hw.2.hasFDerivWithinAt).fderivWithin
        (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w hw.1)).symm

/-- Far in the end the field and its derivative are bounded. -/
theorem HasFrameLimits.exists_bound (h : HasFrameLimits l g) :
    ∃ M, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖g (s, t)‖ ≤ M ∧ ‖fderivWithin ℝ g strip (s, t)‖ ≤ M := by
  refine isCompact_Icc.induction_on (p := fun S => ∃ M, ∀ᶠ t in l, ∀ s ∈ S,
    ‖g (s, t)‖ ≤ M ∧ ‖fderivWithin ℝ g strip (s, t)‖ ≤ M) ⟨0, by simp⟩
    (fun S S' hS ⟨M, hM⟩ => ⟨M, hM.mono fun t ht s hs => ht s (hS hs)⟩)
    (fun S S' ⟨M, hM⟩ ⟨M', hM'⟩ => ⟨max M M', (hM.and hM').mono fun t ht s hs => ?_⟩)
    fun s hs => ?_
  · rcases hs with hs | hs
    · exact ⟨(ht.1 s hs).1.trans (le_max_left _ _), (ht.1 s hs).2.trans (le_max_left _ _)⟩
    · exact ⟨(ht.2 s hs).1.trans (le_max_right _ _), (ht.2 s hs).2.trans (le_max_right _ _)⟩
  · obtain ⟨z, -, hg⟩ := h.value s hs
    obtain ⟨z', hg'⟩ := h.deriv s hs
    set M := max (‖z‖ + 1) (‖z'‖ + 1)
    have hev : ∀ᶠ w in (𝓝[Icc (0 : ℝ) 1] s) ×ˢ l,
        ‖g w‖ ≤ M ∧ ‖fderivWithin ℝ g strip w‖ ≤ M :=
      ((hg.norm.eventually_lt_const (lt_add_one _)).and
        ((continuous_norm.tendsto z').comp hg' |>.eventually_lt_const (lt_add_one _))).mono
          fun w hw =>
          ⟨hw.1.le.trans (le_max_left _ _), hw.2.le.trans (le_max_right _ _)⟩
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hev
    exact ⟨{a | P a}, hP, M, hQ.mono fun t ht a ha => hPQ ha ht⟩

/-- A smooth field bounded with its derivative in the ends is bounded with its scaled
derivative. -/
theorem exists_scaled_bound_of_frameLimits {C : Finset ℝ} {F : ℝ × ℝ → RealLinearMaps d}
    (hF : ContDiffOn ℝ ∞ F (puncturedStrip C)) (htop : HasFrameLimits atTop F)
    (hbot : HasFrameLimits atBot F)
    (hcor : ∀ c ∈ C, HasFrameLimits atBot fun w => F (holoMap (cornerInv c) w)) :
    ∃ B, ∀ x ∈ openStrip, ‖F x‖ ≤ B ∧ scale C x * ‖fderiv ℝ F x‖ ≤ B := by
  obtain ⟨Mt, ht⟩ := htop.exists_bound
  obtain ⟨Mb, hb⟩ := hbot.exists_bound
  choose Mc hc using fun c : C => (hcor c c.2).exists_bound
  obtain ⟨Tt, hTt⟩ := eventually_atTop.1 ht
  obtain ⟨Tb, hTb⟩ := eventually_atBot.1 hb
  choose Tc hTc using fun c : C => eventually_atBot.1 (hc c)
  set A : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc Tb Tt) ∩
    {x | ∀ c : C, Real.exp (2 * π * Tc c) ≤ cornerSize (c : ℝ) (Complex.equivRealProdCLM.symm x)}
    with hA
  have hAc : IsCompact A := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun c => isClosed_le continuous_const (contDiff_cornerSize _).continuous
  have hAs : A ⊆ puncturedStrip C := fun x hx =>
    ⟨⟨hx.1.1, trivial⟩, fun c hc => ((Real.exp_pos _).trans_le (hx.2 ⟨c, hc⟩)).ne'⟩
  obtain ⟨N₁, hN₁⟩ := hAc.exists_bound_of_continuousOn (hF.continuousOn.mono hAs)
  obtain ⟨N₂, hN₂⟩ := hAc.exists_bound_of_continuousOn
    ((hF.continuousOn_fderivWithin (uniqueDiffOn_puncturedStrip C) (by simp)).mono hAs)
  refine ⟨max (max N₁ N₂) (max (max Mt Mb) (2 * ∑ c, |Mc c|)), fun x hx => ?_⟩
  have hxi : x ∈ interior strip := interior_strip_eq_openStrip ▸ hx
  have hxp : puncturedStrip C ∈ 𝓝 x :=
    mem_of_superset (isOpen_interior.mem_nhds hxi) interior_strip_subset
  have hxs : x.1 ∈ Icc (0 : ℝ) 1 := (interior_subset hxi).1
  have hfd : fderivWithin ℝ F strip x = fderiv ℝ F x :=
    fderivWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hxi) interior_subset)
  obtain ⟨hs0, hs1, -⟩ := scale_spec C x
  have hmain : ∀ {M : ℝ}, ‖F x‖ ≤ M → ‖fderivWithin ℝ F strip x‖ ≤ M →
      ‖F x‖ ≤ M ∧ scale C x * ‖fderiv ℝ F x‖ ≤ M := fun h₁ h₂ =>
    ⟨h₁, (mul_le_of_le_one_left (norm_nonneg (fderiv ℝ F x)) hs1).trans (hfd ▸ h₂)⟩
  by_cases hxA : x ∈ A
  · refine ⟨(hN₁ x hxA).trans (le_max_of_le_left (le_max_left _ _)), ?_⟩
    rw [← fderivWithin_of_mem_nhds hxp]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans
      ((hN₂ x hxA).trans (le_max_of_le_left (le_max_right _ _)))
  rcases lt_or_ge Tt x.2 with hgt | hle
  · obtain ⟨h₁, h₂⟩ := hmain (hTt x.2 hgt.le x.1 hxs).1 (hTt x.2 hgt.le x.1 hxs).2
    exact ⟨h₁.trans (le_max_of_le_right (le_max_of_le_left (le_max_left _ _))),
      h₂.trans (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))⟩
  rcases lt_or_ge x.2 Tb with hlt | hge
  · obtain ⟨h₁, h₂⟩ := hmain (hTb x.2 hlt.le x.1 hxs).1 (hTb x.2 hlt.le x.1 hxs).2
    exact ⟨h₁.trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))),
      h₂.trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))⟩
  obtain ⟨c, hsmall⟩ : ∃ c : C,
      cornerSize (c : ℝ) (Complex.equivRealProdCLM.symm x) < Real.exp (2 * π * Tc c) := by
    by_contra! hno
    exact hxA ⟨⟨hxs, hge, hle⟩, hno⟩
  set y := holoMap (cornerMap (c : ℝ)) x with hy_def
  have hy : y ∈ interior strip := mem_interior_strip_iff.2 (by
    simp only [hy_def, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact mapsTo_cornerMap (mem_interior_strip_iff.1 hxi))
  have hyT : y.2 ≤ Tc c := by
    rw [← exp_holoMap_cornerMap hxi] at hsmall
    exact le_of_mul_le_mul_left (Real.exp_lt_exp.1 hsmall).le Real.two_pi_pos
  have hback : holoMap (cornerInv (c : ℝ)) y = x := holoMap_cornerInv_cornerMap hxi
  obtain ⟨h₁, h₂⟩ := hTc c y.2 hyT y.1 (interior_subset hy).1
  have hM : |Mc c| ≤ ∑ c, |Mc c| :=
    Finset.single_le_sum (fun c _ => abs_nonneg (Mc c)) (Finset.mem_univ c)
  set H := fun w => F (holoMap (cornerInv (c : ℝ)) w)
  have hFd : DifferentiableAt ℝ F x := (hF.contDiffAt hxp).differentiableAt (by simp)
  have hHd : DifferentiableAt ℝ H y := DifferentiableAt.comp (g := F) y (hback.symm ▸ hFd)
    (hasFDerivAt_holoMap (hasDerivAt_cornerInv (mem_interior_strip_iff.1 hy))).differentiableAt
  have hev : F =ᶠ[𝓝 x] H ∘ holoMap (cornerMap (c : ℝ)) := by
    filter_upwards [isOpen_interior.mem_nhds hxi] with z hz
    exact congrArg F (holoMap_cornerInv_cornerMap hz).symm
  have hDF := (hHd.hasFDerivAt.comp x (hasFDerivAt_holoMap
    (hasDerivAt_cornerMap (c := (c : ℝ)) (mem_interior_strip_iff.1 hxi)))).congr_of_eventuallyEq hev
  refine ⟨?_, ?_⟩
  · rw [← hback]
    exact h₁.trans (le_max_of_le_right (le_max_of_le_right
      (by linarith [le_abs_self (Mc c), abs_nonneg (Mc c)])))
  · rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset)]
      at h₂
    rw [hDF.fderiv]
    calc scale C x *
          ‖(fderiv ℝ H y).comp (planeMul (cornerDeriv c (Complex.equivRealProdCLM.symm x)))‖
        ≤ scale C x * (|Mc c| * (2 * ‖cornerDeriv c (Complex.equivRealProdCLM.symm x)‖)) :=
          mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (h₂.trans (le_abs_self _)) (norm_planeMul_le _) (norm_nonneg _)
              (abs_nonneg _))) hs0.le
      _ = 2 * |Mc c| * (scale C x * ‖cornerDeriv c (Complex.equivRealProdCLM.symm x)‖) := by ring
      _ ≤ 2 * |Mc c| * 1 := mul_le_mul_of_nonneg_left
          (scale_mul_norm_cornerDeriv_le c.2 x) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact le_max_of_le_right (le_max_of_le_right (by linarith))

/-- **A frame and its inverse are changes of frame of sections.** -/
theorem isScaledGauge_of_frameLimits {C : Finset ℝ} {G : ℝ × ℝ → RealLinearMaps d}
    (hG : ContDiffOn ℝ ∞ G (puncturedStrip C)) (hu : ∀ x ∈ puncturedStrip C, IsUnit (G x))
    (hedge : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 →
      ∀ v, G x v ∈ realVectors d ↔ v ∈ realVectors d)
    (htop : HasFrameLimits atTop G) (hbot : HasFrameLimits atBot G)
    (hcor : ∀ c ∈ C, HasFrameLimits atBot fun w => G (holoMap (cornerInv c) w)) :
    IsScaledGauge C G ∧ IsScaledGauge C fun x => Ring.inverse (G x) := by
  have hG' := IndexBridge.contDiffOn_ringInverse hG hu
  refine ⟨⟨hG, exists_scaled_bound_of_frameLimits hG htop hbot hcor,
      fun x hx he v hv => (hedge x hx he v).2 hv⟩,
    ⟨hG', exists_scaled_bound_of_frameLimits hG' htop.inverse hbot.inverse
      (fun c hc => (hcor c hc).inverse), fun x hx he v hv => ?_⟩⟩
  refine (hedge x hx he _).1 ?_
  have h := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu x hx)) v
  rw [mul_apply_eq_comp] at h
  rwa [h]

end FloerAnalysis.Punctured
