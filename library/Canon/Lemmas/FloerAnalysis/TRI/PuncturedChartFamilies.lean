/-
The families and terms of the charts of a framed strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrames
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedMultiplier
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedPieces
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedWindow
import Canon.Lemmas.FloerAnalysis.TRI.RectangleStrip
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFrame

/-!
# The charts of a framed strip

Cut off near the punctures a framed strip gives a tamed family on the strip that tends with its
derivative to the static families at the two ends.  In the coordinate at a puncture, with heights
folded below zero, it gives one that tends to the static family of that end downwards and is `i`
far up, and the term of order zero tends to `i ψ` resp. `i χ`.

## Main results

* `FloerAnalysis.Punctured.cornerPoint_mem`: the folded coordinate stays in the punctured strip.
* `FloerAnalysis.Punctured.IsFramedStrip.mainFamily_props`,
  `FloerAnalysis.Punctured.IsFramedStrip.cornerFamily_props`: the two families.
* `FloerAnalysis.Punctured.IsFramedStrip.mainTerm_props`,
  `FloerAnalysis.Punctured.IsFramedStrip.cornerTerm_props`: the two terms.
-/

open Complex Set Filter HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

open Gauge TR

variable {d : ℕ} {C : Finset ℝ} {c : ℝ}

/-- The derivative of the coordinate at a puncture is that at the origin, moved. -/
theorem cornerDeriv_add (c : ℝ) (x : ℝ × ℝ) :
    cornerDeriv c (equivRealProdCLM.symm (x + (0, c))) =
      cornerDeriv 0 (equivRealProdCLM.symm x) := by
  have e : (π : ℂ) * I * ((x.1 : ℂ) + ((x.2 : ℂ) + c) * I - c * I) =
      π * I * (x.1 + x.2 * I) := by ring
  simp [cornerDeriv, cornerExp, equivRealProdCLM_symm_apply, e]

/-- The coordinate at a puncture below height zero: smooth, undone by the coordinate, with the
derivative inverse to that of the coordinate, and it keeps the strip and its edges. -/
theorem cornerInv_below (c : ℝ) {w : ℝ × ℝ} (hs : w.1 ∈ Icc (0 : ℝ) 1) (ht : w.2 < 0) :
    (holoMap (cornerInv c) w).1 ∈ Icc (0 : ℝ) 1 ∧
      holoMap (cornerMap c) (holoMap (cornerInv c) w) = w ∧
      cornerSize c (equivRealProdCLM.symm (holoMap (cornerInv c) w)) = Real.exp (2 * π * w.2) ∧
      (w.1 = 0 ∨ w.1 = 1 → (holoMap (cornerInv c) w).1 = 0 ∨ (holoMap (cornerInv c) w).1 = 1) ∧
      ContDiffAt ℝ ∞ (holoMap (cornerInv c)) w ∧
      HasFDerivAt (holoMap (cornerInv c))
        (planeMul (cornerDeriv c (equivRealProdCLM.symm (holoMap (cornerInv c) w)))⁻¹) w := by
  have hre : (equivRealProdCLM.symm w).re = w.1 := by simp [equivRealProdCLM_symm_apply]
  have him : (equivRealProdCLM.symm w).im = w.2 := by simp [equivRealProdCLM_symm_apply]
  have hne : cexp (-(π * I * equivRealProdCLM.symm w)) ≠ 1 := fun h => by
    have h1 := congrArg (fun z : ℂ => ‖z‖) h
    rw [norm_cexp_neg, norm_one, Real.exp_eq_one_iff] at h1
    nlinarith [Real.pi_pos]
  obtain ⟨h₁, h₂⟩ := cornerMap_cornerInv_closed (c := c)
    (w := equivRealProdCLM.symm w) (by rw [hre]; exact hs) hne
  obtain ⟨h₃, h₄⟩ := re_cornerInv (c := c) (w := equivRealProdCLM.symm w) (by rw [hre]; exact hs)
  have e : ∀ z, (holoMap (cornerInv c) z).1 = (cornerInv c (equivRealProdCLM.symm z)).re :=
    fun z => by simp [holoMap, equivRealProdCLM_apply]
  refine ⟨by rw [e]; exact h₃, ?_, ?_, fun he => by rw [e]; exact h₄ (by rwa [hre]), ?_, ?_⟩
  · simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, h₁,
      ContinuousLinearEquiv.apply_symm_apply]
  · rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, h₂, him]
  all_goals rw [show holoMap (cornerInv c) = fun z => holoMap (cornerInv 0) z + (0, c) from
    funext (holoMap_cornerInv_eq c)]
  · exact (cornerInv_point hs ht).2.2.add contDiffAt_const
  · simp only [cornerDeriv_add]
    exact (hasFDerivAt_cornerInv_point ht).add_const _

/-- Where the modulus is below `1/12` the coordinate gives points of the punctured strip. -/
theorem cornerInv_mem_puncturedStrip (hC : IsSpaced C) (hc : c ∈ C) {w : ℝ × ℝ}
    (hs : w.1 ∈ Icc (0 : ℝ) 1)
    (he : Real.exp (2 * π * w.2) < 1 / 12) : holoMap (cornerInv c) w ∈ puncturedStrip C :=
  (holoMap_cornerInv_mem hC hc ⟨hs, trivial⟩ he).2

/-- Away from the punctures the coordinate at one is smooth up to the edges. -/
theorem contDiffOn_cornerMap (hc : c ∈ C) :
    ContDiffOn ℝ ∞ (holoMap (cornerMap c)) (puncturedStrip C) := by
  refine (contDiffOn_cornerCoord.comp (contDiff_id.add contDiff_const).contDiffOn
    (f := fun p : ℝ × ℝ => p + (0, -c)) fun p hp => ?_).congr fun p _ => (cornerCoordAt_eq c p).symm
  refine ⟨⟨by simpa using hp.1.1, trivial⟩, fun e => hp.2 c hc ?_⟩
  rw [mem_singleton_iff, Prod.ext_iff] at e
  obtain ⟨e1, e2⟩ := e
  simp only [Prod.fst_add, Prod.snd_add, add_zero, Prod.fst_zero, Prod.snd_zero] at e1 e2
  have hp2 : p.2 = c := by linarith
  simp [cornerSize, cornerExp, equivRealProdCLM_symm_apply, e1, hp2]

/-- The folded height is smooth, negative enough, and the height itself deep down. -/
theorem foldHeight_props :
    ContDiff ℝ ∞ foldHeight ∧
      (∀ w, Real.exp (2 * π * foldHeight w) < 1 / 12 ∧ foldHeight w < 0) ∧
      ∀ w, Real.exp (2 * π * w.2) ≤ 81 / 1000 → foldHeight w = w.2 := by
  have hcut : ContDiff ℝ ∞ (endCut (profile (81 / 1000) (41 / 500))) :=
    contDiff_endCut (contDiff_profile _ _)
  have key : ∀ w, Real.exp (2 * π * foldHeight w) < 1 / 12 := fun w => by
    obtain ⟨h0, h1⟩ := profile_mem_Icc (81 / 1000) (41 / 500) (Real.exp (2 * π * w.2))
    rw [foldHeight]
    set e := endCut (profile (81 / 1000) (41 / 500)) w with he
    replace h0 : 0 ≤ e := h0
    replace h1 : e ≤ 1 := h1
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]
      have h2 : 12 < Real.exp (2 * π) := by
        nlinarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * π by positivity),
          Real.pi_gt_three]
      have h3 : Real.exp (2 * π * (0 * w.2 - (1 - 0))) * Real.exp (2 * π) = 1 := by
        rw [← Real.exp_add]; norm_num
      refine lt_of_not_ge fun hge => ?_
      have h4 := mul_le_mul_of_nonneg_right hge (Real.exp_pos (2 * π)).le
      rw [h3] at h4
      linarith
    · have hw : Real.exp (2 * π * w.2) < 41 / 500 := not_le.1 fun hge => h.ne'
        (show e = 0 from profile_of_ge (by norm_num) hge)
      rcases le_total w.2 (-1) with hw1 | hw1
      · refine lt_of_le_of_lt ?_ (show Real.exp (2 * π * (-1)) < 1 / 12 from ?_)
        · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by
            nlinarith [mul_le_mul_of_nonneg_left hw1 h.le]) (by positivity))
        · have h2 : Real.exp (2 * π * (-1)) * Real.exp (2 * π) = 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * π by positivity),
            Real.pi_gt_three, Real.exp_pos (2 * π * (-1))]
      · refine lt_of_le_of_lt ?_ (hw.trans (by norm_num))
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by
          nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ w.2 + 1 by linarith)])
          (by positivity))
  refine ⟨(hcut.mul contDiff_snd).sub (contDiff_const.sub hcut), fun w => ⟨key w, ?_⟩,
    fun w hw => ?_⟩
  · have h1 := (key w).trans (by norm_num : (1 / 12 : ℝ) < 1)
    rw [Real.exp_lt_one_iff] at h1
    nlinarith [Real.pi_pos]
  · simp [foldHeight, endCut, profile_of_le (show (81 / 1000 : ℝ) < 41 / 500 by norm_num) hw]

/-- **The folded coordinate at a puncture** stays in the punctured strip, keeps the edges, is
smooth, and is the coordinate itself deep down. -/
theorem cornerPoint_mem (hC : IsSpaced C) (hc : c ∈ C) {w : ℝ × ℝ} (hs : w.1 ∈ Icc (0 : ℝ) 1) :
    cornerPoint c w ∈ puncturedStrip C ∧
      (w.1 = 0 ∨ w.1 = 1 → (cornerPoint c w).1 = 0 ∨ (cornerPoint c w).1 = 1) ∧
      ContDiffAt ℝ ∞ (cornerPoint c) w ∧
      (Real.exp (2 * π * w.2) ≤ 81 / 1000 → cornerPoint c w = holoMap (cornerInv c) w) := by
  obtain ⟨hf, hlt, heq⟩ := foldHeight_props
  obtain ⟨-, -, -, he, hd, -⟩ := cornerInv_below c (w := (w.1, foldHeight w)) hs (hlt w).2
  refine ⟨cornerInv_mem_puncturedStrip hC hc hs (hlt w).1, he,
    ContDiffAt.comp (g := holoMap (cornerInv c)) (f := fun z : ℝ × ℝ => (z.1, foldHeight z)) w hd
      (contDiff_fst.prodMk hf).contDiffAt, fun h => ?_⟩
  rw [cornerPoint, heq w h]

/-- Far along the strip there are no punctures, and the main cutoff is one. -/
theorem exists_far (C : Finset ℝ) :
    ∃ R, ∀ x : ℝ × ℝ, x.1 ∈ Icc (0 : ℝ) 1 → R < |x.2| →
      x ∈ puncturedStrip C ∧ mainCut core₀ C x = 1 := by
  obtain ⟨R, -, hR⟩ := exists_heightBound C
  refine ⟨R, fun x hs hx => ?_⟩
  have hbig : ∀ c ∈ C, (1 / 4 : ℝ) ≤ cornerSize c (equivRealProdCLM.symm x) := fun c hc =>
    not_lt.1 fun h => hx.not_ge (abs_le_of_cornerSize_lt (hR c hc) h)
  exact ⟨⟨⟨hs, trivial⟩, fun c hc => ne_of_gt (by linarith [hbig c hc])⟩,
    mainCut_core₀ fun c hc => le_trans (by norm_num) (hbig c hc)⟩

/-- Deep in an end the abscissa is in `[0, 1]` and the height is as extreme as wanted. -/
theorem eventually_end {τ s : ℝ} {l : Filter ℝ} {U : Set ℝ} (hU : U ∈ l) :
    ∀ᶠ q : ℝ × ℝ × ℝ in endFilter τ s l,
      q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.2 ∈ U := by
  filter_upwards [eventually_mem_endFilter τ s l,
    (Filter.Eventually.prod_inr (p := (· ∈ U)) hU (𝓝[Icc (0 : ℝ) 1] s)).prod_inr
      (𝓝[Icc (0 : ℝ) 1] τ)] with q h1 h2
  exact ⟨h1.1, h1.2.1, h2⟩

/-- Two maps equal near the end have the same limits there, also of their derivatives. -/
theorem tendsto_end_congr {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F F' : ℝ × ℝ × ℝ → W} {τ s : ℝ} {l : Filter ℝ} {U : Set ℝ} (hU : IsOpen U) (hUl : U ∈ l)
    (h : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ U, F' q = F q) :
    F' =ᶠ[endFilter τ s l] F ∧
      fderivWithin ℝ F' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) =ᶠ[endFilter τ s l]
        fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := by
  refine ⟨(eventually_end hUl).mono fun q hq => h q hq, (eventually_end hUl).mono fun q hq => ?_⟩
  refine Filter.EventuallyEq.fderivWithin_eq ?_ (h q hq)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((hU.preimage (continuous_snd.comp continuous_snd)).mem_nhds hq.2.2)] with y hy hy'
  exact h y ⟨hy.1, hy.2.1, hy'⟩

/-- The structure `i` as a static family. -/
theorem mulI_family_props (d : ℕ) {C : Finset ℝ}
    {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φp φm : Fin d → ℝ} {ψ : C → Fin d → ℝ}
    (hK : IsFramedStrip C K B φp φm ψ) :
    ∃ b : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, (∀ v, v ≠ 0 → 0 < b v (mulI d v)) ∧
      ∀ x y : Fin d → ℂ, (∀ k, (x k).im = 0) → (∀ k, (y k).im = 0) → b x y = 0 := by
  obtain ⟨R, hR⟩ := exists_far C
  obtain ⟨b, hb, hb'⟩ := hK.tamed 0 (left_mem_Icc.2 zero_le_one) ((0 : ℝ), |R| + 1)
    (hR _ (left_mem_Icc.2 zero_le_one) (by
      simp only; rw [abs_of_nonneg (by positivity)]; linarith [le_abs_self R])).1
  exact ⟨b, fun v hv => (hb v hv).1, hb' (Or.inl rfl)⟩

variable {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φp φm : Fin d → ℝ} {ψ : C → Fin d → ℝ}

/-- The static family `i` is tamed. -/
theorem IsFramedStrip.isTamedFamily_mulI (hK : IsFramedStrip C K B φp φm ψ) :
    IsTamedFamily fun _ : ℝ × ℝ × ℝ => mulI d := by
  obtain ⟨b, hb, hb'⟩ := mulI_family_props d hK
  exact ⟨fun _ _ _ _ _ v => by simp [smul_smul], fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => ⟨b, fun v hv => ⟨hb v hv, hb v hv⟩, fun _ => hb'⟩⟩

/-- The cutoff away from the punctures takes values in the unit interval. -/
theorem mainCut_mem (hC : IsSpaced C) (x : ℝ × ℝ) : mainCut core₀ C x ∈ Icc (0 : ℝ) 1 := by
  have hP : ∀ c x, punctureCut core₀ c x ∈ Icc (0 : ℝ) 1 := fun c x => profile_mem_Icc _ _ _
  by_cases h : ∃ c ∈ C, cornerSize c (equivRealProdCLM.symm x) < 1 / 12
  · obtain ⟨c, hc, hlt⟩ := h
    rw [mainCut, hC.sum_punctureCut (P := core₀) (b := 1 / 256) (by norm_num)
      (fun y hy => profile_of_ge (by norm_num) hy) hc hlt]
    exact ⟨sub_nonneg.2 (hP c x).2, sub_le_self _ (hP c x).1⟩
  · push Not at h
    rw [mainCut_core₀ fun c hc => le_trans (by norm_num) (h c hc)]
    exact ⟨zero_le_one, le_rfl⟩

/-- The cutoff at the top of a corner chart takes values in the unit interval. -/
theorem endCut_keep_mem (w : ℝ × ℝ) : endCut keep w ∈ Icc (0 : ℝ) 1 :=
  profile_mem_Icc _ _ _

/-- The cutoff of a corner chart is one deep down and zero above height zero. -/
theorem endCut_keep_eq (w : ℝ × ℝ) :
    (Real.exp (2 * π * w.2) ≤ 5 / 64 → endCut keep w = 1) ∧ (0 ≤ w.2 → endCut keep w = 0) :=
  ⟨fun h => profile_of_le (by norm_num) h, fun h => profile_of_ge (by norm_num)
    (le_trans (by norm_num) (Real.one_le_exp (by positivity)))⟩

/-- A height below which the modulus is small. -/
theorem exists_depth {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ t < R, Real.exp (2 * π * t) ≤ ε := by
  refine ⟨Real.log ε / (2 * π), fun t ht => ?_⟩
  rw [lt_div_iff₀ (by positivity)] at ht
  exact (Real.exp_le_exp.2 (by linarith)).trans (Real.exp_log hε).le

/-- The term of the strip chart is continuous up to the edges. -/
theorem continuousOn_mainTerm (hC : IsSpaced C) (hB : ContinuousOn B (puncturedStrip C)) :
    ContinuousOn (mainTerm C B) (Icc (0 : ℝ) 1 ×ˢ univ) := fun x hx => by
  have hcut : Continuous (mainCut core₀ C) :=
    (contDiff_mainCut (contDiff_profile _ _) C).continuous
  by_cases hp : x ∈ puncturedStrip C
  · have hO : IsOpen {y : ℝ × ℝ | ∀ c ∈ C, cornerSize c (equivRealProdCLM.symm y) ≠ 0} := by
      simp only [ofPred_forall]
      exact isOpen_biInter_finset fun c _ => isOpen_ne_fun (contDiff_cornerSize c).continuous
        continuous_const
    refine (continuousWithinAt_inter (hO.mem_nhds hp.2)).1 ?_
    exact ((hcut.continuousOn.smul hB) x hp).mono fun y hy => ⟨hy.1, hy.2⟩
  · obtain ⟨c, hc, h0⟩ : ∃ c ∈ C, cornerSize c (equivRealProdCLM.symm x) = 0 := by
      by_contra h
      push Not at h
      exact hp ⟨hx, h⟩
    refine (continuousWithinAt_const (b := 0)).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [nhdsWithin_le_nhds (mainCut_eventually_eq_zero hC (a := 1 / 512)
      (b := 1 / 256) (by norm_num) (by norm_num) hc (h0.trans_lt (by norm_num)))] with y hy
    show mainCut core₀ C y • B y = 0
    rw [show mainCut core₀ C y = 0 from hy]
    exact zero_smul ℝ (B y)


/-- The term of a corner chart is continuous up to the edges. -/
theorem continuousOn_cornerTerm (hC : IsSpaced C) (hc : c ∈ C)
    (hK1' : ContinuousOn (fun x => K (1, x)) (puncturedStrip C))
    (hB : ContinuousOn B (puncturedStrip C)) (χ : Fin d → ℝ) :
    ContinuousOn (cornerTerm c K B χ) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hcut : Continuous (endCut keep) := (contDiff_endCut (contDiff_profile _ _)).continuous
  refine (hcut.continuousOn.smul ?_).add
    ((continuousOn_const.sub hcut.continuousOn).smul continuousOn_const)
  have hp : ContinuousOn (cornerPoint c) (Icc (0 : ℝ) 1 ×ˢ univ) := fun w hw =>
    (cornerPoint_mem hC hc hw.1).2.2.1.continuousAt.continuousWithinAt
  have hmem : MapsTo (cornerPoint c) (Icc (0 : ℝ) 1 ×ˢ univ) (puncturedStrip C) := fun w hw =>
    (cornerPoint_mem hC hc hw.1).1
  have hK1 : ContinuousOn (fun w => K (1, cornerPoint c w)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hK1'.comp hp hmem
  have hk : ContinuousOn
      (fun w => (cornerDeriv c (equivRealProdCLM.symm (cornerPoint c w)))⁻¹)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have hE : ContinuousOn (fun x : ℝ × ℝ => cornerExp c (equivRealProdCLM.symm x)) univ := by
      simp only [cornerExp]; fun_prop
    have hne : ∀ x ∈ puncturedStrip C, (1 : ℂ) - cornerExp c (equivRealProdCLM.symm x) ≠ 0 :=
      fun x hx h => hx.2 c hc (by simp [cornerSize, ← sub_eq_zero.1 h])
    refine ContinuousOn.comp (g := fun x => (cornerDeriv c (equivRealProdCLM.symm x))⁻¹) ?_ hp
      hmem
    refine ContinuousOn.inv₀ ?_ fun x hx => div_ne_zero (exp_ne_zero _) (hne x hx)
    exact (hE.mono (subset_univ _)).div (continuousOn_const.sub (hE.mono (subset_univ _))) hne
  refine ContinuousOn.clm_comp ?_ (hB.comp hp hmem)
  simp only [cornerFactor]
  exact ((continuous_re.comp_continuousOn hk).smul continuousOn_const).sub
    ((continuous_im.comp_continuousOn hk).smul hK1)

namespace IsFramedStrip

variable (hK : IsFramedStrip C K B φp φm ψ) (hC : IsSpaced C)

include hK hC

/-- **The family of the strip chart.** -/
theorem mainFamily_props :
    IsTamedFamily (mainFamily C K) ∧
      ContDiffOn ℝ ∞ (mainFamily C K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ∃ Jp Jm, IsTurnedEnd atTop φp K B Jp ∧ IsTurnedEnd atBot φm K B Jm ∧
        HasEndLimits (mainFamily C K) Jp Jm ∧
        HasEndLimits (fderivWithin ℝ (mainFamily C K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
          (fun a => fderivWithin ℝ (fun q => Jp (q.1, q.2.1))
            (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
          (fun a => fderivWithin ℝ (fun q => Jm (q.1, q.2.1))
            (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)) := by
  have hcut : ContDiff ℝ ∞ (mainCut core₀ C) := contDiff_mainCut (contDiff_profile _ _) C
  have hm : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → ∀ x, τ * mainCut core₀ C x ∈ Icc (0 : ℝ) 1 :=
    fun hτ x => ⟨mul_nonneg hτ.1 (mainCut_mem hC x).1,
      mul_le_one₀ hτ.2 (mainCut_mem hC x).1 (mainCut_mem hC x).2⟩
  have hnot : ∀ x ∈ strip, x ∉ puncturedStrip C → ∀ᶠ y in 𝓝 x, mainCut core₀ C y = 0 :=
    fun x hx hn => by
      obtain ⟨c, hc, h0⟩ : ∃ c ∈ C, cornerSize c (equivRealProdCLM.symm x) = 0 := by
        by_contra h
        push Not at h
        exact hn ⟨hx, h⟩
      exact mainCut_eventually_eq_zero hC (a := 1 / 512) (b := 1 / 256) (by norm_num) (by norm_num)
        hc (h0.trans_lt (by norm_num))
  have hsm : ContDiffOn ℝ ∞ (mainFamily C K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro q hq
    by_cases hp : q.2 ∈ puncturedStrip C
    · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1 * mainCut core₀ C q.2, q.2) :=
        (contDiff_fst.mul (hcut.comp contDiff_snd)).prodMk contDiff_snd
      have hO : IsOpen {y : ℝ × ℝ × ℝ | ∀ c ∈ C, cornerSize c (equivRealProdCLM.symm y.2) ≠ 0} := by
        simp only [ofPred_forall]
        exact isOpen_biInter_finset fun c _ => isOpen_ne_fun
          ((contDiff_cornerSize c).continuous.comp continuous_snd) continuous_const
      refine (contDiffWithinAt_inter (hO.mem_nhds hp.2)).1 ?_
      exact (hK.contDiffOn.comp h1.contDiffOn fun y hy =>
        ⟨hm hy.1.1 _, ⟨⟨hy.1.2.1, trivial⟩, hy.2⟩⟩) q ⟨hq, hp.2⟩
    · have he := hnot q.2 ⟨hq.2.1, trivial⟩ hp
      refine (contDiffWithinAt_const (c := mulI d)).congr_of_eventuallyEq_of_mem ?_ hq
      filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.eventually he)] with y hy
      rw [mainFamily, hy, mul_zero, hK.start]
  refine ⟨⟨fun τ hτ s hs t v => ?_, fun s _ t v => ?_, fun τ hτ s hs t => ?_⟩, hsm, ?_⟩
  · by_cases hp : (s, t) ∈ puncturedStrip C
    · exact hK.sq _ (hm hτ _) _ hp v
    · simp [mainFamily, (hnot _ ⟨hs, trivial⟩ hp).self_of_nhds, hK.start, smul_smul]
  · simp [mainFamily, hK.start]
  · by_cases hp : (s, t) ∈ puncturedStrip C
    · exact hK.tamed _ (hm hτ _) _ hp
    · obtain ⟨b, hb, hb'⟩ := mulI_family_props d hK
      refine ⟨b, fun v hv => ⟨hb v hv, ?_⟩, fun _ => hb'⟩
      simpa [mainFamily, (hnot _ ⟨hs, trivial⟩ hp).self_of_nhds, hK.start] using hb v hv
  obtain ⟨Jp, hJp⟩ := hK.top
  obtain ⟨Jm, hJm⟩ := hK.bot
  obtain ⟨R, hR⟩ := exists_far C
  have heq : ∀ (U : Set ℝ), (∀ t ∈ U, R < |t|) →
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ U, mainFamily C K q = K q := fun U hU q hq => by
    rw [mainFamily, (hR q.2 hq.2.1 (hU _ hq.2.2)).2, mul_one]
  have hp' := heq (Ioi |R|) fun t ht => lt_of_le_of_lt (le_abs_self R)
    (lt_of_lt_of_le (mem_Ioi.1 ht) (le_abs_self t))
  have hm' := heq (Iio (-|R|)) fun t ht => lt_of_le_of_lt (le_abs_self R)
    (lt_of_lt_of_le (by linarith [mem_Iio.1 ht]) (neg_le_abs t))
  refine ⟨Jp, Jm, hJp, hJm, ⟨hsm.continuousOn,
      fun τ hτ s hs => (hJp.tendsto τ hτ s hs).congr'
        (tendsto_end_congr isOpen_Ioi (Ioi_mem_atTop _) hp').1.symm,
      fun τ hτ s hs => (hJm.tendsto τ hτ s hs).congr'
        (tendsto_end_congr isOpen_Iio (Iio_mem_atBot _) hm').1.symm⟩,
    ⟨hsm.continuousOn_fderivWithin uniqueDiffOn_domain (by simp),
      fun τ hτ s hs => (hJp.tendsto_fderiv τ hτ s hs).congr'
        (tendsto_end_congr isOpen_Ioi (Ioi_mem_atTop _) hp').2.symm,
      fun τ hτ s hs => (hJm.tendsto_fderiv τ hτ s hs).congr'
        (tendsto_end_congr isOpen_Iio (Iio_mem_atBot _) hm').2.symm⟩⟩

/-- **The family of a corner chart.** -/
theorem cornerFamily_props (c : C) :
    IsTamedFamily (cornerFamily c K) ∧
      ContDiffOn ℝ ∞ (cornerFamily c K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ∃ Jl, IsTurnedEnd atBot (ψ c) (cornerPull c K) (cornerPullTerm c K B) Jl ∧
        HasEndLimits (cornerFamily c K) (fun _ => mulI d) Jl ∧
        HasEndLimits (fderivWithin ℝ (cornerFamily c K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
          (fun a => fderivWithin ℝ (fun _ => mulI d)
            (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
          (fun a => fderivWithin ℝ (fun q => Jl (q.1, q.2.1))
            (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)) := by
  have hcut : ContDiff ℝ ∞ (endCut keep) := contDiff_endCut (contDiff_profile _ _)
  have hm : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → ∀ w, τ * endCut keep w ∈ Icc (0 : ℝ) 1 :=
    fun hτ w => ⟨mul_nonneg hτ.1 (endCut_keep_mem w).1,
      mul_le_one₀ hτ.2 (endCut_keep_mem w).1 (endCut_keep_mem w).2⟩
  have hsm : ContDiffOn ℝ ∞ (cornerFamily c K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) :=
    hK.contDiffOn.comp (f := fun q : ℝ × ℝ × ℝ => (q.1 * endCut keep q.2, cornerPoint c q.2))
      ((contDiff_fst.mul (hcut.comp contDiff_snd)).contDiffOn.prodMk fun q hq =>
        (ContDiffAt.comp (f := fun q : ℝ × ℝ × ℝ => q.2) q (cornerPoint_mem hC c.2 hq.2.1).2.2.1
          contDiffAt_snd).contDiffWithinAt)
      fun q hq => ⟨hm hq.1 _, (cornerPoint_mem hC c.2 hq.2.1).1⟩
  refine ⟨⟨fun τ hτ s hs t v => hK.sq _ (hm hτ _) _ (cornerPoint_mem hC c.2 hs).1 v,
    fun s _ t v => by simp [cornerFamily, hK.start], fun τ hτ s hs t => ?_⟩, hsm, ?_⟩
  · obtain ⟨b, hb, hb'⟩ := hK.tamed _ (hm hτ (s, t)) _ (cornerPoint_mem hC c.2 (w := (s, t)) hs).1
    exact ⟨b, hb, fun he => hb' ((cornerPoint_mem hC c.2 (w := (s, t)) hs).2.1 he)⟩
  obtain ⟨Jl, hJl⟩ := hK.corner c
  obtain ⟨R, hR⟩ := exists_depth (ε := 5 / 64) (by norm_num)
  have hbot : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Iio R,
      cornerFamily c K q = cornerPull c K q := fun q hq => by
    have h := hR _ hq.2.2
    rw [cornerFamily, (endCut_keep_eq q.2).1 h, mul_one, cornerPull,
      (cornerPoint_mem hC c.2 hq.2.1).2.2.2 (h.trans (by norm_num))]
  have htop : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ),
      cornerFamily c K q = mulI d := fun q hq => by
    rw [cornerFamily, (endCut_keep_eq q.2).2 (le_of_lt hq.2.2), mul_zero, hK.start]
  refine ⟨Jl, hJl, ⟨hsm.continuousOn, fun τ _ s _ => tendsto_const_nhds.congr'
      (tendsto_end_congr isOpen_Ioi (Ioi_mem_atTop _) htop).1.symm,
      fun τ hτ s hs => (hJl.tendsto τ hτ s hs).congr'
        (tendsto_end_congr isOpen_Iio (Iio_mem_atBot _) hbot).1.symm⟩,
    ⟨hsm.continuousOn_fderivWithin uniqueDiffOn_domain (by simp), fun τ _ s _ => ?_,
      fun τ hτ s hs => (hJl.tendsto_fderiv τ hτ s hs).congr'
        (tendsto_end_congr isOpen_Iio (Iio_mem_atBot _) hbot).2.symm⟩⟩
  refine Tendsto.congr' (tendsto_end_congr isOpen_Ioi (Ioi_mem_atTop _) htop).2.symm ?_
  simp only [fderivWithin_fun_const]
  exact tendsto_const_nhds

/-- **The term of the strip chart** is continuous and tends to `i φ` at the two ends. -/
theorem mainTerm_props :
    HasEndLimits (fun q : ℝ × ℝ × ℝ => mainTerm C B q.2)
      (fun _ => CR.diagTerm (fun k _ => φp k) (0, 0))
      (fun _ => CR.diagTerm (fun k _ => φm k) (0, 0)) := by
  obtain ⟨Jp, hJp⟩ := hK.top
  obtain ⟨Jm, hJm⟩ := hK.bot
  have hc := continuousOn_mainTerm hC hK.continuousOn_term
  obtain ⟨R, hR⟩ := exists_far C
  have hfar : ∀ {l : Filter ℝ} {U : Set ℝ}, U ∈ l → (∀ t ∈ U, R < |t|) → ∀ τ s,
      (fun q : ℝ × ℝ × ℝ => B q.2) =ᶠ[endFilter τ s l] fun q => mainTerm C B q.2 :=
    fun hU hUR τ s => (eventually_end hU).mono fun q hq => by
      simp [mainTerm, (hR q.2 hq.2.1 (hUR _ hq.2.2)).2]
  refine ⟨hc.comp continuous_snd.continuousOn fun q hq => hq.2, fun τ _ s hs => ?_,
    fun τ _ s hs => ?_⟩
  · exact ((hJp.tendsto_term s hs).comp tendsto_snd).congr' (hfar (Ioi_mem_atTop |R|)
      (fun t ht => lt_of_le_of_lt (le_abs_self R) (lt_of_lt_of_le ht (le_abs_self t))) τ s)
  · exact ((hJm.tendsto_term s hs).comp tendsto_snd).congr' (hfar (Iio_mem_atBot (-|R|))
      (fun t ht => lt_of_le_of_lt (le_abs_self R)
        (lt_of_lt_of_le (by linarith [mem_Iio.1 ht]) (neg_le_abs t))) τ s)

/-- **The term of a corner chart** is continuous and tends to `i ψ` downwards and `i χ`
upwards. -/
theorem cornerTerm_props (c : C) (χ : Fin d → ℝ) :
    HasEndLimits (fun q : ℝ × ℝ × ℝ => cornerTerm c K B χ q.2)
      (fun _ => CR.diagTerm (fun k _ => χ k) (0, 0))
      (fun _ => CR.diagTerm (fun k _ => ψ c k) (0, 0)) := by
  obtain ⟨Jl, hJl⟩ := hK.corner c
  obtain ⟨R, hR⟩ := exists_depth (ε := 5 / 64) (by norm_num)
  have hK1 : ContinuousOn (fun x => K (1, x)) (puncturedStrip C) :=
    hK.contDiffOn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx => ⟨right_mem_Icc.2 zero_le_one, hx⟩
  refine ⟨(continuousOn_cornerTerm hC c.2 hK1 hK.continuousOn_term χ).comp
    continuous_snd.continuousOn fun q hq => hq.2, fun τ _ s _ => ?_, fun τ _ s hs => ?_⟩
  · refine tendsto_const_nhds.congr' ((eventually_end (Ioi_mem_atTop 0)).mono fun q hq => ?_)
    show _ = cornerTerm c K B χ q.2
    rw [cornerTerm, (endCut_keep_eq q.2).2 (le_of_lt hq.2.2), sub_zero]
    ext v : 1
    simp
  · refine ((hJl.tendsto_term s hs).comp tendsto_snd).congr'
      ((eventually_end (Iio_mem_atBot R)).mono fun q hq => ?_)
    have h := hR _ hq.2.2
    show _ = cornerTerm c K B χ q.2
    simp only [Function.comp_apply]
    rw [cornerTerm, (endCut_keep_eq q.2).1 h, sub_self,
      foldHeight_props.2.2 q.2 (h.trans (by norm_num))]
    ext v : 1
    simp

end IsFramedStrip

end FloerAnalysis.Punctured
