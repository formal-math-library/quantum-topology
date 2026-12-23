/-
Surjectivity of a linearised equation from bounded preimages of test maps.
-/
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing
import Canon.Lemmas.FloerAnalysis.TR.LinearisationOperator
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Surjectivity from bounded preimages

An operator `∂_s + J ∂_t + A` on the sections of the strip with closed range is onto as soon as
every smooth map with compact support in the open strip is its value at a map of class `C¹` up to
the edges that is real on the edges and bounded.  The preimage need not decay: cut off at time
`R` it changes the value by a term of size `1 / R` on a window of length `R`, which tends to zero
in `L^p`.

## Main results

* `FloerAnalysis.surjective_linOperator_of_bounded_preimages`: the criterion.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A cut-off of the time: one for `|t| ≤ R`, zero for `2 R ≤ |t|`, with derivative at most
`C / R`. -/
theorem exists_time_cutoff : ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ t, |t| ≤ R → χ t = 1) ∧ (∀ t, 2 * R ≤ |t| → χ t = 0) ∧ (∀ t, |χ t| ≤ 1) ∧
    ∀ t, |deriv χ t| ≤ C / R := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := (b.contDiff (n := ⊤)).continuous_deriv (by simp) |>.bounded_above_of_compact_support
    b.hasCompactSupport.deriv
  refine ⟨C, fun R hR => ⟨fun t => b (R⁻¹ * t), b.contDiff.comp (contDiff_const.mul contDiff_id),
    fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun t => ?_⟩⟩
  · refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Real.norm_of_nonneg hR.le, Real.norm_eq_abs,
      inv_mul_le_iff₀ hR]
    simpa [b] using ht
  · refine b.zero_of_le_dist ?_
    rw [dist_zero_right, norm_mul, norm_inv, Real.norm_of_nonneg hR.le, Real.norm_eq_abs,
      le_inv_mul_iff₀ hR]
    linarith [show b.rOut = 2 from rfl]
  · rw [abs_of_nonneg b.nonneg]
    exact b.le_one
  · have h : HasDerivAt (fun t => b (R⁻¹ * t)) (deriv b (R⁻¹ * t) * R⁻¹) t :=
      ((b.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
        (by simpa using (hasDerivAt_id t).const_mul R⁻¹)
    rw [h.deriv, abs_mul, abs_inv, abs_of_pos hR, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hC _) (inv_nonneg.2 hR.le)

/-- **Surjectivity from bounded preimages.** The operator `∂_s + J ∂_t + A` is onto `L^p` when
its range is closed and every smooth map with compact support in the open strip is its value at a
bounded map of class `C¹` up to the edges with real values on the edges. -/
theorem surjective_linOperator_of_bounded_preimages (hp : 1 < p) (hp' : p ≠ ⊤)
    {J A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hJ : ContinuousOn J strip) (hA : ContinuousOn A strip)
    {C : ℝ} (hb : ∀ x ∈ strip, ‖J x‖ ≤ C ∧ ‖A x‖ ≤ C)
    (hclosed : IsClosed (Set.range (TR.linOperator J A :
      TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip))))
    (hpre : ∀ f : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ openStrip → ∃ δ : ℝ × ℝ → Fin d → ℂ, ContDiffOn ℝ 1 δ strip ∧
        (∀ t : ℝ, δ (0, t) ∈ CR.realSubspace d ∧ δ (1, t) ∈ CR.realSubspace d) ∧
        (∃ B, ∀ x ∈ strip, ‖δ x‖ ≤ B) ∧
        ∀ x ∈ openStrip,
          fderiv ℝ δ x (1, 0) + J x (fderiv ℝ δ x (0, 1)) + A x (δ x) = f x) :
    Function.Surjective (TR.linOperator J A :
      TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip)) := by
  set T : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
    TR.linOperator J A
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  -- the smooth tests are in the closure of the range
  have hsmooth : ∀ f : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ openStrip → ∀ hf : MemLp f p (volume.restrict strip),
        hf.toLp f ∈ Set.range T := by
    intro f hf hfc hfs hfm
    obtain ⟨δ, hδ, hδr, ⟨B, hB⟩, heq⟩ := hpre f hf hfc hfs
    obtain ⟨C', hχC⟩ := exists_time_cutoff
    obtain ⟨R₀, hR₀⟩ := hfc.isCompact.isBounded.subset_closedBall 0
    choose χ hχs hχ1 hχ0 hχle hχd using hχC
    have happrox : ∀ R, 0 < R → R₀ ≤ R → ∃ ξ : TR.StripSections d p,
        eLpNorm (fun x => T ξ x - f x) p (volume.restrict strip) ≤
          ENNReal.ofReal (|C' * (C * B)| / R) *
            volume (Icc (0 : ℝ) 1 ×ˢ Icc (-(2 * R)) (2 * R)) ^ (1 / p.toReal) := by
      intro R hR hR0
      set g : ℝ × ℝ → Fin d → ℂ := fun x => χ R hR x.2 • δ x with hg
      have hgd : ContDiffOn ℝ 1 g strip :=
        (((hχs R hR).of_le (by simp)).comp contDiff_snd).contDiffOn.smul hδ
      set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(2 * R)) (2 * R) with hKdef
      have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hout : ∀ x ∈ strip, x ∉ K → 2 * R < |x.2| := fun x hx hxK => by
        by_contra hlt
        exact hxK ⟨hx.1, abs_le.1 (not_lt.1 hlt)⟩
      have hzero : ∀ x ∈ strip, x ∉ K → g x = 0 ∧ fderivWithin ℝ g strip x = 0 := by
        intro x hx hxK
        have hev : g =ᶠ[𝓝 x] fun _ => 0 := by
          have hcont : ∀ᶠ y in 𝓝 x, 2 * R < |y.2| :=
            (continuous_snd.abs.continuousAt).eventually (lt_mem_nhds (hout x hx hxK))
          filter_upwards [hcont] with y hy
          simp only [hg, hχ0 R hR y.2 hy.le, zero_smul]
        exact ⟨hev.eq_of_nhds, by
          rw [hev.fderivWithin_eq_of_nhds (𝕜 := ℝ) (s := strip)]; simp⟩
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
        (((hgd.continuousOn.prodMk (hgd.continuousOn_fderivWithin TR.uniqueDiffOn_strip le_rfl))
          : ContinuousOn (fun x => (g x, fderivWithin ℝ g strip x)) strip).mono fun x hx =>
            ⟨hx.1, trivial⟩)
      obtain ⟨ξ, hξ⟩ := TR.exists_section_of_decay (F₀ := fun _ => CR.realSubspace d)
        (F₁ := fun _ => CR.realSubspace d) (p := p) hp' hgd
        (fun t => ⟨Submodule.smul_mem _ _ (hδr t).1, Submodule.smul_mem _ _ (hδr t).2⟩) one_pos
        (K := |M| * Real.exp (2 * R)) fun x hx => by
          by_cases hxK : x ∈ K
          · have h1 : ‖(g x, fderivWithin ℝ g strip x)‖ ≤ M := hM x hxK
            have h2 : |M| ≤ |M| * Real.exp (2 * R) * Real.exp (-1 * |x.2|) := by
              rw [mul_assoc, ← Real.exp_add]
              refine le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp ?_)
              linarith [abs_le.2 (show -(2 * R) ≤ x.2 ∧ x.2 ≤ 2 * R from hxK.2)]
            exact ⟨((norm_fst_le _).trans h1).trans ((le_abs_self M).trans h2),
              ((norm_snd_le _).trans h1).trans ((le_abs_self M).trans h2)⟩
          · rw [(hzero x hx hxK).1, (hzero x hx hxK).2, norm_zero, norm_zero]
            exact ⟨by positivity, by positivity⟩
      refine ⟨ξ, ?_⟩
      have hTae : ∀ᵐ x ∂volume.restrict strip, T ξ x - f x =
          (deriv (χ R hR) x.2) • J x (δ x) := by
        filter_upwards [TR.linOperator_ae_eq (F₀ := fun _ => CR.realSubspace d)
            (F₁ := fun _ => CR.realSubspace d) hJ hA ⟨C, hb⟩ ξ, hξ,
          (le_of_eq (congrArg ae LP.restrict_interior_strip.symm) :
            ae (volume.restrict strip) ≤ _) (ae_restrict_mem isOpen_interior.measurableSet)]
          with x hTx hjx hxi
        rw [show T ξ x = _ from hTx]
        have hx : x ∈ openStrip := by
          have hxi' : x ∈ interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := hxi
          rwa [interior_prod_eq, interior_Icc, interior_univ] at hxi'
        have hnhds : strip ∈ 𝓝 x :=
          mem_of_superset (isOpen_openStrip.mem_nhds hx) fun y hy => ⟨Ioo_subset_Icc_self hy.1, hy.2⟩
        have hd₁ : DifferentiableAt ℝ δ x :=
          (hδ.contDiffAt hnhds).differentiableAt one_ne_zero
        have hd₂ : HasFDerivAt (fun y : ℝ × ℝ => χ R hR y.2)
            ((deriv (χ R hR) x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
          (((hχs R hR).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
            hasFDerivAt_snd)
        have hgx := hd₂.fun_smul hd₁.hasFDerivAt
        have hcl : (CR.jet ξ x) = (g x, fderiv ℝ g x (1, 0), fderiv ℝ g x (0, 1)) := by
          rw [show CR.jet ξ x = _ from hjx, TR.classicalJet, fderivWithin_of_mem_nhds hnhds]
        rw [hcl]
        simp only [hg, hgx.fderiv, _root_.add_apply, _root_.smul_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero,
          mul_one, zero_smul, add_zero, map_add, map_smul]
        have hf' : χ R hR x.2 • f x = f x := by
          by_cases hxf : x ∈ tsupport f
          · have : |x.2| ≤ R := ((Real.norm_eq_abs _).symm.trans_le
              ((norm_snd_le x).trans (mem_closedBall_zero_iff.1 (hR₀ hxf)))).trans hR0
            rw [hχ1 R hR _ this, one_smul]
          · rw [image_eq_zero_of_notMem_tsupport hxf, smul_zero]
        rw [← heq x hx] at hf' ⊢
        simp only [smul_add] at hf'
        linear_combination (norm := module) hf'
      have hle : ∀ᵐ x ∂volume.restrict strip, ‖T ξ x - f x‖ ≤
          ‖K.indicator (fun _ => |C' * (C * B)| / R) x‖ := by
        filter_upwards [hTae, CR.ae_mem_strip] with x hx hxs
        rw [hx, norm_smul, Real.norm_eq_abs]
        by_cases hxK : x ∈ K
        · rw [indicator_of_mem hxK, Real.norm_of_nonneg (by positivity)]
          refine (mul_le_mul (hχd R hR x.2) (((J x).le_opNorm _).trans (mul_le_mul (hb x hxs).1
            (hB x hxs) (norm_nonneg _) ((norm_nonneg _).trans (hb x hxs).1))) (norm_nonneg _)
            ((abs_nonneg _).trans (hχd R hR x.2))).trans ?_
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (le_abs_self _) hR.le
        · have hc : deriv (χ R hR) x.2 = 0 := by
            have hev : χ R hR =ᶠ[𝓝 x.2] fun _ => 0 := by
              filter_upwards [continuous_abs.continuousAt.eventually
                (lt_mem_nhds (hout x hxs hxK))] with t ht
              exact hχ0 R hR t (le_of_lt ht)
            rw [hev.deriv_eq, deriv_const]
          rw [hc, abs_zero, zero_mul]
          exact norm_nonneg _
      refine (eLpNorm_mono_ae hle).trans ?_
      refine (eLpNorm_indicator_const_le _ _).trans ?_
      rw [Real.enorm_of_nonneg (by positivity)]
      gcongr
      exact Measure.restrict_le_self
    refine hclosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    have hq : 1 < p.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp
    have hlim : Tendsto (fun R : ℝ => |C' * (C * B)| / R * (4 * R) ^ (1 / p.toReal)) atTop
        (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (y := 1 - 1 / p.toReal)
        (sub_pos.2 ((div_lt_one (by linarith)).2 hq))).const_mul
        (|C' * (C * B)| * (4 : ℝ) ^ (1 / p.toReal)))
      rw [mul_zero] at h
      refine h.congr' ((eventually_gt_atTop 0).mono fun R hR => ?_)
      rw [neg_sub, Real.rpow_sub hR, Real.rpow_one]
      beta_reduce
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hR.le]
      field_simp
    obtain ⟨R, hRε, hR, hR'⟩ := ((hlim.eventually_lt_const hε).and
      ((eventually_gt_atTop 0).and (eventually_ge_atTop R₀))).exists
    obtain ⟨ξ, hξ⟩ := happrox R hR hR'
    refine ⟨T ξ, mem_range_self _, ?_⟩
    refine lt_of_eq_of_lt (dist_comm _ _) (lt_of_eq_of_lt (Lp.dist_def _ _) ?_)
    refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal ?_ ((le_of_eq (eLpNorm_congr_ae
      ((EventuallyEq.refl _ _).sub hfm.coeFn_toLp))).trans (hξ.trans (le_of_eq ?_)))) hRε
    · positivity
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, one_mul, show 2 * R - -(2 * R) = 4 * R by ring,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  -- a functional that kills the range kills the tests
  have hrange : (T.range : Set (Lp (Fin d → ℂ) p (volume.restrict strip))) = Set.range T :=
    LinearMap.coe_range _
  intro F
  by_contra hF
  obtain ⟨Λ, u, hu, huF⟩ := geometric_hahn_banach_closed_point T.range.convex
    (by rw [hrange]; exact hclosed) (show F ∉ (T.range : Set (Lp (Fin d → ℂ) p (volume.restrict strip))) by rw [hrange]; exact hF)
  have hΛ0 : ∀ v ∈ T.range, Λ v = 0 := fun v hv => by
    by_contra hne
    have h1 := hu _ (T.range.smul_mem (u / Λ v) hv)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
    exact lt_irrefl _ h1
  have hu0 : 0 < u := by simpa using hu 0 T.range.zero_mem
  refine absurd huF (not_lt.2 ?_)
  rw [eq_zero_of_openStrip_tests hp' (Λ := Λ) fun f hfc hfcs hfs hfm => ?_]
  · exact hu0.le
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  set V : ℝ≥0∞ := volume (tsupport f) ^ (1 / p.toReal)
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfcs.isCompact.measure_lt_top.ne
  obtain ⟨g, hg, hgd, hgsupp⟩ := hfc.exists_contDiff_approx ⊤
    (ε := fun _ => ε / ((‖Λ‖ + 1) * (V.toReal + 1))) continuous_const fun _ => by positivity
  have hgt : tsupport g ⊆ tsupport f := closure_mono hgsupp
  have hgc : HasCompactSupport g := hfcs.of_isClosed_subset (isClosed_tsupport g) hgt
  have hgm : MemLp g p (volume.restrict strip) :=
    (hg.continuous.memLp_of_hasCompactSupport hgc).restrict _
  have hzero : Λ (hgm.toLp g) = 0 :=
    hΛ0 _ (by rw [← SetLike.mem_coe, hrange]; exact hsmooth g hg hgc (hgt.trans hfs) hgm)
  have hd : ‖hfm.toLp f - hgm.toLp g‖ ≤
      ε / ((‖Λ‖ + 1) * (V.toReal + 1)) * V.toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
      (hfm.coeFn_toLp.sub hgm.coeFn_toLp))]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (eLpNorm_mono (g := (tsupport f).indicator
      fun _ => ε / ((‖Λ‖ + 1) * (V.toReal + 1))) fun x => ?_).trans ?_
    · rw [Pi.sub_apply]
      by_cases hx : x ∈ tsupport f
      · rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm]
        exact (hgd x).le
      · simp [image_eq_zero_of_notMem_tsupport hx, indicator_of_notMem hx,
          image_eq_zero_of_notMem_tsupport fun h => hx (hgt h)]
    refine (eLpNorm_indicator_const_le _ _).trans ?_
    rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hV]
    gcongr
    exact ENNReal.rpow_le_rpow (Measure.restrict_apply_le _ _) (by positivity)
  calc ‖Λ (hfm.toLp f)‖ = ‖Λ (hfm.toLp f - hgm.toLp g)‖ := by rw [map_sub, hzero, sub_zero]
    _ ≤ (‖Λ‖ + 1) * (ε / ((‖Λ‖ + 1) * (V.toReal + 1)) * V.toReal) :=
      (Λ.le_opNorm _).trans (mul_le_mul (by linarith) hd (norm_nonneg _) (by positivity))
    _ = ε * (V.toReal / (V.toReal + 1)) := by field_simp
    _ ≤ ε := mul_le_of_le_one_right hε.le
      ((div_le_one (by positivity)).2 (by linarith))

end FloerAnalysis
