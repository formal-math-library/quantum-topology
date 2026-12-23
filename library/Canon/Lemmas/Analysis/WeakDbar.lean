/-
Continuous weak solutions of nearly holomorphic equations are smooth.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.Elliptic
import Canon.Lemmas.FloerAnalysis.LP.WeakRegularity
import Canon.Lemmas.SeibergWitten.PlaneVortex.DiscCutoff

/-!
# Weak solutions with a continuous value

A continuous function on an open set of the plane with `∂̄g = B(ζ, g)` in the weak sense, for a
smooth function `B`, is smooth.

## Main result

* `FloerAnalysis.contDiffOn_of_weak_wirtingerBar_eq`
-/

open Complex MeasureTheory Metric Set
open SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- A continuous function with support in an open set times a continuous one there. -/
theorem continuous_mul_of_tsupport {U : Set ℂ} (hU : IsOpen U) {c f : ℂ → ℂ} (hc : Continuous c)
    (hs : tsupport c ⊆ U) (hf : ContinuousOn f U) : Continuous fun ζ => c ζ * f ζ :=
  (hc.continuousOn.mul hf).continuous_of_tsupport_subset hU (tsupport_mul_subset_left.trans hs)

/-- A continuous function with compact support on the plane, whose `∂̄` is continuous in the weak
sense, has weak partial derivatives in `L⁴`. -/
private theorem exists_hasWeakPartial {u h : ℂ → ℂ} (hu : Continuous u) (huc : HasCompactSupport u)
    (hh : Continuous h) (hhc : HasCompactSupport h)
    (hw : ∀ w : ℂ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      ∫ ζ, (wirtingerBar (fun z => (w z : ℂ)) ζ * u ζ + w ζ * h ζ) = 0) :
    ∃ a b : ℝ × ℝ → ℂ, MemLp a 4 volume ∧ MemLp b 4 volume ∧
      HasWeakPartial univ (1, 0) (fun x => u (equivRealProdCLM.symm x)) a ∧
      HasWeakPartial univ (0, 1) (fun x => u (equivRealProdCLM.symm x)) b ∧
      ∀ᵐ x, a x + I * b x = 2 * h (equivRealProdCLM.symm x) := by
  let e := equivRealProdCLM.symm
  let L := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm
  have hcont : ∀ {f : ℂ → ℂ}, Continuous f → Continuous fun x => L (f (e x)) := fun hf =>
    L.continuous.comp (hf.comp e.continuous)
  have hsupp : ∀ {f : ℂ → ℂ}, HasCompactSupport f → HasCompactSupport fun x => L (f (e x)) :=
    fun hf => (hf.comp_homeomorph e.toHomeomorph).comp_left (map_zero L)
  have hint : ∀ w₀ : ℝ × ℝ → ℝ, Continuous w₀ → HasCompactSupport w₀ → ∀ f : ℂ → ℂ,
      Continuous f → Integrable fun x => w₀ x • L (f (e x)) := fun w₀ h1 h2 f hf =>
    (h1.smul (hcont hf)).integrable_of_hasCompactSupport h2.smul_right
  have hweak : ∀ w₀ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w₀ → HasCompactSupport w₀ →
      Integrable (fun x => w₀ x • L (2 * h (e x))) ∧ ∫ x, w₀ x • L (2 * h (e x)) =
        -∫ x, (fderiv ℝ w₀ x (1, 0) • L (u (e x)) +
          I • (fderiv ℝ w₀ x (0, 1) • L (u (e x)))) := fun w₀ h1 h2 => by
    have hd : ∀ v, Continuous fun x => fderiv ℝ w₀ x v := fun v =>
      (h1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hf : ∀ x v, fderiv ℝ (fun z => (w₀ (e.symm z) : ℂ)) (e x) v =
        fderiv ℝ w₀ x (e.symm v) := fun x v => by
      have hw₀ : HasFDerivAt w₀ (fderiv ℝ w₀ x) (e.symm (e x)) := by
        rw [e.symm_apply_apply]
        exact (h1.differentiable (by simp) x).hasFDerivAt
      exact congr($((ofRealCLM.hasFDerivAt.comp (e x)
        (hw₀.comp (e x) e.symm.hasFDerivAt)).fderiv) v)
    have k := hw (fun ζ => w₀ (e.symm ζ)) (h1.comp e.symm.contDiff)
      (h2.comp_homeomorph e.symm.toHomeomorph)
    rw [← volume_preserving_equiv_real_prod.symm.integral_comp'] at k
    have hi : Integrable fun x => fderiv ℝ w₀ x (1, 0) • L (u (e x)) +
        I • (fderiv ℝ w₀ x (0, 1) • L (u (e x))) :=
      (hint _ (hd _) (h2.fderiv_apply ℝ _) u hu).add
        ((hint _ (hd _) (h2.fderiv_apply ℝ _) u hu).smul I)
    have hi₀ := hint w₀ h1.continuous h2 (fun z => 2 * h z) (continuous_const.mul hh)
    refine ⟨hi₀, ?_⟩
    rw [eq_neg_iff_add_eq_zero, ← integral_add hi₀ hi]
    refine Eq.trans ?_ ((congrArg (fun y => L (2 * y)) k).trans (by simp))
    rw [← integral_const_mul, ← ContinuousLinearEquiv.integral_comp_comm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change _ = L (2 * (wirtingerBar (fun z => (w₀ (e.symm z) : ℂ)) (e x) * u (e x) +
      w₀ (e.symm (e x)) * h (e x)))
    have e1 : e.symm 1 = (1, 0) := rfl
    have e2 : e.symm I = (0, 1) := rfl
    simp only [wirtingerBar, hf, e1, e2, e.symm_apply_apply]
    ext
    simp [L]
    ring
  obtain ⟨_, hC, -⟩ := LP.exists_weak_dbar_regularity (p := 4) (by norm_num) (by norm_num) 1
  obtain ⟨a, b, ha, hb, hwa, hwb, -, -⟩ := hC (fun x => L (u (e x))) (fun x => L (2 * h (e x)))
    ((hcont hu).memLp_of_hasCompactSupport (hsupp huc))
    ((hcont (continuous_const.mul hh)).memLp_of_hasCompactSupport (hsupp hhc.mul_left))
    fun w₀ h1 h2 => (hweak w₀ h1 h2).2
  let T : (Fin 1 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj 0
  refine ⟨fun x => a x 0, fun x => b x 0, T.comp_memLp' ha, T.comp_memLp' hb, hwa.clm_comp T,
    hwb.clm_comp T, ?_⟩
  have hab : ∀ᵐ x, a x + I • b x = L (2 * h (e x)) := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((ha.locallyIntegrable (by norm_num)).add ((hb.const_smul I).locallyIntegrable (by norm_num)))
      (hcont (continuous_const.mul hh)).locallyIntegrable fun w₀ h1 h2 => ?_
    obtain ⟨ia, ja, ka⟩ := hwa w₀ h1 h2 (by simp)
    obtain ⟨ib, jb, kb⟩ := hwb w₀ h1 h2 (by simp)
    rw [integrableOn_univ] at ia ja ib jb
    rw [setIntegral_univ, setIntegral_univ] at ka kb
    simp only [smul_add, smul_comm (w₀ _) I]
    rw [integral_add ia (g := fun x => I • (w₀ x • b x)) (ib.smul I), integral_smul, ka, kb,
      (hweak w₀ h1 h2).2, integral_add ja (g := fun x => I • (fderiv ℝ w₀ x (0, 1) • L (u (e x))))
        (jb.smul I), integral_smul, smul_neg, neg_add]
  filter_upwards [hab] with x hx
  simpa [L] using congrFun hx 0

/-- Near each point of the open set. -/
private theorem exists_contDiffOn_ball {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : ContinuousOn g U) {B : ℂ × ℂ → ℂ} (hB : ContDiffOn ℝ ∞ B (U ×ˢ univ))
    (hw : ∀ k : ℂ → ℂ, ContDiff ℝ ∞ k → HasCompactSupport k → tsupport k ⊆ U →
      ∫ ζ, (wirtingerBar k ζ * g ζ + k ζ * B (ζ, g ζ)) = 0) {z : ℂ} (hz : z ∈ U) :
    ∃ r > 0, ball z r ⊆ U ∧ ContDiffOn ℝ ∞ g (ball z r) ∧
      ∀ ζ ∈ ball z r, wirtingerBar g ζ = B (ζ, g ζ) := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  let β : ContDiffBump z := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let χ : ℂ → ℂ := fun ζ => (β ζ : ℂ)
  have hχ : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp β.contDiff
  have hχs : tsupport χ ⊆ U := (closure_mono fun ζ (h : (β ζ : ℂ) ≠ 0) =>
    show β ζ ≠ 0 from fun h0 => h (by rw [h0, ofReal_zero])).trans (β.tsupport_eq.trans_subset hRU)
  have hχc : HasCompactSupport χ :=
    β.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  have hχb : HasCompactSupport (wirtingerBar χ) := (hasCompactSupport_wirtinger hχc).2
  have hBg : ContinuousOn (fun ζ => B (ζ, g ζ)) U :=
    hB.continuousOn.comp (continuousOn_id.prodMk hg) fun ζ hζ => ⟨hζ, mem_univ _⟩
  -- the function and its derivative, cut off
  have hχbs : tsupport (wirtingerBar χ) ⊆ U := (tsupport_wirtinger_subset χ).2.trans hχs
  obtain ⟨a, b, ha, hb, hwa, hwb, hab⟩ := exists_hasWeakPartial (u := fun ζ => χ ζ * g ζ)
    (h := fun ζ => wirtingerBar χ ζ * g ζ + χ ζ * B (ζ, g ζ))
    (continuous_mul_of_tsupport hU hχ.continuous hχs hg) hχc.mul_right
    ((continuous_mul_of_tsupport hU (contDiff_wirtinger hχ).2.continuous hχbs hg).add
      (continuous_mul_of_tsupport hU hχ.continuous hχs hBg)) (hχb.mul_right.add hχc.mul_right)
    fun w h1 h2 => by
      rw [← hw (fun ζ => w ζ * χ ζ) ((ofRealCLM.contDiff.comp h1).mul hχ) hχc.mul_left
        ((tsupport_mul_subset_right (f := fun ζ => (w ζ : ℂ))).trans hχs)]
      refine integral_congr_ae (.of_forall fun ζ => ?_)
      simp only
      rw [(wirtinger_mul (f := fun ζ => (w ζ : ℂ)) (g := χ)
        ((ofRealCLM.contDiff.comp h1).differentiable (by simp) ζ)
          (hχ.differentiable (by simp) ζ)).2]
      ring
  let e := equivRealProdCLM.symm
  set V : Set (ℝ × ℝ) := e ⁻¹' ball z (R / 2) with hV
  have hVo : IsOpen V := isOpen_ball.preimage e.continuous
  have hVU : MapsTo e V U := fun x hx =>
    hRU (ball_subset_closedBall (ball_subset_ball (half_le_self hR.le) hx))
  have hχ1 : ∀ x ∈ V, χ (e x) = 1 ∧ wirtingerBar χ (e x) = 0 := fun x hx => by
    have h1 : χ =ᶠ[𝓝 (e x)] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with ζ hζ
      simp [χ, β.one_of_mem_closedBall (ball_subset_closedBall hζ)]
    exact ⟨h1.self_of_nhds, by simp [wirtingerBar, h1.fderiv_eq]⟩
  have hgV : (fun x => χ (e x) * g (e x)) =ᵐ[volume.restrict V] fun x => g (e x) :=
    (ae_restrict_iff' hVo.measurableSet).2 (.of_forall fun x hx => by simp [(hχ1 x hx).1])
  let A : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ I
  obtain ⟨h1, h2⟩ := contDiffOn_of_weak_elliptic (p := 4) (by norm_num) (by norm_num) hVo
    (O := V ×ˢ univ) (hVo.prod isOpen_univ) (A := fun _ => A) (B := fun q => 2 * B (e q.1, q.2))
    contDiffOn_const (contDiffOn_const.mul (hB.comp
      ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun q hq =>
        ⟨hVU hq.1, mem_univ _⟩)) (fun _ _ => ⟨0, 1, one_ne_zero, fun w => by simp [A, ← mul_assoc]⟩)
    (u := fun x => g (e x)) (hg.comp e.continuous.continuousOn hVU) (fun x hx => ⟨hx, mem_univ _⟩)
    (fun K _ _ => ha.restrict K) (fun K _ _ => hb.restrict K)
    ((hwa.mono (subset_univ V)).congr hgV .rfl) ((hwb.mono (subset_univ V)).congr hgV .rfl)
    ((ae_restrict_iff' hVo.measurableSet).2 (hab.mono fun x h hx => by
      simpa [A, hχ1 x hx, e] using h))
  · have hge : ∀ ζ ∈ ball z (R / 2), e.symm ζ ∈ V := fun ζ hζ => by
      rw [hV, mem_preimage, e.apply_symm_apply]
      exact hζ
    refine ⟨R / 2, half_pos hR, ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (half_le_self hR.le)).trans hRU), ?_, fun ζ hζ => ?_⟩
    · exact (h1.comp e.symm.contDiff.contDiffOn hge).congr fun ζ _ => by simp
    · have h3 := h2 (e.symm ζ) (hge ζ hζ)
      have e1 : e (1, 0) = 1 := by simp [e, Complex.ext_iff]
      have e2 : e (0, 1) = I := by simp [e, Complex.ext_iff]
      rw [show (fun x => g (e x)) = g ∘ e from rfl, e.comp_right_fderiv] at h3
      simp only [e.apply_symm_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        e1, e2, A, ContinuousLinearMap.mul_apply'] at h3
      rw [wirtingerBar, h3, mul_div_cancel_left₀ _ two_ne_zero]

/-- **Continuous weak solutions** of `∂̄g = B(ζ, g)` are smooth. -/
theorem contDiffOn_of_weak_wirtingerBar_eq {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : ContinuousOn g U) {B : ℂ × ℂ → ℂ} (hB : ContDiffOn ℝ ∞ B (U ×ˢ univ))
    (hw : ∀ k : ℂ → ℂ, ContDiff ℝ ∞ k → HasCompactSupport k → tsupport k ⊆ U →
      ∫ ζ, (wirtingerBar k ζ * g ζ + k ζ * B (ζ, g ζ)) = 0) :
    ContDiffOn ℝ ∞ g U ∧ ∀ ζ ∈ U, wirtingerBar g ζ = B (ζ, g ζ) := by
  refine ⟨contDiffOn_of_locally_contDiffOn fun z hz => ?_, fun z hz => ?_⟩ <;>
    obtain ⟨r, hr, -, h1, h2⟩ := exists_contDiffOn_ball hU hg hB hw hz
  · exact ⟨ball z r, isOpen_ball, mem_ball_self hr, h1.mono inter_subset_right⟩
  · exact h2 z (mem_ball_self hr)

end FloerAnalysis
