/-
The energy of a map of the disc bounds the Dirichlet integral of its strip form.
-/
import Canon.FloerAnalysis.Energy
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# The energy and the Dirichlet integral of the strip form

The map of the strip onto the disc is conformal, so the energy of a map of the disc does not
change when it is read on the strip; and on a compact part of the target the length of a vector
measured in a normed space, to which the manifold is mapped, is controlled by a Riemannian metric.

## Main results

* `FloerAnalysis.exists_forall_sq_norm_mfderiv_le`: the comparison of lengths on a compact set.
* `FloerAnalysis.exists_forall_dirichletIntegral_stripForm_le`: the Dirichlet integral of the strip
  form is at most a constant times the energy on the disc.
-/

open Bundle Set Filter MeasureTheory HeegaardFloer Complex
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] in
/-- The square of the length of a vector for a Riemannian metric is non-negative. -/
theorem inner_self_nonneg_of_metric
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x) (x : X)
    (a : TangentSpace 𝓘(ℝ, E) x) : 0 ≤ G.inner x a a := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (G.pos x a ha).le

/-- **Comparison of lengths.**  On a compact set the derivative of a smooth map into a normed
space is bounded by a Riemannian metric. -/
theorem exists_forall_sq_norm_mfderiv_le
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x)
    {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖(show W from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e x v)‖ ^ 2 ≤ C * G.inner x v v := by
  let : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hloc : ∀ x₀ : X, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖(show W from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e x v)‖ ^ 2 ≤ C * G.inner x v v := by
    intro x₀
    set t := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ with ht
    have hbase : t.baseSet ∈ 𝓝 x₀ :=
      t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
    have hvec : ∀ a : E, ContinuousAt
        (fun b : X × E => (⟨b.1, t.symmL ℝ b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (x₀, a) := by
      intro a
      have hmem : (x₀, a) ∈ t.target := by
        rw [t.mem_target]
        exact FiberBundle.mem_baseSet_trivializationAt' x₀
      refine (t.toOpenPartialHomeomorph.continuousAt_symm hmem).congr ?_
      filter_upwards [t.open_target.mem_nhds hmem] with b hb
      refine (Bundle.Trivialization.mk_symm t (t.mem_target.1 hb) b.2).symm.trans ?_
      exact congrArg (Bundle.TotalSpace.mk' E b.1)
        (t.symmL_apply (R := ℝ) (t.mem_target.1 hb) b.2).symm
    obtain ⟨C, hC0, hC⟩ := exists_eventually_forall_le_mul (x₀ := x₀) (F := E) hbase
      (f := fun b => ‖(show W from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e b.1 (t.symmL ℝ b.1 b.2))‖ ^ 2)
      (h := fun b => G.inner b.1 (t.symmL ℝ b.1 b.2) (t.symmL ℝ b.1 b.2)) (R := univ)
      (fun a => (((((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, W)).continuous.comp
        (he.continuous_tangentMap (by simp))).snd).continuousAt.comp (hvec a)).norm).pow 2)
      (fun a => ContinuousAt.inner_bundle (F := E) (E := fun x : X => TangentSpace 𝓘(ℝ, E) x)
        (hvec a) (hvec a))
      (fun a ha => absurd (mem_univ _) ha) (fun x _ v c h => h)
      (fun x _ v c => by
        dsimp only
        have hs : ∀ (L : E →L[ℝ] W) (a : E), ‖L (c • a)‖ ^ 2 = c ^ 2 * ‖L a‖ ^ 2 := fun L a => by
          rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [map_smul]
        exact hs _ _)
      (fun x _ v c => by
        dsimp only
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring)
      (fun v hv _ => G.pos x₀ _ fun h0 => hv (by
        have := t.continuousLinearMapAt_symmL (R := ℝ)
          (FiberBundle.mem_baseSet_trivializationAt' x₀) v
        rw [h0, map_zero] at this
        exact this.symm))
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC, hbase] with x hx hxb v
    have h := hx (t.continuousLinearMapAt ℝ x v) (mem_univ _)
    simp only [t.symmL_continuousLinearMapAt hxb] at h
    exact h
  choose C hC0 hC using hloc
  obtain ⟨s, hs, hcov⟩ := hK.elim_nhds_subcover _ fun x _ => hC x
  refine ⟨∑ i ∈ s, C i, Finset.sum_nonneg fun i _ => (hC0 i).le, fun x hx v => ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
  refine (hxi v).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => (hC0 j).le) hi) (inner_self_nonneg_of_metric G x v))

/-- A real linear map of the plane is bounded by its values at `1` and `i`. -/
theorem norm_apply_le_of_plane (L : ℂ →L[ℝ] W) (z : ℂ) : ‖L z‖ ≤ ‖z‖ * (‖L 1‖ + ‖L I‖) := by
  have h : L z = z.re • L 1 + z.im • L I := by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • I from by
      apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  rw [h, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  · exact mul_le_mul_of_nonneg_right (abs_re_le_norm z) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (abs_im_le_norm z) (norm_nonneg _)

/-- **The energy bounds the Dirichlet integral of the strip form.**  For a compact part `K` of the
target there is one constant for all maps of the closed disc that send the open disc into `K`
differentiably; the map of the plane whose energy is taken may be any one that agrees with the map
of the disc on the open disc. -/
theorem exists_forall_dirichletIntegral_stripForm_le
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x)
    {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (v : ℂ → X),
      EqOn v (diskExtension u) (Metric.ball 0 1) → MapsTo v (Metric.ball 0 1) K →
      MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v (Metric.ball 0 1) →
      dirichletIntegral (e ∘ stripForm u) univ ≤ C * energy G (Metric.ball 0 1) v := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_sq_norm_mfderiv_le G he hK
  refine ⟨(16 * C).toNNReal, fun u v hv hvK hd => ?_⟩
  set φ := Complex.equivRealProdCLM.symm with hφ
  set S : Set ℂ := {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} with hSdef
  set q : ℂ → ℝ := fun z =>
    G.inner (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v z (1 : ℂ)) +
      G.inner (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v z I) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v z I) with hq
  have hSopen : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hE : ∀ w ∈ S, cexp (Real.pi * I * w) + I ≠ 0 := fun w hw =>
    HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hw.1.le hw.2.le
  have hD : ∀ w ∈ S, HasDerivAt stripMap (deriv stripMap w) w := fun w hw =>
    (HeegaardFloer.hasDerivAt_stripMap (hE w hw)).differentiableAt.hasDerivAt
  -- the derivative on the strip
  have hpt : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖fderiv ℝ (e ∘ stripForm u) p‖ ^ 2 ≤
      8 * C * (Complex.normSq (deriv stripMap (φ p)) * q (stripMap (φ p))) := by
    intro p hp
    have hpS : φ p ∈ S := by
      show (φ p).re ∈ Ioo (0 : ℝ) 1
      rw [hφ, StripDisc.re_equivRealProdCLM_symm]
      exact hp.1
    set z := stripMap (φ p) with hz
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := StripDisc.stripMap_mem_ball hpS
    have heq : e ∘ stripForm u =ᶠ[𝓝 p] (e ∘ v) ∘ (stripMap ∘ φ) := by
      filter_upwards [φ.continuous.continuousAt.preimage_mem_nhds (hSopen.mem_nhds hpS)] with
        p' hp'
      simp only [Function.comp_apply, StripDisc.stripForm_eq]
      rw [hv (StripDisc.stripMap_mem_ball hp')]
    have hvd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v z :=
      (hd z hzb).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hzb)
    have hed : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, W) e (v z) := he.mdifferentiableAt (by simp)
    have hev : DifferentiableAt ℝ (e ∘ v) z :=
      mdifferentiableAt_iff_differentiableAt.1 (hed.comp z hvd)
    set L := fderiv ℝ (e ∘ v) z with hL
    set c := deriv stripMap (φ p) with hc
    have hL' : ∀ a : ℂ, L a = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e (v z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v z a) := fun a => by
      rw [hL, ← mfderiv_eq_fderiv, mfderiv_comp z hed hvd]
      rfl
    have hderiv : HasFDerivAt (e ∘ stripForm u)
        (L.comp ((c • (1 : ℂ →L[ℝ] ℂ)).comp (φ : ℝ × ℝ →L[ℝ] ℂ))) p :=
      (hev.hasFDerivAt.comp p ((hD _ hpS).complexToReal_fderiv.comp p φ.hasFDerivAt))
        |>.congr_of_eventuallyEq heq
    have hbound : ‖fderiv ℝ (e ∘ stripForm u) p‖ ≤ 2 * ‖c‖ * (‖L 1‖ + ‖L I‖) := by
      rw [hderiv.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
      have hφa : ‖φ a‖ ≤ 2 * ‖a‖ := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [hφ, StripDisc.re_equivRealProdCLM_symm, StripDisc.im_equivRealProdCLM_symm]
        linarith [norm_fst_le a, norm_snd_le a, Real.norm_eq_abs a.1, Real.norm_eq_abs a.2]
      calc ‖(L.comp ((c • (1 : ℂ →L[ℝ] ℂ)).comp (φ : ℝ × ℝ →L[ℝ] ℂ))) a‖
          = ‖L (c * φ a)‖ := rfl
        _ ≤ ‖c * φ a‖ * (‖L 1‖ + ‖L I‖) := norm_apply_le_of_plane L _
        _ ≤ ‖c‖ * (2 * ‖a‖) * (‖L 1‖ + ‖L I‖) := by rw [norm_mul]; gcongr
        _ = _ := by ring
    have h1 : ‖L 1‖ ^ 2 + ‖L I‖ ^ 2 ≤ C * q z := by
      rw [hL', hL', hq, mul_add]
      exact add_le_add (hC _ (hvK hzb) _) (hC _ (hvK hzb) _)
    rw [Complex.normSq_eq_norm_sq]
    calc ‖fderiv ℝ (e ∘ stripForm u) p‖ ^ 2
        ≤ (2 * ‖c‖ * (‖L 1‖ + ‖L I‖)) ^ 2 := by gcongr
      _ ≤ 8 * ‖c‖ ^ 2 * (‖L 1‖ ^ 2 + ‖L I‖ ^ 2) := by
        nlinarith [sq_nonneg (‖L 1‖ - ‖L I‖), sq_nonneg ‖c‖,
          mul_nonneg (sq_nonneg ‖c‖) (sq_nonneg (‖L 1‖ - ‖L I‖))]
      _ ≤ 8 * ‖c‖ ^ 2 * (C * q z) := by gcongr
      _ = 8 * C * (‖c‖ ^ 2 * q z) := by ring
  -- the change of variables
  have hinj : InjOn stripMap S := fun a ha b hb h => by
    rw [← stripInv_stripMap (Ioo_subset_Icc_self ha), ← stripInv_stripMap (Ioo_subset_Icc_self hb),
      h]
  have hdet : ∀ w, (deriv stripMap w • (1 : ℂ →L[ℝ] ℂ)).det = Complex.normSq (deriv stripMap w) :=
    fun w => by
      rw [det_eq_im_conj_mul]
      simp [Complex.normSq_apply, Complex.mul_im]
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) = S := by
    ext w; simp [hSdef]
  calc dirichletIntegral (e ∘ stripForm u) univ
      ≤ ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ENNReal.ofReal (8 * C) *
          ENNReal.ofReal (Complex.normSq (deriv stripMap (φ p)) * q (stripMap (φ p))) := by
        refine setLIntegral_mono' (measurableSet_Ioo.prod MeasurableSet.univ) fun p hp => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt p hp)
    _ = ENNReal.ofReal (8 * C) * ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          ENNReal.ofReal (Complex.normSq (deriv stripMap (φ p)) * q (stripMap (φ p))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (8 * C) * ∫⁻ w in S,
          ENNReal.ofReal |(deriv stripMap w • (1 : ℂ →L[ℝ] ℂ)).det| *
            ENNReal.ofReal (q (stripMap w)) := by
        congr 1
        rw [← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
          Complex.measurableEquivRealProd.measurableEmbedding, hpre]
        refine setLIntegral_congr_fun hSopen.measurableSet fun w _ => ?_
        simp only [hdet, abs_of_nonneg (Complex.normSq_nonneg _)]
        rw [show φ (Complex.measurableEquivRealProd w) = w from
          Complex.equivRealProdCLM.symm_apply_apply w,
          ← ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
    _ = ENNReal.ofReal (8 * C) * ∫⁻ z in stripMap '' S, ENNReal.ofReal (q z) := by
        rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSopen.measurableSet
          (fun w hw => (hD w hw).complexToReal_fderiv.hasFDerivWithinAt) hinj]
    _ ≤ ENNReal.ofReal (8 * C) * ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (q z) := by
        gcongr
        exact image_subset_iff.2 fun w hw => StripDisc.stripMap_mem_ball hw
    _ = ((16 * C).toNNReal : ℝ≥0∞) * energy G (Metric.ball 0 1) v := by
        rw [energy, ← mul_assoc, show ((16 * C).toNNReal : ℝ≥0∞) = ENNReal.ofReal (8 * C) * 2 by
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
          ring_nf, mul_assoc (ENNReal.ofReal _),
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

end FloerAnalysis
