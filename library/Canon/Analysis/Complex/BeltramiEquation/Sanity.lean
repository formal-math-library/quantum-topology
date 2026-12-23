/-
Tests for the Beltrami equation and its normalised homeomorphic solutions.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.Compactification.OnePoint.Basic
import Canon.Analysis.Complex.BeltramiEquation
import Canon.FloerAnalysis.SobolevStrip
import Canon.Lemmas.Analysis.Complex.DistribParts
import Canon.Lemmas.Analysis.Complex.RampPower
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# Tests for `Complex.HasDistribDeriv`, `Complex.IsBeltramiSolution` and
`Complex.IsNormalisedBeltramiHomeomorph`

The distributional derivative is the classical one for continuously differentiable functions, is
unique, sees corners but not jumps, and agrees with the weak derivative on plane domains of
`FloerAnalysis`. For continuously differentiable maps the Beltrami equation is the classical one;
entire maps solve it with coefficient zero, `a z + b z̄` with coefficient `b / a`, conjugation with
none. Square integrability matters. The normalised affine maps are the normalised solutions of
constant coefficient; orientation and normalisation matter.
-/

noncomputable section

namespace Complex.BeltramiEquation.Sanity

open MeasureTheory Filter Set Topology
open scoped ContDiff ComplexConjugate

/-! ### Distributional derivatives -/

/-- For a continuously differentiable function it is the classical derivative. -/
theorem hasDistribDeriv_fderiv {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (v : ℂ) :
    HasDistribDeriv v f fun z => fderiv ℝ f z v := by
  exact ⟨hf.continuous.locallyIntegrable,
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).locallyIntegrable,
    fun _ hw hs => PlaneSlice.integral_fderiv_smul_of_contDiff hf v hw hs⟩

/-- The distributional derivative is unique almost everywhere. -/
theorem hasDistribDeriv_unique {v : ℂ} {f g g' : ℂ → ℂ} (h : HasDistribDeriv v f g)
    (h' : HasDistribDeriv v f g') : g =ᵐ[volume] g' :=
  ae_eq_of_integral_contDiff_smul_eq h.2.1 h'.2.1 fun w hw hs =>
    neg_inj.1 ((h.2.2 w hw hs).symm.trans (h'.2.2 w hw hs))

/-- For continuously differentiable functions the derivative is the classical one only. -/
theorem hasDistribDeriv_iff_of_contDiff {f g : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (v : ℂ) : HasDistribDeriv v f g ↔ ∀ z, g z = fderiv ℝ f z v := by
  have hf' : Continuous fun z => fderiv ℝ f z v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨fun h z => congrFun ((hg.ae_eq_iff_eq volume hf').1
    (hasDistribDeriv_unique h (hasDistribDeriv_fderiv hf v))) z, fun h => ?_⟩
  rw [funext h]
  exact hasDistribDeriv_fderiv hf v

/-- A function of the real part, continuous and differentiable off `0`, has the distributional
derivatives that it has off the imaginary axis. -/
theorem hasDistribDeriv_comp_re {φ ψ : ℝ → ℂ} (hφ : Continuous φ)
    (hψ : LocallyIntegrable ψ volume) (hd : ∀ x : ℝ, x ≠ 0 → HasDerivAt φ (ψ x) x) :
    HasDistribDeriv 1 (fun z => φ z.re) (fun z => ψ z.re) ∧
      HasDistribDeriv I (fun z => φ z.re) fun _ => 0 := by
  refine ⟨⟨PlaneSlice.locallyIntegrable_comp_re hφ.locallyIntegrable,
    PlaneSlice.locallyIntegrable_comp_re hψ, fun w hw hs =>
      PlaneSlice.integral_fderiv_one_smul_comp_re hw hs hφ hψ hd⟩,
    PlaneSlice.locallyIntegrable_comp_re hφ.locallyIntegrable, locallyIntegrable_const 0,
      fun w hw hs => ?_⟩
  rw [PlaneSlice.integral_fderiv_I_smul_comp_re hw hs hφ.locallyIntegrable]
  simp

/-- A corner: `|re z|` has the sign of `re z` as derivative along `1`, and none along `I`. -/
theorem hasDistribDeriv_abs_re :
    HasDistribDeriv 1 (fun z => ((|z.re| : ℝ) : ℂ))
      (fun z => (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℂ)) z.re -
        (Iio (0 : ℝ)).indicator (fun _ => (1 : ℂ)) z.re) ∧
    HasDistribDeriv I (fun z => ((|z.re| : ℝ) : ℂ)) fun _ => 0 := by
  refine hasDistribDeriv_comp_re (φ := fun x => ((|x| : ℝ) : ℂ))
    (ψ := fun x => (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℂ)) x -
      (Iio (0 : ℝ)).indicator (fun _ => (1 : ℂ)) x) (continuous_ofReal.comp continuous_abs)
    (((locallyIntegrable_const (1 : ℂ)).indicator measurableSet_Ioi).sub
      ((locallyIntegrable_const (1 : ℂ)).indicator measurableSet_Iio)) fun x hx => ?_
  rcases lt_or_gt_of_ne hx with hx | hx
  · simpa [hx, hx.not_gt] using (hasDerivAt_abs_neg hx).ofReal_comp
  · simpa [hx, hx.not_gt] using (hasDerivAt_abs_pos hx).ofReal_comp

/-- A jump: the indicator of the left half plane has no distributional derivative along `1`,
though its classical derivative vanishes off a line. -/
theorem not_exists_hasDistribDeriv_halfPlane :
    ¬ ∃ g, HasDistribDeriv 1 (fun z => (Iio (0 : ℝ)).indicator (fun _ => (1 : ℂ)) z.re) g := by
  rintro ⟨g, -, hg, h⟩
  have key : ∀ w : ℂ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      ((∫ y : ℝ, w (PlaneSlice.point 0 y) : ℝ) : ℂ) = -∫ z, w z • g z := fun w hw hs =>
    (PlaneSlice.integral_fderiv_one_smul_halfPlane hw hs).symm.trans (h w hw hs)
  have hU : IsOpen {z : ℂ | z.re ≠ 0} := isOpen_ne.preimage continuous_re
  have h0 : ∀ᵐ z, z ∈ {z : ℂ | z.re ≠ 0} → g z = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.locallyIntegrableOn _)
      fun w hw hs hsub => ?_
    have hz : ∀ y : ℝ, w (PlaneSlice.point 0 y) = 0 := fun y =>
      image_eq_zero_of_notMem_tsupport fun hm => hsub hm (PlaneSlice.point_re 0 y)
    simpa [hz] using key w hw hs
  have hg0 : g =ᵐ[volume] 0 := by
    filter_upwards [h0, PlaneSlice.ae_re_ne_zero] with z hz hz' using hz hz'
  obtain ⟨b⟩ : Nonempty (ContDiffBump (0 : ℂ)) := ⟨⟨1, 2, one_pos, one_lt_two⟩⟩
  have hb : 0 < ∫ y : ℝ, b (PlaneSlice.point 0 y) :=
    (b.continuous.comp (PlaneSlice.continuous_point_right 0)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (PlaneSlice.hasCompactSupport_column b.hasCompactSupport 0) (fun _ => b.nonneg) (x := 0) (by
        rw [Ne, show PlaneSlice.point 0 0 = (0 : ℂ) from Complex.ext (by simp) (by simp),
          b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
        norm_num)
  have hzero : ∫ z, b z • g z = 0 :=
    integral_eq_zero_of_ae (hg0.mono fun z hz => by simp [hz])
  have := key b b.contDiff b.hasCompactSupport
  rw [hzero, neg_zero, ofReal_eq_zero] at this
  exact hb.ne' this

/-- On the whole plane it is the weak partial derivative of `FloerAnalysis.HasWeakPartial`, read
in the coordinates of the plane. -/
theorem hasDistribDeriv_iff_hasWeakPartial {v : ℂ} {f g : ℂ → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    HasDistribDeriv v f g ↔ FloerAnalysis.HasWeakPartial univ (v.re, v.im)
      (fun p => f (equivRealProdCLM.symm p)) fun p => g (equivRealProdCLM.symm p) := by
  have hmp : MeasurePreserving equivRealProdCLM.symm (volume : Measure (ℝ × ℝ)) volume :=
    volume_preserving_equiv_real_prod.symm measurableEquivRealProd
  have hemb : MeasurableEmbedding equivRealProdCLM.symm :=
    equivRealProdCLM.symm.toHomeomorph.measurableEmbedding
  have hd : ∀ (u : ℝ × ℝ → ℝ), Differentiable ℝ u → ∀ z : ℂ,
      fderiv ℝ (u ∘ equivRealProdCLM) z v = fderiv ℝ u (equivRealProdCLM z) (v.re, v.im) := by
    intro u hu z
    rw [fderiv_comp z hu.differentiableAt equivRealProdCLM.differentiableAt,
      ContinuousLinearEquiv.fderiv]
    rfl
  constructor
  · rintro ⟨-, -, h⟩ u hu hs -
    have hw : ContDiff ℝ ∞ (u ∘ equivRealProdCLM) :=
      hu.comp equivRealProdCLM.contDiff
    have hws : HasCompactSupport (u ∘ equivRealProdCLM) :=
      hs.comp_homeomorph equivRealProdCLM.toHomeomorph
    have hw' : Continuous fun z => fderiv ℝ (u ∘ equivRealProdCLM) z v :=
      (hw.continuous_fderiv (by simp)).clm_apply continuous_const
    have i1 : Integrable (fun p => u p • g (equivRealProdCLM.symm p)) := by
      simpa [Function.comp_def] using (hmp.integrable_comp_emb hemb).2
        (hg.integrable_smul_left_of_hasCompactSupport hw.continuous hws)
    have i2 : Integrable (fun p => fderiv ℝ u p (v.re, v.im) • f (equivRealProdCLM.symm p)) :=
      ((hmp.integrable_comp_emb hemb).2
        (hf.integrable_smul_left_of_hasCompactSupport hw' (hws.fderiv_apply ℝ v))).congr
        (ae_of_all _ fun p => by
          simp only [Function.comp_apply, hd u (hu.differentiable (by simp))]
          rw [equivRealProdCLM.apply_symm_apply])
    refine ⟨i1.integrableOn, i2.integrableOn, ?_⟩
    have := h _ hw hws
    rw [← hmp.integral_comp hemb, ← hmp.integral_comp hemb] at this
    simp only [hd u (hu.differentiable (by simp)), ContinuousLinearEquiv.apply_symm_apply,
      Function.comp_apply] at this
    simp only [setIntegral_univ]
    rw [this, neg_neg]
  · refine fun h => ⟨hf, hg, fun w hw hs => ?_⟩
    have e : w = (w ∘ equivRealProdCLM.symm) ∘ equivRealProdCLM :=
      funext fun z => congrArg w (equivRealProdCLM.symm_apply_apply z).symm
    obtain ⟨-, -, h'⟩ := h (w ∘ equivRealProdCLM.symm) (hw.comp equivRealProdCLM.symm.contDiff)
      (hs.comp_homeomorph equivRealProdCLM.symm.toHomeomorph) (by simp)
    rw [← hmp.integral_comp hemb, ← hmp.integral_comp hemb]
    have hu : Differentiable ℝ (w ∘ equivRealProdCLM.symm) :=
      (hw.differentiable (by simp)).comp equivRealProdCLM.symm.differentiable
    simp only [setIntegral_univ] at h'
    conv_lhs => enter [2, p, 1]; rw [e, hd _ hu]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact (neg_eq_iff_eq_neg.2 h').symm

/-! ### The equation -/

/-- A continuous function is square integrable on every compact set. -/
theorem memLp_restrict_of_continuous {h : ℂ → ℂ} (hh : Continuous h) {K : Set ℂ}
    (hK : IsCompact K) : MemLp h 2 (volume.restrict K) := by
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
  exact MemLp.of_bound hh.aestronglyMeasurable C
    ((ae_restrict_mem hK.measurableSet).mono hC)

/-- For a continuously differentiable map the equation is the classical one. -/
theorem isBeltramiSolution_iff_of_contDiff {μ f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    IsBeltramiSolution μ f ↔ ∀ᵐ z, (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2 =
      μ z * ((fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2) := by
  constructor
  · rintro ⟨fx, fy, hx, hy, -, he⟩
    filter_upwards [he, hasDistribDeriv_unique hx (hasDistribDeriv_fderiv hf 1),
      hasDistribDeriv_unique hy (hasDistribDeriv_fderiv hf I)] with z h h1 h2
    rwa [← h1, ← h2]
  · refine fun h => ⟨_, _, hasDistribDeriv_fderiv hf 1, hasDistribDeriv_fderiv hf I,
      fun K hK => ⟨?_, ?_⟩, h⟩
    · exact memLp_restrict_of_continuous ((hf.continuous_fderiv (by simp)).clm_apply
        continuous_const) hK
    · exact memLp_restrict_of_continuous ((hf.continuous_fderiv (by simp)).clm_apply
        continuous_const) hK

/-- Only the almost everywhere class of the coefficient matters. -/
theorem isBeltramiSolution_congr {μ ν f : ℂ → ℂ} (h : μ =ᵐ[volume] ν) :
    IsBeltramiSolution μ f ↔ IsBeltramiSolution ν f := by
  constructor <;> rintro ⟨fx, fy, h1, h2, h3, h4⟩ <;>
    refine ⟨fx, fy, h1, h2, h3, ?_⟩ <;>
    filter_upwards [h4, h] with z hz hz'
  · rwa [← hz']
  · rwa [hz']

/-- A continuously differentiable map solves the equation with coefficient zero exactly when it is
complex differentiable. -/
theorem isBeltramiSolution_zero_iff {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    IsBeltramiSolution 0 f ↔ Differentiable ℂ f := by
  have hc : ∀ v, Continuous fun z => fderiv ℝ f z v := fun v =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [isBeltramiSolution_iff_of_contDiff hf]
  constructor
  · intro h z
    have h0 : (fun z => fderiv ℝ f z 1 + I * fderiv ℝ f z I) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [h] with w hw
      simpa using hw
    have hz : fderiv ℝ f z 1 + I * fderiv ℝ f z I = 0 :=
      congrFun (((hc 1).add (continuous_const.mul (hc I))).ae_eq_iff_eq volume continuous_const
        |>.1 h0) z
    refine differentiableAt_complex_iff_differentiableAt_real.2
      ⟨(hf.differentiable (by simp)).differentiableAt, ?_⟩
    rw [smul_eq_mul]
    linear_combination (-I) * hz + fderiv ℝ f z I * Complex.I_mul_I
  · refine fun h => ae_of_all _ fun z => ?_
    rw [(h z).fderiv_restrictScalars ℝ]
    simp only [ContinuousLinearMap.coe_restrictScalars', Pi.zero_apply, zero_mul]
    rw [show fderiv ℂ f z I = I * fderiv ℂ f z 1 by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]]
    linear_combination (fderiv ℂ f z 1 / 2) * Complex.I_mul_I

/-- The map `z ↦ a z + b z̄`. -/
def affine (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ a + (ContinuousLinearMap.mul ℝ ℂ b).comp (conjCLE : ℂ →L[ℝ] ℂ)

theorem affine_apply (a b z : ℂ) : affine a b z = a * z + b * conj z := by
  simp [affine]

/-- The map `a z + b z̄` solves the equation with coefficient `μ` exactly when `b = μ a` almost
everywhere. -/
theorem isBeltramiSolution_affine_iff (a b : ℂ) (μ : ℂ → ℂ) :
    IsBeltramiSolution μ (affine a b) ↔ ∀ᵐ z, b = μ z * a := by
  rw [isBeltramiSolution_iff_of_contDiff (affine a b).contDiff]
  refine eventually_congr (ae_of_all _ fun z => ?_)
  have e1 : (affine a b 1 + I * affine a b I) / 2 = b := by
    simp only [affine_apply, map_one, conj_I]
    linear_combination ((a - b) / 2) * Complex.I_mul_I
  have e2 : (affine a b 1 - I * affine a b I) / 2 = a := by
    simp only [affine_apply, map_one, conj_I]
    linear_combination ((b - a) / 2) * Complex.I_mul_I
  rw [ContinuousLinearMap.fderiv, e1, e2]

/-- Conjugation solves the equation for no coefficient. -/
theorem not_isBeltramiSolution_conj (μ : ℂ → ℂ) : ¬ IsBeltramiSolution μ fun z => conj z := by
  have e : (fun z : ℂ => conj z) = affine 0 1 := by ext z; simp [affine_apply]
  rw [e, isBeltramiSolution_affine_iff]
  intro h
  obtain ⟨z, hz⟩ := h.exists
  simp at hz

/-- The identity solves the equation with coefficient zero, and with no other constant one. -/
theorem isBeltramiSolution_id_iff (k : ℂ) :
    IsBeltramiSolution (fun _ => k) (fun z => z) ↔ k = 0 := by
  have e : (fun z : ℂ => z) = affine 1 0 := by ext z; simp [affine_apply]
  rw [e, isBeltramiSolution_affine_iff]
  simp [eq_comm]

/-- Square integrable derivatives suffice, without a higher power: `(max (re z) 0) ^ (3 / 5)`
solves the equation with coefficient `1`, though the cube of its derivative is not integrable. -/
theorem isBeltramiSolution_rampPow :
    IsBeltramiSolution (fun _ => 1) (fun z => PlaneSlice.rampPow (3 / 5) z.re) := by
  obtain ⟨hx, hy⟩ := hasDistribDeriv_comp_re (PlaneSlice.continuous_rampPow (by norm_num))
    (PlaneSlice.locallyIntegrable_rampPowDeriv (a := 3 / 5) (by norm_num))
    fun _ h => PlaneSlice.hasDerivAt_rampPow (by norm_num) h
  exact ⟨_, _, hx, hy,
    fun K hK => ⟨PlaneSlice.memLp_two_rampPowDeriv (by norm_num) hK, MemLp.zero'⟩,
    ae_of_all _ fun z => by ring⟩

/-- The derivatives must be square integrable: `(max (re z) 0) ^ (1 / 2)` satisfies the equation
with coefficient `1` almost everywhere with locally integrable derivatives, but is no solution. -/
theorem not_isBeltramiSolution_rampPow :
    ¬ IsBeltramiSolution (fun _ => 1) (fun z => PlaneSlice.rampPow (1 / 2) z.re) := by
  rintro ⟨fx, fy, hx, -, hL, -⟩
  have h := hasDistribDeriv_unique hx (hasDistribDeriv_comp_re
    (PlaneSlice.continuous_rampPow (by norm_num))
    (PlaneSlice.locallyIntegrable_rampPowDeriv (a := 1 / 2) (by norm_num))
    fun _ h => PlaneSlice.hasDerivAt_rampPow (by norm_num) h).1
  exact PlaneSlice.not_memLp_rampPowDeriv (a := 1 / 2) (by norm_num) (n := 2) two_ne_zero
    (by norm_num) ((hL _ PlaneSlice.isCompact_unitSquare).1.ae_eq (ae_restrict_of_ae h))

/-! ### Normalised homeomorphic solutions -/

/-- The map `a z + b z̄` with `|a| ≠ |b|`, as a homeomorphism of the plane. -/
def affineHomeomorph (a b : ℂ) (h : normSq a ≠ normSq b) : ℂ ≃ₜ ℂ where
  toFun := affine a b
  invFun w := (conj a * w - b * conj w) / ((normSq a - normSq b : ℝ) : ℂ)
  left_inv z := by
    have hne : ((normSq a - normSq b : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sub_ne_zero.2 h)
    simp only [affine_apply, map_add, map_mul, conj_conj]
    rw [div_eq_iff hne]
    push_cast
    rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
    ring
  right_inv w := by
    have hne : ((normSq a - normSq b : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sub_ne_zero.2 h)
    simp only [affine_apply, map_div₀, map_sub, map_mul, conj_conj, conj_ofReal]
    field_simp
    push_cast
    rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
    ring
  continuous_toFun := (affine a b).continuous
  continuous_invFun := ((continuous_const.mul continuous_id).sub
    (continuous_const.mul continuous_conj)).div_const _

theorem det_affine (a b : ℂ) : (affine a b).det = normSq a - normSq b := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, affine_apply, normSq_apply]
  ring

/-- The sphere map `z ↦ (z + k z̄) / (1 + k)`, for `|k| ≠ 1`. -/
def normalisedAffine (k : ℂ) (hk : ‖k‖ ≠ 1) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (affineHomeomorph (1 + k)⁻¹ (k * (1 + k)⁻¹) (by
    have h1 : (1 + k)⁻¹ ≠ 0 := inv_ne_zero fun h => hk (by
      rw [← neg_eq_of_add_eq_zero_right h]; simp)
    rw [normSq_mul]
    intro h
    have := mul_right_cancel₀ (normSq_pos.2 h1).ne' ((one_mul _).trans h)
    rw [normSq_eq_norm_sq] at this
    exact hk (by nlinarith [norm_nonneg k]))).onePointCongr

theorem normalisedAffine_coe (k : ℂ) (hk : ‖k‖ ≠ 1) (z : ℂ) :
    normalisedAffine k hk (z : OnePoint ℂ) = ((affine (1 + k)⁻¹ (k * (1 + k)⁻¹) z : ℂ) : OnePoint ℂ) :=
  rfl

theorem isOrientationPreservingAt_affine {a b : ℂ} (h : normSq b < normSq a) (z : ℂ) :
    IsOrientationPreservingAt (affine a b) z :=
  isOrientationPreservingAt_of_hasFDerivAt (affine a b).hasFDerivAt
    (Eventually.of_forall fun _ => (affine a b).continuous.continuousAt)
    (by rw [det_affine]; linarith)

/-- For `|k| < 1` the map `(z + k z̄) / (1 + k)` is a normalised solution of constant
coefficient `k`. -/
theorem isNormalisedBeltramiHomeomorph_normalisedAffine {k : ℂ} (hk : ‖k‖ < 1) :
    IsNormalisedBeltramiHomeomorph (fun _ => k) (normalisedAffine k hk.ne) := by
  have h1 : (1 + k) ≠ 0 := fun h => by
    rw [← neg_eq_of_add_eq_zero_right h] at hk; simp at hk
  refine ⟨?_, ?_, rfl, ?_, affine (1 + k)⁻¹ (k * (1 + k)⁻¹), normalisedAffine_coe k hk.ne, ?_⟩
  · rw [normalisedAffine_coe]; simp
  · rw [normalisedAffine_coe, affine_apply, map_one, mul_one, mul_one, ← one_add_mul,
      mul_inv_cancel₀ h1]
  · intro x y _
    refine (isOrientationPreservingAt_affine ?_ x)
    rw [normSq_mul, normSq_eq_norm_sq k]
    have := normSq_pos.2 (inv_ne_zero h1)
    nlinarith [(sq_lt_one_iff₀ (norm_nonneg k)).2 hk]
  · rw [isBeltramiSolution_affine_iff]
    exact ae_of_all _ fun _ => rfl

/-- The map that doubles `re z` on the left half plane. -/
def kink : ℂ ≃ₜ ℂ where
  toFun z := ((min (2 * z.re) z.re : ℝ) : ℂ) + (z.im : ℂ) * I
  invFun z := ((if z.re < 0 then z.re / 2 else z.re : ℝ) : ℂ) + (z.im : ℂ) * I
  left_inv z := by
    rcases lt_or_ge z.re 0 with h | h
    · apply Complex.ext <;>
        simp [min_eq_left (by linarith : 2 * z.re ≤ z.re), h]
    · apply Complex.ext <;>
        simp [min_eq_right (by linarith : z.re ≤ 2 * z.re), h.not_gt]
  right_inv z := by
    rcases lt_or_ge z.re 0 with h | h
    · apply Complex.ext <;> simp [h]
      rw [min_eq_left (by linarith : 2 * (z.re / 2) ≤ z.re / 2)]
      ring
    · apply Complex.ext <;> simp [h.not_gt]
      linarith
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : Continuous fun x : ℝ => if x < 0 then x / 2 else x :=
      continuous_if (fun a ha => by
        rw [show {x : ℝ | x < 0} = Iio 0 from rfl, frontier_Iio] at ha
        simp [mem_singleton_iff.1 ha]) (by fun_prop) (by fun_prop)
    exact (continuous_ofReal.comp (h.comp continuous_re)).add
      ((continuous_ofReal.comp continuous_im).mul continuous_const)

/-- A normalised solution that is not differentiable on the imaginary axis: the map
doubling `re z` on the left half plane, with coefficient `1 / 3` there and `0` on the right. -/
theorem isNormalisedBeltramiHomeomorph_kink :
    IsNormalisedBeltramiHomeomorph (fun z => if z.re < 0 then 1 / 3 else 0)
      kink.onePointCongr := by
  refine ⟨congrArg OnePoint.some (show kink 0 = 0 by simp [kink]),
    congrArg OnePoint.some (show kink 1 = 1 by simp [kink]), rfl, ?_, kink, fun _ => rfl, ?_⟩
  · intro x y _
    have hid : IsOrientationPreservingAt kink 1 := by
      refine (isOrientationPreservingAt_id (1 : ℂ)).congr ?_
      filter_upwards [continuous_re.continuousAt (Ioi_mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))]
        with u hu
      have hu' : 0 < u.re := hu
      exact Complex.ext (by simp [kink, min_eq_right (by linarith : u.re ≤ 2 * u.re)])
        (by simp [kink])
    exact LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) isOpen_univ kink.continuous.continuousOn
      kink.injective.injOn isPreconnected_univ subset_rfl (mem_univ 1) (mem_univ x) hid
  have h1 : HasDistribDeriv 1 (fun z => ((min (2 * z.re) z.re : ℝ) : ℂ))
        (fun z => if z.re < 0 then 2 else 1) ∧
      HasDistribDeriv I (fun z => ((min (2 * z.re) z.re : ℝ) : ℂ)) fun _ => 0 := by
    refine hasDistribDeriv_comp_re (φ := fun x => ((min (2 * x) x : ℝ) : ℂ))
      (ψ := fun x => if x < 0 then 2 else 1) (by fun_prop) ?_ fun x hx => ?_
    · refine (((locallyIntegrable_const (1 : ℂ)).indicator (measurableSet_Iio (a := (0 : ℝ)))).add
        (locallyIntegrable_const (1 : ℂ))).congr (ae_of_all _ fun x => ?_)
      by_cases h : x < 0
      · simp [h, mem_Iio]; norm_num
      · simp [h, mem_Iio]
    rcases lt_or_gt_of_ne hx with h | h
    · rw [if_pos h]
      refine (((hasDerivAt_id x).const_mul 2).congr_of_eventuallyEq ?_).ofReal_comp.congr_deriv
        (by simp)
      filter_upwards [Iio_mem_nhds h] with u hu
      simp [min_eq_left (by linarith [mem_Iio.1 hu] : 2 * u ≤ u)]
    · rw [if_neg h.not_gt]
      refine ((hasDerivAt_id x).congr_of_eventuallyEq ?_).ofReal_comp.congr_deriv (by simp)
      filter_upwards [Ioi_mem_nhds h] with u hu
      simp [min_eq_right (by linarith [mem_Ioi.1 hu] : u ≤ 2 * u)]
  have h2 : ContDiff ℝ 1 fun z : ℂ => (z.im : ℂ) * I :=
    (ofRealCLM.contDiff.comp imCLM.contDiff).mul contDiff_const
  have hadd : ∀ (v : ℂ) (f g f' g' : ℂ → ℂ), HasDistribDeriv v f g → HasDistribDeriv v f' g' →
      HasDistribDeriv v (fun z => f z + f' z) fun z => g z + g' z := by
    rintro v f g f' g' ⟨hf, hg, h⟩ ⟨hf', hg', h'⟩
    refine ⟨hf.add hf', hg.add hg', fun w hw hs => ?_⟩
    have hw' : Continuous fun z => fderiv ℝ w z v := PlaneSlice.continuous_fderiv_apply hw v
    simp only [smul_add]
    rw [integral_add (hf.integrable_smul_left_of_hasCompactSupport hw' (hs.fderiv_apply ℝ v))
        (hf'.integrable_smul_left_of_hasCompactSupport hw' (hs.fderiv_apply ℝ v)),
      integral_add (hg.integrable_smul_left_of_hasCompactSupport hw.continuous hs)
        (hg'.integrable_smul_left_of_hasCompactSupport hw.continuous hs), h w hw hs, h' w hw hs,
      neg_add]
  have hd : ∀ z v : ℂ, fderiv ℝ (fun u : ℂ => (u.im : ℂ) * I) z v = (v.im : ℂ) * I := by
    intro z v
    have hL : (fun u : ℂ => (u.im : ℂ) * I) =
        (imCLM.smulRight I : ℂ →L[ℝ] ℂ) := by ext u; simp
    rw [hL, ContinuousLinearMap.fderiv]
    simp
  refine ⟨_, _, hadd _ _ _ _ _ h1.1 (hasDistribDeriv_fderiv h2 1),
    hadd _ _ _ _ _ h1.2 (hasDistribDeriv_fderiv h2 I), fun K hK => ?_, ae_of_all _ fun z => ?_⟩
  · have : IsFiniteMeasure ((volume : Measure ℂ).restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    simp only [hd]
    refine ⟨MemLp.of_bound ?_ 2 (ae_of_all _ fun z => ?_), MemLp.of_bound ?_ 2
      (ae_of_all _ fun z => ?_)⟩
    · exact ((h1.1.2.1.aestronglyMeasurable.restrict).add aestronglyMeasurable_const)
    · by_cases h : z.re < 0 <;> simp [h]
    · exact aestronglyMeasurable_const.add aestronglyMeasurable_const
    · simp
  · simp only [hd]
    by_cases h : z.re < 0
    · simp [h]; norm_num
    · simp [h]

/-- The identity is the normalised solution of coefficient zero only. -/
theorem isNormalisedBeltramiHomeomorph_refl_iff (k : ℂ) :
    IsNormalisedBeltramiHomeomorph (fun _ => k) (Homeomorph.refl (OnePoint ℂ)) ↔ k = 0 := by
  constructor
  · rintro ⟨-, -, -, -, g, hg, hs⟩
    have : g = fun z => z := funext fun z => (OnePoint.coe_injective (hg z)).symm
    rw [this] at hs
    exact (isBeltramiSolution_id_iff k).1 hs
  · rintro rfl
    exact ⟨rfl, rfl, rfl, fun x _ _ => isOrientationPreservingAt_id x, fun z => z, fun _ => rfl,
      (isBeltramiSolution_id_iff 0).2 rfl⟩

/-- Orientation matters: `(z + 2 z̄) / 3` fixes `0`, `1`, `∞` and solves the equation with
coefficient `2`, but reverses orientation, so a homeomorphism extending it is not normalised. -/
theorem not_isNormalisedBeltramiHomeomorph_reversing :
    ∀ f : OnePoint ℂ ≃ₜ OnePoint ℂ,
      (∀ z : ℂ, f (z : OnePoint ℂ) = (((z + 2 * conj z) / 3 : ℂ) : OnePoint ℂ)) →
        ¬ IsNormalisedBeltramiHomeomorph (fun _ => (2 : ℂ)) f := by
  intro f hf h
  have e : (fun z : ℂ => (z + 2 * conj z) / 3) = affine (1 / 3) (2 / 3) := by
    ext z; rw [affine_apply]; ring
  refine not_isOrientationPreservingAt_of_hasFDerivAt ((affine (1 / 3) (2 / 3)).hasFDerivAt (x := 0))
    ?_ ((h.2.2.2.1 0 _ (hf 0)).congr (Eventually.of_forall fun u => ?_))
  · rw [det_affine]; norm_num [normSq_div, normSq_ofNat]
  · simpa [hf] using congrFun e u

/-- Such a homeomorphism exists, and it solves the equation. -/
theorem exists_reversing :
    IsBeltramiSolution (fun _ => (2 : ℂ)) (fun z => (z + 2 * conj z) / 3) ∧
      ∃ f : OnePoint ℂ ≃ₜ OnePoint ℂ,
        ∀ z : ℂ, f (z : OnePoint ℂ) = (((z + 2 * conj z) / 3 : ℂ) : OnePoint ℂ) := by
  have e : (fun z : ℂ => (z + 2 * conj z) / 3) = affine (1 / 3) (2 / 3) := by
    ext z; rw [affine_apply]; ring
  refine ⟨?_, normalisedAffine 2 (by norm_num), fun z => ?_⟩
  · rw [e]
    exact (isBeltramiSolution_affine_iff _ _ _).2 (ae_of_all _ fun _ => by norm_num)
  · rw [normalisedAffine_coe, affine_apply]
    congr 1
    ring

/-- Normalisation at `1` matters: doubling solves the equation with coefficient zero, preserves
orientation and fixes `0` and `∞`, but is not normalised. -/
theorem not_isNormalisedBeltramiHomeomorph_double :
    IsBeltramiSolution 0 (fun z => 2 * z) ∧ ¬ IsNormalisedBeltramiHomeomorph 0
      (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).onePointCongr := by
  refine ⟨(isBeltramiSolution_zero_iff (by fun_prop)).2 (by fun_prop), fun h => ?_⟩
  have := OnePoint.coe_injective h.2.1
  norm_num at this

/-- Normalisation at `0` matters: `(z + 1) / 2` solves the equation with coefficient zero and
fixes `1` and `∞`, but is not normalised. -/
theorem not_isNormalisedBeltramiHomeomorph_midpoint :
    IsBeltramiSolution 0 (fun z => 2⁻¹ * z + 2⁻¹) ∧ ¬ IsNormalisedBeltramiHomeomorph 0
      ((Homeomorph.mulLeft₀ (2⁻¹ : ℂ) (inv_ne_zero two_ne_zero)).trans
        (Homeomorph.addRight (2⁻¹ : ℂ))).onePointCongr := by
  refine ⟨(isBeltramiSolution_zero_iff (by fun_prop)).2 (by fun_prop), fun h => ?_⟩
  have := OnePoint.coe_injective h.1
  norm_num at this

end Complex.BeltramiEquation.Sanity

end
