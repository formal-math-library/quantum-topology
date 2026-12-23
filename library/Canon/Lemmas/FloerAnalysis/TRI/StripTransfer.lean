/-
Transfer of sections of the strip by holomorphic changes of variable and cutoffs.
-/
import Canon.FloerAnalysis.SobolevStrip
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.TRI.WeakChangeOfVariable
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Transfer of sections of the strip

A polygon with punctures is covered by copies of the strip, and a section is moved from one copy to
another by a biholomorphism `T` of the open strip and a cutoff `H`: `ξ ↦ H · (ξ ∘ T)`.  On the
jets `(v, ∂ₛv, ∂ₜv)` this is the pointwise map `jetPull` of this file.  When `T` is continuous up to
the edges on the support of `H` and carries them into the edges, the space of maps of class
`W^{1,p}` with values in a fixed subspace on both edges is preserved.

## Main results

* `FloerAnalysis.jetPull`, `FloerAnalysis.jetPull_comp`: the map on jets and the chain rule.
* `FloerAnalysis.mem_sobolevSpace_transfer`, `FloerAnalysis.mem_stripBoundarySpace_transfer`: the
  transfer preserves the spaces.
-/

open MeasureTheory Set Function Filter Topology HeegaardFloer
open scoped ContDiff ENNReal

noncomputable section

namespace FloerAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The action on jets `(v, a, b)` of a holomorphic change of variable with complex derivative `c`
followed by multiplication by a function with value `h` and differential `L`. -/
def jetPull (h : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (c : ℂ) : (V × V × V) →L[ℝ] V × V × V :=
  let v := ContinuousLinearMap.fst ℝ V (V × V)
  let a := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let b := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  (h • v).prod (((h * c.re) • a + (h * c.im) • b + L (1, 0) • v).prod
    ((-(h * c.im)) • a + (h * c.re) • b + L (0, 1) • v))

/-- The value of the action on jets. -/
@[simp]
theorem jetPull_apply (h : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (c : ℂ) (j : V × V × V) :
    jetPull h L c j = (h • j.1, (h * c.re) • j.2.1 + (h * c.im) • j.2.2 + L (1, 0) • j.1,
      (-(h * c.im)) • j.2.1 + (h * c.re) • j.2.2 + L (0, 1) • j.1) := rfl

/-- Multiplication by a complex number, on pairs of real numbers. -/
def planeMul (c : ℂ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  Complex.equivRealProdCLM.toContinuousLinearMap.comp
    (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).comp
      Complex.equivRealProdCLM.symm.toContinuousLinearMap)

/-- The value of multiplication by a complex number on pairs. -/
@[simp]
theorem planeMul_apply (c : ℂ) (x : ℝ × ℝ) :
    planeMul c x = (x.1 * c.re - x.2 * c.im, x.1 * c.im + x.2 * c.re) := by
  obtain ⟨a, b⟩ := x
  simp [planeMul, Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_symm_apply]

/-- **The chain rule on jets.**  A change of variable with cutoff after another one is the change
of variable with the composed derivative and the product of the cutoffs. -/
theorem jetPull_comp (h h' : ℝ) (L L' : ℝ × ℝ →L[ℝ] ℝ) (c c' : ℂ) :
    (jetPull (V := V) h L c).comp (jetPull h' L' c') =
      jetPull (h * h') (h • L'.comp (planeMul c) + h' • L) (c * c') := by
  refine ContinuousLinearMap.ext fun j => ?_
  have e : ∀ x : ℝ × ℝ, L' x = x.1 * L' (1, 0) + x.2 * L' (0, 1) := fun x => by
    conv_lhs => rw [show x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) by simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [ContinuousLinearMap.comp_apply, jetPull_apply, Complex.mul_re, Complex.mul_im,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul, smul_add, smul_smul]
  rw [e (planeMul c (1, 0)), e (planeMul c (0, 1))]
  simp only [planeMul_apply, one_mul, zero_mul, sub_zero, add_zero, zero_sub, zero_add]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> module

/-- The action on jets is bounded by the sizes of its data. -/
theorem norm_jetPull_le (h : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (c : ℂ) :
    ‖jetPull (V := V) h L c‖ ≤ |h| + 2 * (|h| * ‖c‖) + ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j => ?_
  have hv : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have ha : ‖j.2.1‖ ≤ ‖j‖ := (norm_fst_le j.2).trans (norm_snd_le j)
  have hb : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  have hre := Complex.abs_re_le_norm c
  have him := Complex.abs_im_le_norm c
  have hL : ∀ x : ℝ × ℝ, ‖x‖ ≤ 1 → |L x| ≤ ‖L‖ := fun x hx => L.unit_le_opNorm x hx
  rw [jetPull_apply]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (by nlinarith [norm_nonneg L, norm_nonneg c, abs_nonneg h]) hv (norm_nonneg _)
      (by positivity)
  · refine (norm_add₃_le).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |h| * |c.re| * ‖j.2.1‖ + |h| * |c.im| * ‖j.2.2‖ + |L (1, 0)| * ‖j.1‖
        ≤ |h| * ‖c‖ * ‖j‖ + |h| * ‖c‖ * ‖j‖ + ‖L‖ * ‖j‖ := by
          gcongr
          exact hL _ (by simp [Prod.norm_def])
      _ ≤ _ := by nlinarith [norm_nonneg j, abs_nonneg h]
  · refine (norm_add₃_le).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
    calc |h| * |c.im| * ‖j.2.1‖ + |h| * |c.re| * ‖j.2.2‖ + |L (0, 1)| * ‖j.1‖
        ≤ |h| * ‖c‖ * ‖j‖ + |h| * ‖c‖ * ‖j‖ + ‖L‖ * ‖j‖ := by
          gcongr
          exact hL _ (by simp [Prod.norm_def])
      _ ≤ _ := by nlinarith [norm_nonneg j, abs_nonneg h]

/-- The open strip in `ℂ`. -/
def complexStrip : Set ℂ :=
  {z | z.re ∈ Ioo (0 : ℝ) 1}

/-- The open strip is open. -/
theorem isOpen_complexStrip : IsOpen complexStrip :=
  isOpen_Ioo.preimage Complex.continuous_re

/-- A map of the complex plane as a map of pairs of real numbers. -/
def holoMap (T : ℂ → ℂ) (x : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (T (Complex.equivRealProdCLM.symm x))

/-- The interior of the strip consists of the points of the open strip. -/
theorem mem_interior_strip_iff {x : ℝ × ℝ} :
    x ∈ interior strip ↔ Complex.equivRealProdCLM.symm x ∈ complexStrip := by
  simp [strip, interior_prod_eq, complexStrip, Complex.equivRealProdCLM_symm_apply]

/-- The strip and its interior differ by a null set. -/
theorem interior_strip_ae_eq : (interior strip : Set (ℝ × ℝ)) =ᵐ[volume] strip :=
  interior_ae_eq_of_null_frontier (by
    rw [strip, frontier_prod_univ_eq, frontier_Icc zero_le_one, Measure.volume_eq_prod,
      Measure.prod_prod, (Set.toFinite _).measure_zero volume, zero_mul])

/-- Almost every point of the strip is an interior point. -/
theorem ae_restrict_mem_interior :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x ∈ interior strip := by
  rw [← Measure.restrict_congr_set interior_strip_ae_eq]
  exact ae_restrict_mem isOpen_interior.measurableSet

variable [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [NormedSpace ℝ V] [CompleteSpace V] in
/-- A map of class `L^p` on the strip, read in `ℂ`, is locally integrable on the open strip. -/
theorem locallyIntegrableOn_complexStrip {f : ℝ × ℝ → V} (hf : MemLp f p (volume.restrict strip)) :
    LocallyIntegrableOn (fun q : ℂ => f (Complex.equivRealProdCLM q)) complexStrip := by
  rw [locallyIntegrableOn_iff isOpen_complexStrip.isLocallyClosed]
  intro K hK hKc
  have hsub : Complex.equivRealProdCLM '' K ⊆ strip := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨Ioo_subset_Icc_self (hK hz), trivial⟩
  have hKc' : IsCompact (Complex.equivRealProdCLM '' K) :=
    hKc.image Complex.equivRealProdCLM.continuous
  have h : IntegrableOn f (Complex.equivRealProdCLM '' K) := by
    have h0 := (hf.locallyIntegrable Fact.out).integrableOn_isCompact hKc'
    rw [IntegrableOn, Measure.restrict_restrict_of_subset hsub] at h0
    exact h0
  have h' := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).2 h
  refine (h'.mono_set fun z hz => ⟨z, hz, rfl⟩).congr_fun (fun z _ => rfl) hKc.measurableSet

/-- The weak derivatives on the strip as integration by parts against test functions on `ℂ`. -/
theorem integral_fderiv_smul_eq_neg {f g : ℝ × ℝ → V} {v : ℝ × ℝ}
    (h : HasWeakPartial strip v f g) (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ complexStrip) :
    ∫ q, fderiv ℝ φ q (Complex.equivRealProdCLM.symm v) • f (Complex.equivRealProdCLM q) =
      -∫ q, φ q • g (Complex.equivRealProdCLM q) := by
  set e := Complex.equivRealProdCLM
  set w : ℝ × ℝ → ℝ := fun x => φ (e.symm x)
  have hw : ContDiff ℝ ∞ w := hφ.comp e.symm.contDiff
  have hwc : HasCompactSupport w := hc.comp_homeomorph e.symm.toHomeomorph
  have hsub : tsupport w ⊆ interior strip := fun x hx =>
    mem_interior_strip_iff.2 (hs (tsupport_comp_subset_preimage φ e.symm.continuous hx))
  obtain ⟨-, -, he⟩ := h w hw hwc hsub
  have hd : ∀ x, fderiv ℝ w x v = fderiv ℝ φ (e.symm x) (e.symm v) := fun x => by
    rw [show fderiv ℝ w x = _ from ((hφ.differentiable (by simp) _).hasFDerivAt.comp x
      e.symm.toContinuousLinearMap.hasFDerivAt).fderiv]
    rfl
  have hz : ∀ x ∉ strip, w x = 0 ∧ fderiv ℝ w x v = 0 := fun x hx => by
    have hx' : x ∉ tsupport w := fun h => hx (interior_subset (hsub h))
    exact ⟨image_eq_zero_of_notMem_tsupport hx', by simp [fderiv_of_notMem_tsupport ℝ hx']⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hz x hx).1],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hz x hx).2]] at he
  have ht : ∀ F : ℝ × ℝ → V, ∫ q : ℂ, F (e q) = ∫ x, F x := fun F =>
    Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding F
  have h₁ := ht fun x => fderiv ℝ w x v • f x
  have h₂ := ht fun x => w x • g x
  simp only [hd, w, e.symm_apply_apply] at h₁ h₂
  rw [h₁, h₂]
  simp only [hd, w] at he
  rw [he, neg_neg]

omit [CompleteSpace V] in
/-- A locally integrable map stays so under a biholomorphism of the open strip. -/
theorem locallyIntegrableOn_comp_holomorphic {T S : ℂ → ℂ} (hT : DifferentiableOn ℂ T complexStrip)
    (hS : DifferentiableOn ℂ S complexStrip) (hTm : MapsTo T complexStrip complexStrip)
    (hST : LeftInvOn S T complexStrip) {f : ℂ → V}
    (hf : LocallyIntegrableOn f complexStrip) :
    LocallyIntegrableOn (fun q => f (T q)) complexStrip := by
  rw [locallyIntegrableOn_iff isOpen_complexStrip.isLocallyClosed]
  intro K hK hKc
  have hdT : ∀ z ∈ complexStrip, HasDerivAt T (deriv T z) z := fun z hz =>
    ((hT z hz).differentiableAt (isOpen_complexStrip.mem_nhds hz)).hasDerivAt
  have hne : ∀ z ∈ complexStrip, deriv T z ≠ 0 := fun z hz h0 => by
    have hS' : HasDerivAt S (deriv S (T z)) (T z) :=
      ((hS _ (hTm hz)).differentiableAt (isOpen_complexStrip.mem_nhds (hTm hz))).hasDerivAt
    have := (hS'.comp z (hdT z hz)).unique ((hasDerivAt_id z).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_complexStrip.mem_nhds hz) fun r hr => hST hr))
    simp [h0] at this
  have hi : IntegrableOn f (T '' K) := hf.integrableOn_compact_subset
    ((hTm.mono_left hK).image_subset) (hKc.image_of_continuousOn (hT.continuousOn.mono hK))
  have hi' := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hKc.measurableSet
    (fun z hz => ((hdT z (hK hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    (hST.injOn.mono hK) f).1 hi
  have hc : ContinuousOn (fun z => (Complex.normSq (deriv T z))⁻¹) K :=
    (Complex.continuous_normSq.comp_continuousOn
      ((hT.deriv isOpen_complexStrip).continuousOn.mono hK)).inv₀ fun z hz =>
        (Complex.normSq_pos.2 (hne z (hK hz))).ne'
  refine (hi'.continuousOn_smul hc hKc).congr_fun (fun z hz => ?_) hKc.measurableSet
  simp only [det_mul_complex, abs_of_nonneg (Complex.normSq_nonneg _), smul_smul]
  rw [inv_mul_cancel₀ (Complex.normSq_pos.2 (hne z (hK hz))).ne', one_smul]

/-- The weak derivative along `v` of a transferred map; the cutoff need only be smooth inside the
strip. -/
theorem hasWeakPartial_transfer {f g₁ g₂ : ℝ × ℝ → V}
    (hf : MemLp f p (volume.restrict strip)) (hg₁ : MemLp g₁ p (volume.restrict strip))
    (hg₂ : MemLp g₂ p (volume.restrict strip)) (h₁ : HasWeakPartial strip (1, 0) f g₁)
    (h₂ : HasWeakPartial strip (0, 1) f g₂) {T S : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T complexStrip) (hS : DifferentiableOn ℂ S complexStrip)
    (hTm : MapsTo T complexStrip complexStrip) (hSm : MapsTo S complexStrip complexStrip)
    (hST : LeftInvOn S T complexStrip) (hTS : LeftInvOn T S complexStrip) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ H (interior strip)) {u uv : ℝ × ℝ → V}
    (hu : MemLp u p (volume.restrict strip))
    (huv : MemLp uv p (volume.restrict strip)) (v : ℝ × ℝ)
    (he : u =ᵐ[volume.restrict strip] fun x => H x • f (holoMap T x))
    (hev : uv =ᵐ[volume.restrict strip] fun x =>
      (H x * (Complex.equivRealProdCLM.symm v * deriv T (Complex.equivRealProdCLM.symm x)).re) •
          g₁ (holoMap T x) +
        (H x * (Complex.equivRealProdCLM.symm v * deriv T (Complex.equivRealProdCLM.symm x)).im) •
          g₂ (holoMap T x) + fderiv ℝ H x v • f (holoMap T x)) :
    HasWeakPartial strip v u uv := by
  refine hasWeakPartial_of_memLp hu huv fun w hw hc hs => ?_
  set e := Complex.equivRealProdCLM with hedef
  set φ : ℂ → ℝ := fun q => w (e q) * H (e q)
  have hwH : ContDiff ℝ ∞ fun x => w x * H x := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ interior strip
    · exact hw.contDiffAt.mul (hH.contDiffAt (isOpen_interior.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)] with y hy
      simp [hy]
  have hφ : ContDiff ℝ ∞ φ := hwH.comp e.contDiff
  have hφs : tsupport φ ⊆ e ⁻¹' tsupport w :=
    (tsupport_comp_subset_preimage (fun x => w x * H x) e.continuous).trans
      (preimage_mono tsupport_mul_subset_left)
  have hφc : HasCompactSupport φ :=
    (hc.comp_homeomorph e.toHomeomorph).of_isClosed_subset (isClosed_tsupport _) (by
      refine closure_mono fun q hq => ?_
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, φ] at hq
      exact hq.1)
  have hφU : tsupport φ ⊆ complexStrip := fun q hq => by
    have := mem_interior_strip_iff.1 (hs (hφs hq))
    rwa [e.symm_apply_apply] at this
  have hi₁ := integral_fderiv_smul_eq_neg h₁
  have hi₂ := integral_fderiv_smul_eq_neg h₂
  simp only [show Complex.equivRealProdCLM.symm (1, 0) = (1 : ℂ) by
      simp [Complex.equivRealProdCLM_symm_apply],
    show Complex.equivRealProdCLM.symm (0, 1) = Complex.I by
      simp [Complex.equivRealProdCLM_symm_apply]] at hi₁ hi₂
  have key := weakPartial_comp_holomorphic isOpen_complexStrip isOpen_complexStrip hT hS hTm hSm
    hST hTS
    (locallyIntegrableOn_complexStrip hf) (locallyIntegrableOn_complexStrip hg₁)
    (locallyIntegrableOn_complexStrip hg₂) hi₁ hi₂ (e.symm v) hφ hφc hφU
  set P : ℝ × ℝ → V := fun x => f (holoMap T x)
  set Q : ℝ × ℝ → V := fun x => (e.symm v * deriv T (e.symm x)).re • g₁ (holoMap T x) +
    (e.symm v * deriv T (e.symm x)).im • g₂ (holoMap T x)
  have hd : ∀ x, fderiv ℝ φ (e.symm x) (e.symm v) =
      fderiv ℝ w x v * H x + w x * fderiv ℝ H x v := fun x => by
    have h1 := (hwH.differentiable (by simp) x).hasFDerivAt
    rw [← e.apply_symm_apply x] at h1
    rw [show fderiv ℝ φ (e.symm x) = _ from (h1.comp (e.symm x)
      e.toContinuousLinearMap.hasFDerivAt).fderiv]
    by_cases hx : x ∈ interior strip
    · simp [fderiv_fun_mul (hw.differentiable (by simp) x)
        ((hH.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by simp))]
      ring
    · have h0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)
      have h2 : (fun x => w x * H x) =ᶠ[𝓝 x] fun _ => 0 := h0.mono fun y hy => by simp [hy]
      simp [h2.fderiv_eq, h0.fderiv_eq, h0.eq_of_nhds]
  have ht : ∀ F : ℝ × ℝ → V, ∫ q : ℂ, F (e q) = ∫ x, F x := fun F =>
    Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding F
  have hk : ∫ x, (fderiv ℝ w x v * H x + w x * fderiv ℝ H x v) • P x =
      -∫ x, (w x * H x) • Q x := by
    rw [← ht, ← ht]
    refine Eq.trans (integral_congr_ae (.of_forall fun q => ?_))
      (key.trans (congrArg Neg.neg (integral_congr_ae (.of_forall fun q => ?_))))
    · simp only [P, holoMap, ← hedef, e.symm_apply_apply]
      rw [← hd, e.symm_apply_apply]
    · simp only [Q, φ, holoMap, ← hedef, e.symm_apply_apply]
  have hsupp : ∀ x ∉ strip, w x = 0 ∧ fderiv ℝ w x v = 0 := fun x hx => by
    have hx' : x ∉ tsupport w := fun h => hx (interior_subset (hs h))
    exact ⟨image_eq_zero_of_notMem_tsupport hx', by simp [fderiv_of_notMem_tsupport ℝ hx']⟩
  have iu : IntegrableOn (fun x => fderiv ℝ w x v • u x) strip :=
    integrableOn_smul_of_memLp ((hw.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply (𝕜 := ℝ) v) hu
  have iuv : IntegrableOn (fun x => w x • uv x) strip :=
    integrableOn_smul_of_memLp hw.continuous hc huv
  have hint : ∀ {F : ℝ × ℝ → V} {Φ : ℝ × ℝ → ℝ}, Continuous Φ → (∀ x ∉ tsupport w, Φ x = 0) →
      LocallyIntegrableOn (fun q : ℂ => F (e q)) complexStrip → Integrable fun x => Φ x • F x := by
    intro F Φ hΦ h0 hF
    refine (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).1 ?_
    exact integrable_smul_of_support_subset (Φ := fun q => Φ (e q))
      (K := e ⁻¹' tsupport w) (hc.comp_homeomorph e.toHomeomorph |>.isCompact.of_isClosed_subset
        ((isClosed_tsupport w).preimage e.continuous) (by
          rw [show e ⁻¹' tsupport w = tsupport fun q => w (e q) from
            (e.toHomeomorph.preimage_closure _)]
          exact subset_rfl))
      (fun q hq => by
        have := mem_interior_strip_iff.1 (hs hq)
        rwa [e.symm_apply_apply] at this)
      (hΦ.comp e.continuous) (fun q hq => h0 _ hq) hF
  have hcd : ContinuousOn (deriv T) complexStrip := (hT.deriv isOpen_complexStrip).continuousOn
  have hdT : ∀ z ∈ complexStrip, HasDerivAt T (deriv T z) z := fun z hz =>
    ((hT z hz).differentiableAt (isOpen_complexStrip.mem_nhds hz)).hasDerivAt
  have hlP : LocallyIntegrableOn (fun q : ℂ => P (e q)) complexStrip := by
    simpa [P, holoMap, ← hedef] using
      locallyIntegrableOn_comp_holomorphic hT hS hTm hST (locallyIntegrableOn_complexStrip hf)
  have hlQ : LocallyIntegrableOn (fun q : ℂ => Q (e q)) complexStrip := by
    have l₁ := locallyIntegrableOn_comp_holomorphic hT hS hTm hST
      (locallyIntegrableOn_complexStrip hg₁)
    have l₂ := locallyIntegrableOn_comp_holomorphic hT hS hTm hST
      (locallyIntegrableOn_complexStrip hg₂)
    have c₁ : ContinuousOn (fun z => (e.symm v * deriv T z).re) complexStrip :=
      Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hcd)
    have c₂ : ContinuousOn (fun z => (e.symm v * deriv T z).im) complexStrip :=
      Complex.continuous_im.comp_continuousOn (continuousOn_const.mul hcd)
    simpa [Q, holoMap, ← hedef, Pi.add_def] using!
      (l₁.continuousOn_smul isOpen_complexStrip.isLocallyClosed c₁).add
        (l₂.continuousOn_smul isOpen_complexStrip.isLocallyClosed c₂)
  have hdw : ∀ x ∉ tsupport w, w x = 0 ∧ fderiv ℝ w x v = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, by simp [fderiv_of_notMem_tsupport ℝ hx]⟩
  have cwH : Continuous fun x => fderiv ℝ w x v * H x + w x * fderiv ℝ H x v := by
    simp only [← hd]
    exact ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).comp e.symm.continuous
  have hQ : Integrable fun x => (w x * H x) • Q x :=
    hint hwH.continuous (fun x hx => by simp [(hdw x hx).1]) hlQ
  have hP : Integrable fun x => (fderiv ℝ w x v * H x + w x * fderiv ℝ H x v) • P x :=
    hint cwH
      (fun x hx => by simp [(hdw x hx).1, (hdw x hx).2]) hlP
  have hsum : ∫ x in strip, (w x • uv x + fderiv ℝ w x v • u x) = 0 := by
    have hae : (fun x => w x • uv x + fderiv ℝ w x v • u x) =ᵐ[volume.restrict strip]
        fun x => (w x * H x) • Q x + (fderiv ℝ w x v * H x + w x * fderiv ℝ H x v) • P x := by
      filter_upwards [he, hev] with x hx hxv
      simp only [hx, hxv, P, Q]
      module
    rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [(hsupp x hx).1, (hsupp x hx).2]]
    rw [integral_add hQ hP, hk, add_neg_cancel]
  rw [integral_add iuv iu] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- What holds almost everywhere on the strip holds almost everywhere at the points moved by a
biholomorphism of the open strip. -/
theorem ae_comp_holoMap {β : Type*} {T S : ℂ → ℂ} (hS : DifferentiableOn ℂ S complexStrip)
    (hTm : MapsTo T complexStrip complexStrip) (hST : LeftInvOn S T complexStrip) {f g : ℝ × ℝ → β}
    (h : f =ᵐ[volume.restrict strip] g) :
    ∀ᵐ x ∂volume.restrict strip, f (holoMap T x) = g (holoMap T x) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hnull : ∀ N : Set (ℝ × ℝ), N ⊆ interior strip → volume N = 0 →
      volume (holoMap S '' N) = 0 := fun N hN h0 => by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun x hx => ?_) h0
    have hx' := mem_interior_strip_iff.1 (hN hx)
    exact (Complex.equivRealProdCLM.differentiable.differentiableAt.comp x
      ((((hS _ hx').differentiableAt (isOpen_complexStrip.mem_nhds hx')).restrictScalars ℝ).comp x
        Complex.equivRealProdCLM.symm.differentiable.differentiableAt)).differentiableWithinAt
  obtain ⟨N, hNsub, hNm, hN⟩ : ∃ N, {x | ¬f x = g x} ⊆ N ∧ MeasurableSet N ∧
      (volume.restrict strip) N = 0 := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.restrict_apply hNm] at hN
  have h0 := hnull (N ∩ interior strip) inter_subset_right
    (measure_mono_null (inter_subset_inter_right _ interior_subset) hN)
  filter_upwards [ae_restrict_mem_interior,
    ae_restrict_of_ae (compl_mem_ae_iff.2 h0)] with x hx hx'
  by_contra hne
  refine hx' ⟨holoMap T x, ⟨hNsub hne, ?_⟩, ?_⟩
  · rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact hTm (mem_interior_strip_iff.1 hx)
  · simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [hST (mem_interior_strip_iff.1 hx), ContinuousLinearEquiv.apply_symm_apply]

/-- The jets transferred by a biholomorphism of the open strip and a cutoff that is smooth inside
the strip are again jets of Sobolev maps. -/
theorem mem_sobolevSpace_transfer {ξ η : Lp (V × V × V) p (volume.restrict strip)}
    (hξ : ξ ∈ sobolevSpace V strip p) {T S : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T complexStrip) (hS : DifferentiableOn ℂ S complexStrip)
    (hTm : MapsTo T complexStrip complexStrip) (hSm : MapsTo S complexStrip complexStrip)
    (hST : LeftInvOn S T complexStrip) (hTS : LeftInvOn T S complexStrip) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ H (interior strip))
    (he : ∀ᵐ x ∂volume.restrict strip, η x = jetPull (H x) (fderiv ℝ H x)
      (deriv T (Complex.equivRealProdCLM.symm x)) (ξ (holoMap T x))) :
    η ∈ sobolevSpace V strip p := by
  obtain ⟨h₁, h₂⟩ := hξ
  have hm : ∀ (ζ : Lp (V × V × V) p (volume.restrict strip)) (L : (V × V × V) →L[ℝ] V),
      MemLp (fun x => L (ζ x)) p (volume.restrict strip) := fun ζ L => L.comp_memLp' (Lp.memLp ζ)
  set P₁ := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  set P₂ := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  set P₀ := ContinuousLinearMap.fst ℝ V (V × V)
  have main : ∀ (v : ℝ × ℝ) (L : (V × V × V) →L[ℝ] V),
      (∀ᵐ x ∂volume.restrict strip, L (η x) =
        (H x * (Complex.equivRealProdCLM.symm v *
            deriv T (Complex.equivRealProdCLM.symm x)).re) • (ξ (holoMap T x)).2.1 +
          (H x * (Complex.equivRealProdCLM.symm v *
            deriv T (Complex.equivRealProdCLM.symm x)).im) • (ξ (holoMap T x)).2.2 +
          fderiv ℝ H x v • (ξ (holoMap T x)).1) →
      HasWeakPartial strip v (fun x => (η x).1) (fun x => L (η x)) := fun v L hL =>
    hasWeakPartial_transfer (hm ξ P₀) (hm ξ P₁) (hm ξ P₂) h₁ h₂ hT hS hTm hSm hST hTS
      hH (hm η P₀) (hm η L) v (he.mono fun x hx => by simp [hx, P₀]) hL
  refine ⟨main (1, 0) P₁ (he.mono fun x hx => ?_), main (0, 1) P₂ (he.mono fun x hx => ?_)⟩
  · simp [P₁, hx, Complex.equivRealProdCLM_symm_apply]
  · simp [P₂, hx, Complex.equivRealProdCLM_symm_apply]

/-- **Transfer.**  For a biholomorphism `T` of the open strip, continuous up to the edges on an
open set `O` containing the support of the cutoff `H` in the strip and carrying edge points into
the edges, the class of `H · (ξ ∘ T)` with its jet is again in the space. -/
theorem mem_stripBoundarySpace_transfer {R : Submodule ℝ V}
    {ξ η : Lp (V × V × V) p (volume.restrict strip)}
    (hξ : ξ ∈ stripBoundarySpace (fun _ => R) (fun _ => R) p) {T S : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T complexStrip) (hS : DifferentiableOn ℂ S complexStrip)
    (hTm : MapsTo T complexStrip complexStrip) (hSm : MapsTo S complexStrip complexStrip)
    (hST : LeftInvOn S T complexStrip) (hTS : LeftInvOn T S complexStrip) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hTc : ContinuousOn (holoMap T) (O ∩ strip))
    (hTst : MapsTo (holoMap T) (O ∩ strip) strip)
    (hTe : ∀ x ∈ O ∩ strip, x.1 = 0 ∨ x.1 = 1 → (holoMap T x).1 = 0 ∨ (holoMap T x).1 = 1)
    {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hHO : tsupport H ∩ strip ⊆ O)
    (he : ∀ᵐ x ∂volume.restrict strip, η x = jetPull (H x) (fderiv ℝ H x)
      (deriv T (Complex.equivRealProdCLM.symm x)) (ξ (holoMap T x))) :
    η ∈ stripBoundarySpace (fun _ => R) (fun _ => R) p := by
  obtain ⟨hξ₀, u, hu, hue, hub⟩ := hξ
  change ContinuousOn u strip at hu
  change _ =ᵐ[volume.restrict strip] _ at hue
  refine ⟨mem_sobolevSpace_transfer hξ₀ hT hS hTm hSm hST hTS hH.contDiffOn he,
    (O ∩ strip).indicator fun x => H x • u (holoMap T x), ?_, ?_, fun t => ?_⟩
  · show ContinuousOn _ strip
    intro x hx
    by_cases hxO : x ∈ O
    · refine ((hH.continuous.continuousWithinAt.smul
        ((hu _ (hTst ⟨hxO, hx⟩)).comp (hTc x ⟨hxO, hx⟩) hTst)).congr
        (fun y hy => indicator_of_mem hy _)
          (indicator_of_mem (s := O ∩ strip) (And.intro hxO hx) _)).mono_of_mem_nhdsWithin
          ?_
      exact inter_mem (nhdsWithin_le_nhds (hO.mem_nhds hxO)) self_mem_nhdsWithin
    · have h0 : H =ᶠ[𝓝 x] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => hxO (hHO ⟨h, hx⟩)
      have hz : ∀ y, H y = 0 → (O ∩ strip).indicator (fun x => H x • u (holoMap T x)) y = 0 :=
        fun y hy => by
          by_cases hym : y ∈ O ∩ strip
          · rw [indicator_of_mem hym, hy, zero_smul]
          · rw [indicator_of_notMem hym]
      refine (continuousWithinAt_const (b := (0 : V))).congr_of_eventuallyEq
        ((h0.filter_mono nhdsWithin_le_nhds).mono fun y hy => hz y hy) (hz x h0.eq_of_nhds)
  · show (fun x => (η x).1) =ᵐ[volume.restrict strip] _
    have hae : ∀ᵐ x ∂volume.restrict strip, H x ≠ 0 →
        x ∈ O ∩ strip ∧ (ξ (holoMap T x)).1 = u (holoMap T x) := by
      have hpull : ∀ᵐ x ∂volume.restrict strip, (ξ (holoMap T x)).1 = u (holoMap T x) :=
        ae_comp_holoMap hS hTm hST hue
      filter_upwards [hpull, ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)]
        with x hx hxs h0
      exact ⟨⟨hHO ⟨subset_closure h0, hxs⟩, hxs⟩, hx⟩
    filter_upwards [he, hae] with x hx hx'
    by_cases h0 : H x = 0
    · by_cases hxO : x ∈ O ∩ strip <;> simp [hx, h0, hxO]
    · rw [indicator_of_mem (hx' h0).1]
      simp [hx, (hx' h0).2]
  · have hedge : ∀ a : ℝ, a = 0 ∨ a = 1 →
        (O ∩ strip).indicator (fun x => H x • u (holoMap T x)) (a, t) ∈ R := fun a ha => by
      by_cases hm : (a, t) ∈ O ∩ strip
      · rw [indicator_of_mem hm]
        refine R.smul_mem _ ?_
        rcases hTe _ hm ha with h | h
        · have := (hub (holoMap T (a, t)).2).1
          rwa [← h] at this
        · have := (hub (holoMap T (a, t)).2).2
          rwa [← h] at this
      · rw [indicator_of_notMem hm]
        exact R.zero_mem
    exact ⟨hedge 0 (Or.inl rfl), hedge 1 (Or.inr rfl)⟩

end FloerAnalysis
