/-
Integration by parts on horizontal and vertical lines of the plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Integration by parts along the lines of the plane

For a function `φ (re z)` on the plane, with `φ` continuous on the line and differentiable off
`0` with a locally integrable derivative, the integral against a derivative of a test function is
computed line by line.

## Main results

* `PlaneSlice.integral_eq_integral_integral`: integrals over `ℂ` as iterated integrals.
* `PlaneSlice.integral_fderiv_one_smul_comp_re`, `PlaneSlice.integral_fderiv_I_smul_comp_re`:
  integration by parts for functions of the real part.
* `PlaneSlice.integral_fderiv_one_smul_halfPlane`: the jump of a half plane.
-/

open MeasureTheory Filter Set Topology
open scoped ContDiff

noncomputable section

namespace PlaneSlice

/-- The point of the plane with given coordinates. -/
def point (x y : ℝ) : ℂ := Complex.equivRealProdCLM.symm (x, y)

@[simp] theorem point_re (x y : ℝ) : (point x y).re = x := by simp [point]

@[simp] theorem point_im (x y : ℝ) : (point x y).im = y := by simp [point]

theorem point_eq_add (x y : ℝ) : point x y = (x : ℂ) + (y : ℂ) * Complex.I :=
  Complex.ext (by simp) (by simp)

/-- Transport of integrability from the plane to pairs of coordinates. -/
theorem integrable_point {h : ℂ → ℂ} (hh : Integrable h) :
    Integrable (fun p : ℝ × ℝ => h (point p.1 p.2)) ((volume : Measure ℝ).prod volume) := by
  have e := (Complex.volume_preserving_equiv_real_prod.symm _).integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding (g := h)
  rw [← Measure.volume_eq_prod]
  exact e.2 hh

/-- An integral over the plane, first along horizontal lines. -/
theorem integral_eq_integral_integral {h : ℂ → ℂ} (hh : Integrable h) :
    ∫ z, h z = ∫ y : ℝ, ∫ x : ℝ, h (point x y) := by
  rw [← (Complex.volume_preserving_equiv_real_prod.symm _).integral_comp' h,
    Measure.volume_eq_prod]
  exact integral_prod_symm _ (integrable_point hh)

/-- An integral over the plane, first along vertical lines. -/
theorem integral_eq_integral_integral_vertical {h : ℂ → ℂ} (hh : Integrable h) :
    ∫ z, h z = ∫ x : ℝ, ∫ y : ℝ, h (point x y) := by
  rw [← (Complex.volume_preserving_equiv_real_prod.symm _).integral_comp' h,
    Measure.volume_eq_prod]
  exact integral_prod _ (integrable_point hh)

/-- A locally integrable function of the real part is locally integrable on the plane. -/
theorem locallyIntegrable_comp_re {φ : ℝ → ℂ} (hφ : LocallyIntegrable φ volume) :
    LocallyIntegrable (fun z : ℂ => φ z.re) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  set A : Set ℝ := Complex.reCLM '' K
  set B : Set ℝ := Complex.imCLM '' K
  have hA : IsCompact A := hK.image Complex.reCLM.continuous
  have hB : IsCompact B := hK.image Complex.imCLM.continuous
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict B) :=
    isFiniteMeasure_restrict.2 hB.measure_lt_top.ne
  have h1 : Integrable (fun p : ℝ × ℝ => φ p.1)
      (((volume : Measure ℝ).restrict A).prod ((volume : Measure ℝ).restrict B)) :=
    (hφ.integrableOn_isCompact hA).comp_fst _
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
  have h2 : IntegrableOn (fun z : ℂ => φ z.re)
      (Complex.measurableEquivRealProd ⁻¹' (A ×ˢ B)) :=
    (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).2 h1
  refine h2.mono_set fun z hz => ?_
  simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod]
  exact ⟨⟨z, hz, rfl⟩, z, hz, rfl⟩

variable {w : ℂ → ℝ}

theorem hasDerivAt_horizontal (hw : ContDiff ℝ ∞ w) (x y : ℝ) :
    HasDerivAt (fun s => w (point s y)) (fderiv ℝ w (point x y) 1) x := by
  have hL : HasDerivAt (fun s : ℝ => point s y) 1 x := by
    simp only [point_eq_add]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
  exact ((hw.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt x hL

theorem hasDerivAt_vertical (hw : ContDiff ℝ ∞ w) (x y : ℝ) :
    HasDerivAt (fun s => w (point x s)) (fderiv ℝ w (point x y) Complex.I) y := by
  have hL : HasDerivAt (fun s : ℝ => point x s) Complex.I y := by
    simp only [point_eq_add]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
  exact ((hw.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt y hL

theorem continuous_fderiv_apply (hw : ContDiff ℝ ∞ w) (v : ℂ) :
    Continuous fun z => fderiv ℝ w z v :=
  (hw.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_line {h : ℂ → ℝ} (hs : HasCompactSupport h) (y : ℝ) :
    HasCompactSupport fun s => h (point s y) := by
  refine HasCompactSupport.intro (hs.isCompact.image Complex.reCLM.continuous) fun s hsK => ?_
  exact image_eq_zero_of_notMem_tsupport fun hm => hsK ⟨_, hm, point_re s y⟩

theorem hasCompactSupport_column {h : ℂ → ℝ} (hs : HasCompactSupport h) (x : ℝ) :
    HasCompactSupport fun s => h (point x s) := by
  refine HasCompactSupport.intro (hs.isCompact.image Complex.imCLM.continuous) fun s hsK => ?_
  exact image_eq_zero_of_notMem_tsupport fun hm => hsK ⟨_, hm, point_im x s⟩

theorem continuous_point_left (y : ℝ) : Continuous fun s => point s y :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)

theorem continuous_point_right (x : ℝ) : Continuous fun s => point x s :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)

theorem tendsto_zero_of_hasCompactSupport {h : ℝ → ℂ} (hs : HasCompactSupport h)
    {l : Filter ℝ} (hl : l ≤ cocompact ℝ) : Tendsto h l (𝓝 0) :=
  (tendsto_const_nhds.congr' (hs.isCompact.compl_mem_cocompact |> fun hm =>
    Filter.mem_of_superset hm fun _ hx => (image_eq_zero_of_notMem_tsupport hx).symm)).mono_left hl

/-- Integration by parts on the line, for a continuous function differentiable off `0`. -/
theorem integral_deriv_smul_line {W W' : ℝ → ℝ} (hW : ∀ x, HasDerivAt W (W' x) x)
    (hW' : Continuous W') (hs : HasCompactSupport W) (hs' : HasCompactSupport W')
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : LocallyIntegrable ψ volume)
    (hd : ∀ x : ℝ, x ≠ 0 → HasDerivAt φ (ψ x) x) :
    ∫ x, W' x • φ x = -∫ x, W x • ψ x := by
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun x => (hW x).continuousAt
  have h1 : Integrable fun x => W' x • φ x :=
    hφ.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hW' hs'
  have h2 : Integrable fun x => W x • ψ x :=
    hψ.integrable_smul_left_of_hasCompactSupport hWc hs
  have hF : HasCompactSupport fun x => W x • φ x := hs.smul_right
  have hder : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => W x • φ x) (W' x • φ x + W x • ψ x) x :=
    fun x hx => ((hW x).smul (hd x hx)).congr_deriv (add_comm _ _)
  have hl := integral_Iic_of_hasDerivAt_of_tendsto ((hWc.smul hφ).continuousWithinAt (x := 0))
    (fun x hx => hder x (ne_of_lt hx)) (h1.add h2).integrableOn
    (tendsto_zero_of_hasCompactSupport hF (atBot_le_cocompact))
  have hr := integral_Ioi_of_hasDerivAt_of_tendsto ((hWc.smul hφ).continuousWithinAt (x := 0))
    (fun x hx => hder x (ne_of_gt hx)) (h1.add h2).integrableOn
    (tendsto_zero_of_hasCompactSupport hF (atTop_le_cocompact))
  have hsum : ∫ x, (W' x • φ x + W x • ψ x) = 0 := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) (f := fun x => W' x • φ x + W x • ψ x)
      (h1.add h2).integrableOn (h1.add h2).integrableOn]
    simp only [Pi.smul_apply'] at hl hr
    rw [hl, hr]
    simp
  rw [integral_add h1 h2] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Integration by parts along `1` for a function of the real part. -/
theorem integral_fderiv_one_smul_comp_re (hw : ContDiff ℝ ∞ w) (hs : HasCompactSupport w)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : LocallyIntegrable ψ volume)
    (hd : ∀ x : ℝ, x ≠ 0 → HasDerivAt φ (ψ x) x) :
    ∫ z, fderiv ℝ w z 1 • φ z.re = -∫ z, w z • ψ z.re := by
  have hD := continuous_fderiv_apply hw 1
  have hDs : HasCompactSupport fun z => fderiv ℝ w z 1 := hs.fderiv_apply ℝ 1
  rw [integral_eq_integral_integral
      ((hφ.locallyIntegrable |> locallyIntegrable_comp_re).integrable_smul_left_of_hasCompactSupport
        hD hDs),
    integral_eq_integral_integral
      ((locallyIntegrable_comp_re hψ).integrable_smul_left_of_hasCompactSupport hw.continuous hs),
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simpa using integral_deriv_smul_line (fun x => hasDerivAt_horizontal hw x y)
    (hD.comp (continuous_point_left y)) (hasCompactSupport_line hs y)
    (hasCompactSupport_line hDs y) hφ hψ hd

/-- Integration by parts along `I` for a function of the real part: the derivative is zero. -/
theorem integral_fderiv_I_smul_comp_re (hw : ContDiff ℝ ∞ w) (hs : HasCompactSupport w)
    {φ : ℝ → ℂ} (hφ : LocallyIntegrable φ volume) :
    ∫ z, fderiv ℝ w z Complex.I • φ z.re = 0 := by
  have hD := continuous_fderiv_apply hw Complex.I
  have hDs : HasCompactSupport fun z => fderiv ℝ w z Complex.I := hs.fderiv_apply ℝ Complex.I
  rw [integral_eq_integral_integral_vertical
      ((locallyIntegrable_comp_re hφ).integrable_smul_left_of_hasCompactSupport hD hDs)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  have h0 : ∫ y : ℝ, fderiv ℝ w (point x y) Complex.I = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable (fun y => hasDerivAt_vertical hw x y)
      ((hD.comp (continuous_point_right x)).integrable_of_hasCompactSupport
        (hasCompactSupport_column hDs x))
      ((hw.continuous.comp (continuous_point_right x)).integrable_of_hasCompactSupport
        (hasCompactSupport_column hs x))
  simp only [Pi.zero_apply, point_re]
  rw [integral_smul_const, h0, zero_smul]

/-- The jump of a half plane: the derivative of a test function along `1`, integrated over the left
half plane, gives its integral over the imaginary axis. -/
theorem integral_fderiv_one_smul_halfPlane (hw : ContDiff ℝ ∞ w) (hs : HasCompactSupport w) :
    ∫ z, fderiv ℝ w z 1 • (Iio (0 : ℝ)).indicator (fun _ => (1 : ℂ)) z.re =
      ((∫ y : ℝ, w (point 0 y) : ℝ) : ℂ) := by
  have hD := continuous_fderiv_apply hw 1
  have hDs : HasCompactSupport fun z => fderiv ℝ w z 1 := hs.fderiv_apply ℝ 1
  have hi : LocallyIntegrable ((Iio (0 : ℝ)).indicator fun _ => (1 : ℂ)) volume :=
    (locallyIntegrable_const (1 : ℂ)).indicator measurableSet_Iio
  rw [integral_eq_integral_integral
      ((locallyIntegrable_comp_re hi).integrable_smul_left_of_hasCompactSupport hD hDs),
    ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hint := (hD.comp (continuous_point_left y)).integrable_of_hasCompactSupport
    (μ := volume) (hasCompactSupport_line hDs y)
  have hl : ∫ x in Iio (0 : ℝ), fderiv ℝ w (point x y) 1 = w (point 0 y) := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic]
    refine (integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hasDerivAt_horizontal hw x y)
      hint.integrableOn (m := 0) ?_).trans (sub_zero _)
    refine (tendsto_const_nhds.congr' ?_).mono_left atBot_le_cocompact
    exact Filter.mem_of_superset (hasCompactSupport_line hs y).isCompact.compl_mem_cocompact
      fun _ hx => (image_eq_zero_of_notMem_tsupport hx).symm
  simp only [point_re]
  rw [← hl, ← integral_complex_ofReal, ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Iio (0 : ℝ) <;> simp [hx]

end PlaneSlice
