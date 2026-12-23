/-
A lift with little energy is near the two families of lines through the crossing where it is
holomorphic.
-/
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckFrames
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.OpenImage
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Pinch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Values near the cross

Let `F` on the strip be as in `Pinch.dirichlet_eq`, real and imaginary on the edges, with
`∂F/∂s + i ∂F/∂t` of square integral `E`.  If `F` is holomorphic in the square of half side `r`
about a time and `E` is small against `r`, then at that time the real or the imaginary part of
`F` is within `η` of a multiple of `2π`: otherwise a frame of small values of
`(1 - cos re F) (1 - cos im F)` encloses a value, and with it more area than `F` has.

## Main results

* `FloerAnalysis.Pinch.exists_near_axes`: the statement.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology Real

noncomputable section

namespace FloerAnalysis.Pinch

/-- The product of `1 - cos` of the two parts: it vanishes on the lines `re, im ∈ 2πℤ` only. -/
def crossFunction (w : ℂ) : ℝ := (1 - Real.cos w.re) * (1 - Real.cos w.im)

/-- It is differentiable, with derivative of norm at most four. -/
theorem hasFDerivAt_crossFunction (w : ℂ) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt crossFunction L w ∧ ∀ ξ, |L ξ| ≤ 4 * ‖ξ‖ := by
  have hr : HasFDerivAt (fun w : ℂ => 1 - Real.cos w.re) (Real.sin w.re • Complex.reCLM) w := by
    simpa using ((Real.hasDerivAt_cos w.re).comp_hasFDerivAt w
      Complex.reCLM.hasFDerivAt).const_sub 1
  have hi : HasFDerivAt (fun w : ℂ => 1 - Real.cos w.im) (Real.sin w.im • Complex.imCLM) w := by
    simpa using ((Real.hasDerivAt_cos w.im).comp_hasFDerivAt w
      Complex.imCLM.hasFDerivAt).const_sub 1
  refine ⟨_, hr.mul hi, fun ξ => ?_⟩
  have hb : ∀ x : ℝ, |1 - Real.cos x| ≤ 2 := fun x =>
    abs_le.2 ⟨by linarith [Real.cos_le_one x], by linarith [Real.neg_one_le_cos x]⟩
  have hs : ∀ x y : ℝ, |(1 - Real.cos x) * (Real.sin y)| ≤ 2 := fun x y => by
    rw [abs_mul]
    nlinarith [hb x, Real.abs_sin_le_one y, abs_nonneg (1 - Real.cos x), abs_nonneg (Real.sin y)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Complex.reCLM_apply, Complex.imCLM_apply, ← mul_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul _ ξ.im, abs_mul _ ξ.re]
  nlinarith [hs w.re w.im, hs w.im w.re, Complex.abs_re_le_norm ξ, Complex.abs_im_le_norm ξ,
    abs_nonneg ξ.re, abs_nonneg ξ.im, norm_nonneg ξ,
    abs_nonneg ((1 - Real.cos w.re) * Real.sin w.im),
    abs_nonneg ((1 - Real.cos w.im) * Real.sin w.re)]

/-- The square `(η, 2π - η)²` moved by a vector of the lattice. -/
def cell (η : ℝ) (m n : ℤ) : Set ℂ :=
  Ioo (2 * π * m + η) (2 * π * (m + 1) - η) ×ℂ Ioo (2 * π * n + η) (2 * π * (n + 1) - η)

/-- A number farther than `η` from the multiples of `2π` has `1 - cos` at least `1 - cos η`. -/
theorem one_sub_cos_le {η x : ℝ} {m : ℤ} (hη : 0 ≤ η)
    (h : x ∈ Icc (2 * π * m + η) (2 * π * (m + 1) - η)) :
    1 - Real.cos η ≤ 1 - Real.cos x := by
  have hx : Real.cos x = Real.cos (x - m * (2 * π)) := (Real.cos_sub_int_mul_two_pi x m).symm
  rw [hx]
  rcases le_total (x - m * (2 * π)) π with hle | hle
  · linarith [Real.cos_le_cos_of_nonneg_of_le_pi hη hle (by linarith [h.1])]
  · rw [← Real.cos_two_pi_sub (x - m * (2 * π))]
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := η) (y := 2 * π - (x - m * (2 * π))) hη
      (by linarith) (by linarith [h.2])
    linarith

/-- A cell stays away from the zeros of `crossFunction`. -/
theorem le_crossFunction_of_mem_cell {η : ℝ} (hη : 0 ≤ η) {m n : ℤ} {w : ℂ}
    (hw : w ∈ cell η m n) : (1 - Real.cos η) ^ 2 ≤ crossFunction w := by
  have hr := one_sub_cos_le hη (Ioo_subset_Icc_self hw.1)
  have hi := one_sub_cos_le hη (Ioo_subset_Icc_self hw.2)
  have h0 : 0 ≤ 1 - Real.cos η := by linarith [Real.cos_le_one η]
  rw [sq, crossFunction]
  exact mul_le_mul hr hi h0 (h0.trans hr)

variable {F : ℝ × ℝ → ℂ} {P : Set (ℝ × ℝ)}

/-- **Values near the cross.** -/
theorem exists_near_axes (hPf : P.Finite) (hPO : P ⊆ openStrip)
    (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsm : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Pᶜ))
    (h₀ : ∀ t : ℝ, (F (0, t)).im = 0) (h₁ : ∀ t : ℝ, (F (1, t)).re = 0)
    {M : ℝ} (hM : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F q‖ ≤ M)
    (hfin : ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≠ ⊤) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∫⁻ q in openStrip, ENNReal.ofReal (‖partialS F q + Complex.I * partialT F q‖ ^ 2) ≤
      ENNReal.ofReal E)
    {η : ℝ} (hη : 0 < η) (hηπ : η < π) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hEr : 256 * E < r * (1 - Real.cos η) ^ 4) (hEU : E < (2 * π - 2 * η) ^ 2)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hol : ∀ q ∈ openStrip, q ∈ closedBall z r →
      DifferentiableAt ℂ (F ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm q)) :
    ∀ m n : ℤ, F z ∉ cell η m n := by
  intro m n hzU
  set e := Complex.equivRealProdCLM with he
  set ε : ℝ := (1 - Real.cos η) ^ 2 with hεdef
  have hcos : 0 < 1 - Real.cos η := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hηπ.le hη
    rw [Real.cos_zero] at this
    linarith
  have hε : 0 < ε := pow_pos hcos 2
  set G : ℝ × ℝ → ℝ := fun q => crossFunction (F q) with hG
  have hD : ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≤ ENNReal.ofReal E :=
    (dirichlet_eq hPf hPO hc hsm h₀ h₁ hM hfin).le.trans hE
  have hFd : ∀ q ∈ openStrip, q ∉ P → DifferentiableAt ℝ F q := fun q hq hqP =>
    (hsm.contDiffAt (mem_of_superset (((isOpen_Ioo.prod isOpen_univ).inter
      hPf.isClosed.isOpen_compl).mem_nhds ⟨hq, hqP⟩) fun x hx =>
        ⟨prod_mono Ioo_subset_Icc_self subset_rfl hx.1, hx.2⟩)).differentiableAt (by norm_num)
  have hGle : ∀ q ∈ openStrip, q ∉ P →
      fderiv ℝ G q (1, 0) ^ 2 + fderiv ℝ G q (0, 1) ^ 2 ≤ 16 * sqLength F q := by
    intro q hq hqP
    obtain ⟨L, hL, hLb⟩ := hasFDerivAt_crossFunction (F q)
    rw [show fderiv ℝ G q = L.comp (fderiv ℝ F q) from
      (hL.comp q (hFd q hq hqP).hasFDerivAt).fderiv]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hLb (partialS F q)) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hLb (partialT F q)) 2
    rw [sq_abs] at h1 h2
    simp only [ContinuousLinearMap.comp_apply, sqLength]
    linarith
  have hGE : ∫⁻ q in openStrip, ENNReal.ofReal
      (fderiv ℝ G q (1, 0) ^ 2 + fderiv ℝ G q (0, 1) ^ 2) ≤ ENNReal.ofReal (16 * E) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    have hPN : (volume : Measure (ℝ × ℝ)) P = 0 := by
      rw [Measure.volume_eq_prod]
      exact hPf.measure_zero _
    refine (lintegral_mono_ae ?_).trans
      ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le.trans (mul_le_mul' le_rfl hD))
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ),
      measure_eq_zero_iff_ae_notMem.1 ((Measure.absolutelyContinuous_of_le
        (Measure.restrict_le_self (μ := (volume : Measure (ℝ × ℝ))) (s := openStrip)))
        hPN)] with q hq hqP
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    exact ENNReal.ofReal_le_ofReal (hGle q hq hqP)
  have hedge : ∀ w : ℂ, w.re = 0 ∨ w.im = 0 → crossFunction w = 0 := by
    rintro w (h | h) <;> simp [crossFunction, h]
  have hGc : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (show Continuous crossFunction by unfold crossFunction; fun_prop).comp_continuousOn hc
  obtain ⟨Q, hQ, hzQ, hQsub, hQfr⟩ := exists_interior_frame hGc hPf.countable
    (fun q hq hqP => by
      obtain ⟨L, hL, -⟩ := hasFDerivAt_crossFunction (F q)
      exact (hL.comp q (hFd q hq hqP).hasFDerivAt).differentiableAt)
    (fun t => hedge _ (Or.inr (h₀ t))) (fun t => hedge _ (Or.inl (h₁ t))) hGE (by positivity) hε
    hr hr1 (by rw [hεdef, ← pow_mul]; norm_num; linarith) hz
    ((le_crossFunction_of_mem_cell hη.le hzU).trans (le_abs_self _))
  have hQint : interior Q ⊆ openStrip := fun q hq => by
    have := interior_mono (hQsub.trans inter_subset_right) hq
    rw [interior_prod_eq, interior_Icc, interior_univ] at this
    exact this
  -- the frame in the complex coordinate
  set f : ℂ → ℂ := F ∘ e with hf
  have hint : interior (e.toHomeomorph ⁻¹' Q) = e ⁻¹' interior Q :=
    (e.toHomeomorph.preimage_interior Q).symm
  have hfc : ContinuousOn f (e.toHomeomorph ⁻¹' Q) :=
    hc.comp e.continuous.continuousOn fun w hw => (hQsub hw).2
  refine notMem_of_lintegral_det_lt (e.toHomeomorph.isCompact_preimage.2 hQ) hfc
    ((isOpen_Ioo.reProdIm isOpen_Ioo)) (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected
    (fun w hw hwi hwU => ?_) (fun w hw _ => ?_) ?_ (z := e.symm z)
    (by simpa using interior_subset hzQ) (by simpa [hf, cell] using hzU)
  · have h := hQfr (e w) hw (fun h => hwi (hint ▸ h))
    exact (((le_crossFunction_of_mem_cell hη.le hwU).trans (le_abs_self _)).trans_lt h).false
  · filter_upwards [isOpen_interior.mem_nhds hw] with v hv
    rw [hint] at hv
    simpa using hol (e v) (hQint hv) (hQsub (interior_subset hv)).1
  · have hvol : volume (cell η m n) = ENNReal.ofReal ((2 * π - 2 * η) ^ 2) := by
      rw [show cell η m n = Complex.measurableEquivRealProd ⁻¹'
          (Ioo (2 * π * m + η) (2 * π * (m + 1) - η) ×ˢ
            Ioo (2 * π * n + η) (2 * π * (n + 1) - η)) from rfl,
        Complex.volume_preserving_equiv_real_prod.measure_preimage
          (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1
      ring
    refine (lt_of_le_of_lt (le_trans ?_ hD)
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hE0).2 hEU)).trans_eq hvol.symm
    rw [hint, ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding _ openStrip]
    refine (setLIntegral_mono' (isOpen_interior.preimage e.continuous).measurableSet
      fun w _ => ENNReal.ofReal_le_ofReal ?_).trans (lintegral_mono_set (preimage_mono hQint))
    rw [det_eq_im_conj_mul, hf, ContinuousLinearEquiv.comp_right_fderiv]
    refine le_trans (le_of_eq ?_) (abs_jacobian_le F (e w))
    simp [jacobian, e, Complex.mul_im, Complex.equivRealProdCLM_apply]
    ring_nf

end FloerAnalysis.Pinch
