/-
Weak derivatives under a holomorphic change of variable in the plane.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex

/-!
# Weak derivatives under a holomorphic change of variable

A polygon is covered by strip charts, and the transfers between them are holomorphic.  Let `F` be
a biholomorphism of open subsets `U → U'` of the plane and let `g₁`, `g₂` be the weak partial
derivatives of `f` on `U'` along `1` and `i`.  Then `f ∘ F` has the weak derivative
`Re (v F') g₁ ∘ F + Im (v F') g₂ ∘ F` along `v`.  A weak derivative is spelled out as integration
by parts against all test functions supported in the open set, so no density of smooth maps is
used: the Jacobian of `F` is `|F'|²`, and the two coefficients that it produces form a field
without divergence by the Cauchy–Riemann equations.

## Main result

* `FloerAnalysis.weakPartial_comp_holomorphic`: the chain rule.
-/

open MeasureTheory Set Function Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function smooth on an open set and zero there off a compact subset, extended by zero, is a
test function supported in the open set. -/
theorem exists_testFunction_extension {O K : Set ℂ} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) {k : ℂ → ℝ} (hk : ContDiffOn ℝ ∞ k O) (hk0 : ∀ q ∈ O, q ∉ K → k q = 0) :
    ∃ Φ : ℂ → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ O ∧
      (∀ q ∉ K, Φ q = 0) ∧ EqOn Φ k O := by
  have h0 : ∀ q ∉ K, O.indicator k q = 0 := fun q hq => by
    by_cases hqO : q ∈ O
    · rw [indicator_of_mem hqO, hk0 q hqO hq]
    · exact indicator_of_notMem hqO _
  have hsupp : tsupport (O.indicator k) ⊆ K :=
    closure_minimal (fun q hq => by_contra fun hqK => hq (h0 q hqK)) hK.isClosed
  refine ⟨O.indicator k, contDiff_iff_contDiffAt.2 fun q => ?_,
    hK.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hKO, h0,
    fun q hq => indicator_of_mem hq k⟩
  by_cases hq : q ∈ O
  · exact ((hk q hq).contDiffAt (hO.mem_nhds hq)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hO.mem_nhds hq) fun r hr => indicator_of_mem hr k)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun hqK => hq (hKO hqK)) h0)

/-- A continuous function supported in a compact subset of `O` times a function locally
integrable on `O` is integrable. -/
theorem integrable_smul_of_support_subset {O K : Set ℂ} (hK : IsCompact K) (hKO : K ⊆ O)
    {Φ : ℂ → ℝ} (hΦ : Continuous Φ) (h0 : ∀ q ∉ K, Φ q = 0) {f : ℂ → V}
    (hf : LocallyIntegrableOn f O) : Integrable (fun q => Φ q • f q) := by
  refine (integrableOn_iff_integrable_of_support_subset fun q hq => ?_).1
    ((hf.integrableOn_compact_subset hKO hK).continuousOn_smul hΦ.continuousOn hK)
  by_contra hqK
  exact hq (by simp [h0 q hqK])

/-- Off a closed set outside which it vanishes, a function has derivative zero. -/
theorem fderiv_eq_zero_of_eqOn_compl {K : Set ℂ} (hK : IsClosed K) {Φ : ℂ → ℝ}
    (h0 : ∀ q ∉ K, Φ q = 0) {q : ℂ} (hq : q ∉ K) : fderiv ℝ Φ q = 0 := by
  rw [(Filter.eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hq) h0 :
    Φ =ᶠ[𝓝 q] fun _ => (0 : ℝ)).fderiv_eq]
  simp

/-- The determinant over the reals of multiplication by a complex number is its squared modulus. -/
theorem det_mul_complex (w : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).det = Complex.normSq w := by
  rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
  refine congrArg LinearMap.det (LinearMap.ext fun z => ?_)
  simp [mul_comm]

/-- **Chain rule for weak derivatives.**  Let `F : U → U'` be holomorphic with holomorphic inverse
`G`, and let `g₁`, `g₂` be weak derivatives on `U'` of `f` along `1` and `i`.  Then along `v` the
function `f ∘ F` has on `U` the weak derivative `Re (v F') g₁ ∘ F + Im (v F') g₂ ∘ F`. -/
theorem weakPartial_comp_holomorphic [CompleteSpace V] {U U' : Set ℂ} (hU : IsOpen U)
    (hU' : IsOpen U') {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U')
    (hFU : MapsTo F U U') (hGU : MapsTo G U' U) (hGF : LeftInvOn G F U) (hFG : LeftInvOn F G U')
    {f g₁ g₂ : ℂ → V} (hf : LocallyIntegrableOn f U') (hg₁ : LocallyIntegrableOn g₁ U')
    (hg₂ : LocallyIntegrableOn g₂ U')
    (h₁ : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U' →
      ∫ q, fderiv ℝ φ q 1 • f q = -∫ q, φ q • g₁ q)
    (h₂ : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U' →
      ∫ q, fderiv ℝ φ q Complex.I • f q = -∫ q, φ q • g₂ q)
    (v : ℂ) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    ∫ z, fderiv ℝ φ z v • f (F z) =
      -∫ z, φ z • ((v * deriv F z).re • g₁ (F z) + (v * deriv F z).im • g₂ (F z)) := by
  -- derivatives
  have hdF : ∀ z ∈ U, HasDerivAt F (deriv F z) z := fun z hz =>
    ((hF z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hdG : ∀ q ∈ U', HasDerivAt G (deriv G q) q := fun q hq =>
    ((hG q hq).differentiableAt (hU'.mem_nhds hq)).hasDerivAt
  have hG' : DifferentiableOn ℂ (deriv G) U' := hG.deriv hU'
  have hinv : ∀ q ∈ U', deriv F (G q) * deriv G q = 1 := fun q hq =>
    ((hdF _ (hGU hq)).comp q (hdG q hq)).unique ((hasDerivAt_id q).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU'.mem_nhds hq) fun r hr => hFG hr))
  -- the divergence free field
  set A : ℂ → ℝ := fun q => (v * conj (deriv G q)).re with hAdef
  set B : ℂ → ℝ := fun q => (v * conj (deriv G q)).im with hBdef
  have hGs : ContDiffOn ℝ ∞ G U' := (hG.contDiffOn hU').restrict_scalars ℝ
  have hG's : ContDiffOn ℝ ∞ (deriv G) U' := (hG'.contDiffOn hU').restrict_scalars ℝ
  have hAB : ContDiffOn ℝ ∞ (fun q => v * conj (deriv G q)) U' :=
    contDiffOn_const.mul (Complex.conjCLE.contDiff.comp_contDiffOn hG's)
  have hA : ContDiffOn ℝ ∞ A U' := Complex.reCLM.contDiff.comp_contDiffOn hAB
  have hB : ContDiffOn ℝ ∞ B U' := Complex.imCLM.contDiff.comp_contDiffOn hAB
  set χ : ℂ → ℝ := fun q => φ (G q) with hχdef
  have hχ : ContDiffOn ℝ ∞ χ U' := hφ.comp_contDiffOn hGs
  set K : Set ℂ := F '' tsupport φ with hKdef
  have hK : IsCompact K := hφc.image_of_continuousOn (hF.continuousOn.mono hφU)
  have hKU : K ⊆ U' := (hFU.mono_left hφU).image_subset
  have hχ0 : ∀ q ∈ U', q ∉ K → χ q = 0 := fun q hq hqK =>
    image_eq_zero_of_notMem_tsupport (f := φ) fun hmem => hqK ⟨G q, hmem, hFG hq⟩
  obtain ⟨Φ₁, hΦ₁, hΦ₁c, hΦ₁U, hΦ₁0, hΦ₁e⟩ := exists_testFunction_extension hU' hK hKU
    (hA.mul hχ) fun q hq hqK => by simp [hχ0 q hq hqK]
  obtain ⟨Φ₂, hΦ₂, hΦ₂c, hΦ₂U, hΦ₂0, hΦ₂e⟩ := exists_testFunction_extension hU' hK hKU
    (hB.mul hχ) fun q hq hqK => by simp [hχ0 q hq hqK]
  set D₁ : ℂ → ℝ := fun q => fderiv ℝ Φ₁ q 1
  set D₂ : ℂ → ℝ := fun q => fderiv ℝ Φ₂ q Complex.I
  have hD₁ : Continuous D₁ := (hΦ₁.continuous_fderiv (by simp)).clm_apply continuous_const
  have hD₂ : Continuous D₂ := (hΦ₂.continuous_fderiv (by simp)).clm_apply continuous_const
  have hD₁0 : ∀ q ∉ K, D₁ q = 0 := fun q hq => by
    simp [D₁, fderiv_eq_zero_of_eqOn_compl hK.isClosed hΦ₁0 hq]
  have hD₂0 : ∀ q ∉ K, D₂ q = 0 := fun q hq => by
    simp [D₂, fderiv_eq_zero_of_eqOn_compl hK.isClosed hΦ₂0 hq]
  -- the pointwise identity
  have hpt : ∀ q ∈ U', D₁ q + D₂ q = Complex.normSq (deriv G q) * fderiv ℝ φ (G q) v := by
    intro q hq
    have hev₁ : Φ₁ =ᶠ[𝓝 q] fun r => A r * χ r := Filter.eventuallyEq_of_mem (hU'.mem_nhds hq) hΦ₁e
    have hev₂ : Φ₂ =ᶠ[𝓝 q] fun r => B r * χ r := Filter.eventuallyEq_of_mem (hU'.mem_nhds hq) hΦ₂e
    have hw := (((hG' q hq).differentiableAt (hU'.mem_nhds hq)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have hAB' := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt.comp q hw
    have hmul := hAB'.const_mul v
    have hAd : HasFDerivAt A _ q := Complex.reCLM.hasFDerivAt.comp q hmul
    have hBd : HasFDerivAt B _ q := Complex.imCLM.hasFDerivAt.comp q hmul
    have hχd : HasFDerivAt χ _ q := ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp q
      ((hdG q hq).hasFDerivAt.restrictScalars ℝ)
    simp only [D₁, D₂, hev₁.fderiv_eq, hev₂.fderiv_eq, (hAd.fun_mul hχd).fderiv,
      (hBd.fun_mul hχd).fderiv]
    have hlin : ∀ w : ℂ, fderiv ℝ φ (G q) w =
        w.re * fderiv ℝ φ (G q) 1 + w.im * fderiv ℝ φ (G q) Complex.I := by
      intro w
      conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by
        simp [Complex.real_smul, Complex.re_add_im]]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [hlin v, hlin (deriv G q), hlin (Complex.I * deriv G q), hAdef, hBdef,
      Complex.normSq_apply]
    ring
  -- the changes of variable
  have himg : G '' U' = U := hGU.image_subset.antisymm fun z hz => ⟨F z, hFU hz, hGF hz⟩
  have himg' : F '' U = U' := hFU.image_subset.antisymm fun q hq => ⟨G q, hGU hq, hFG hq⟩
  have hleft : ∫ z, fderiv ℝ φ z v • f (F z) = ∫ q, (D₁ q + D₂ q) • f q := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz => ?_).symm.trans
      (Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := U') fun q hq => ?_))
    · simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun hmem => hz (hφU hmem)]
    swap
    · simp [hD₁0 q (fun h => hq (hKU h)), hD₂0 q (fun h => hq (hKU h))]
    rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hU'.measurableSet
        (fun q hq => ((hdG q hq).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hFG.injOn]
    refine setIntegral_congr_fun hU'.measurableSet fun q hq => ?_
    simp only [hpt q hq, hFG hq, smul_smul, det_mul_complex,
      abs_of_nonneg (Complex.normSq_nonneg _)]
  have hright : ∫ z, φ z • ((v * deriv F z).re • g₁ (F z) + (v * deriv F z).im • g₂ (F z)) =
      ∫ q, (Φ₁ q • g₁ q + Φ₂ q • g₂ q) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz => ?_).symm.trans
      (Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := U') fun q hq => ?_))
    · simp [image_eq_zero_of_notMem_tsupport fun hmem => hz (hφU hmem)]
    swap
    · simp [hΦ₁0 q (fun h => hq (hKU h)), hΦ₂0 q (fun h => hq (hKU h))]
    rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hU'.measurableSet
        (fun q hq => ((hdG q hq).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hFG.injOn]
    refine setIntegral_congr_fun hU'.measurableSet fun q hq => ?_
    have hc : (Complex.normSq (deriv G q) : ℂ) * (v * deriv F (G q)) = v * conj (deriv G q) := by
      rw [Complex.normSq_eq_conj_mul_self]
      linear_combination (v * conj (deriv G q)) * hinv q hq
    simp only [det_mul_complex, abs_of_nonneg (Complex.normSq_nonneg _), hFG hq, hΦ₁e hq,
      hΦ₂e hq, smul_add, smul_smul, hAdef, hBdef, ← hc, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    congr 1 <;> (congr 1; simp only [χ]; ring)
  have hi₁ := integrable_smul_of_support_subset hK hKU hD₁ hD₁0 hf
  have hi₂ := integrable_smul_of_support_subset hK hKU hD₂ hD₂0 hf
  have hj₁ := integrable_smul_of_support_subset hK hKU hΦ₁.continuous hΦ₁0 hg₁
  have hj₂ := integrable_smul_of_support_subset hK hKU hΦ₂.continuous hΦ₂0 hg₂
  rw [hleft, hright]
  simp only [add_smul]
  rw [integral_add hi₁ hi₂, integral_add hj₁ hj₂, h₁ Φ₁ hΦ₁ hΦ₁c hΦ₁U, h₂ Φ₂ hΦ₂ hΦ₂c hΦ₂U,
    neg_add]

end FloerAnalysis
