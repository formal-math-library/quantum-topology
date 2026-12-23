/-
Functions with two square integrable weak derivatives in dimension three are continuous.
-/
import Mathlib.Analysis.Distribution.Sobolev
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Analysis.DiracSystem.WeakDeriv

/-!
# The Sobolev embedding theorem for functions with compact support

In dimension at most three a square integrable function with compact support and with two square
integrable weak derivatives is almost everywhere equal to a continuous function.  Its Laplacian as
a tempered distribution is square integrable, so its Fourier transform is integrable.

## Main results

* `Checks.SeibergWitten.exists_continuous_ae_eq_of_memSobolev`: the functions of the class `H^s`
  are continuous for `s` larger than half the dimension.
* `Checks.SeibergWitten.memSobolev_two_of_laplacian_eq`: the class `H²` by the Laplacian.
* `Checks.SeibergWitten.exists_continuous_ae_eq_of_basis`: the theorem for weak derivatives along
  the vectors of a basis.
-/

open MeasureTheory TemperedDistribution Module DiracSystem
open scoped FourierTransform SchwartzMap ContDiff RealInnerProductSpace Laplacian LineDeriv Real

noncomputable section

namespace Checks.SeibergWitten

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **The Sobolev embedding theorem.**  The functions of the class `H^s` are continuous for `s`
larger than half the dimension. -/
theorem exists_continuous_ae_eq_of_memSobolev {s : ℝ} (hs : finrank ℝ E < 2 * s)
    {f : Lp F 2 (volume : Measure E)} (hf : MemSobolev s 2 (f : 𝓢'(E, F))) :
    ∃ u : E → F, Continuous u ∧ f =ᵐ[volume] u := by
  obtain ⟨v, hv⟩ := hf.fourier_memL1 hs
  have hc := (Real.Lp.fourierTransformInv v).continuous
  refine ⟨Real.Lp.fourierTransformInv v, hc, ?_⟩
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp f).locallyIntegrable one_le_two)
    hc.locallyIntegrable fun g hg hgc => ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set G : 𝓢(E, ℂ) := hg₁.toSchwartzMap hg₂
  have h1 : (f : 𝓢'(E, F)) G = (v : 𝓢'(E, F)) (𝓕⁻ G) := by
    rw [← hv, TemperedDistribution.fourier_apply, FourierTransform.fourier_fourierInv_eq]
  have h2 : ∫ x, (𝓕⁻ G) x • v x = ∫ x, G x • (𝓕⁻ (v : E → F)) x := by
    rw [SchwartzMap.fourierInv_coe]
    have hflip : (-innerₗ E).flip = -innerₗ E := by
      ext x y
      simp [real_inner_comm]
    have h3 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := -innerₗ E) Real.continuous_fourierChar (by
        simp only [LinearMap.neg_apply, innerₗ_apply_apply]
        fun_prop) G.integrable (L1.integrable_coeFn v)
    rw [hflip] at h3
    exact h3
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, h2] at h1
  simpa [G] using h1

/-- A square integrable function with square integrable Laplacian is of class `H²`. -/
theorem memSobolev_two_of_laplacian_eq {f g : Lp F 2 (volume : Measure E)}
    (h : Δ (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) : MemSobolev 2 2 (f : 𝓢'(E, F)) := by
  have h1 : besselPotential E F 2 f = (f : 𝓢'(E, F)) +
      fourierMultiplierCLM F (fun x => Complex.ofReal (‖x‖ ^ 2)) (f : 𝓢'(E, F)) := by
    have h2 : (fun x : E => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (2 / 2 : ℝ))) =
        (fun _ => 1) + fun x => Complex.ofReal (‖x‖ ^ 2) := by
      ext x
      simp
    rw [besselPotential, h2, fourierMultiplierCLM_apply,
      smulLeftCLM_add (by fun_prop) (by fun_prop)]
    simp [fourierMultiplierCLM_apply]
  have h3 : fourierMultiplierCLM F (fun x => Complex.ofReal (‖x‖ ^ 2)) (f : 𝓢'(E, F)) =
      -((2 * π) ^ 2)⁻¹ • (g : 𝓢'(E, F)) := by
    rw [← h, laplacian_eq_fourierMultiplierCLM, smul_smul, neg_mul_neg,
      inv_mul_cancel₀ (by positivity), one_smul]
  refine ⟨f - ((2 * π) ^ 2)⁻¹ • g, ?_⟩
  rw [h1, h3, ← Lp.toTemperedDistributionCLM_apply (f - _), map_sub,
    ContinuousLinearMap.map_smul_of_tower, neg_smul, ← sub_eq_add_neg]
  rfl

end

/-- Integration by parts for a function with compact support, against every smooth function. -/
theorem integral_fderiv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] {μ : Measure E} {K : Set E} (hK : IsCompact K)
    {w g : E → ℝ} {v : E} (h : HasWeakDeriv μ w v g) (hw0 : ∀ x ∉ K, w x = 0)
    (hg0 : ∀ x ∉ K, g x = 0) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∫ x, fderiv ℝ ψ x v * w x ∂μ = -∫ x, ψ x * g x ∂μ := by
  obtain ⟨χ, hχ, hχc, -, -, W, hW, hKW, hχW⟩ := exists_cutoff hK isOpen_univ (Set.subset_univ K)
  have h1 := h (fun x => χ x * ψ x) (hχ.mul hψ) hχc.mul_right
  have h2 : ∀ x, ⟪fderiv ℝ (fun x => χ x * ψ x) x v, w x⟫ = fderiv ℝ ψ x v * w x := fun x => by
    by_cases hx : x ∈ K
    · have h3 : (fun x => χ x * ψ x) =ᶠ[nhds x] ψ := by
        filter_upwards [hW.mem_nhds (hKW hx)] with y hy
        rw [hχW y hy, one_mul]
      rw [h3.fderiv_eq]
      simp [mul_comm]
    · simp [hw0 x hx]
  have h3 : ∀ x, ⟪χ x * ψ x, g x⟫ = ψ x * g x := fun x => by
    by_cases hx : x ∈ K
    · simp [hχW x (hKW hx), mul_comm]
    · simp [hg0 x hx]
  simpa only [h2, h3] using h1

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A real square integrable function as a complex valued one. -/
def complexLp {w : E → ℝ} (hw : MemLp w 2 volume) : Lp ℂ 2 (volume : Measure E) :=
  MemLp.toLp (fun x => (w x : ℂ)) hw.ofReal

/-- The values of the complex valued function. -/
theorem coeFn_complexLp {w : E → ℝ} (hw : MemLp w 2 volume) :
    complexLp hw =ᵐ[volume] fun x => (w x : ℂ) :=
  MemLp.coeFn_toLp _

/-- The function as a distribution. -/
theorem complexLp_apply {w : E → ℝ} (hw : MemLp w 2 volume) (φ : 𝓢(E, ℂ)) :
    (complexLp hw : 𝓢'(E, ℂ)) φ = ∫ x, φ x * w x := by
  rw [Lp.toTemperedDistribution_apply]
  exact integral_congr_ae ((coeFn_complexLp hw).mono fun x hx => by simp [hx])

/-- The weak derivative of a function with compact support is its derivative as a distribution. -/
theorem lineDerivOp_complexLp {K : Set E} (hK : IsCompact K) {w g : E → ℝ} {v : E}
    (h : HasWeakDeriv volume w v g) (hw : MemLp w 2 volume) (hg : MemLp g 2 volume)
    (hw0 : ∀ x ∉ K, w x = 0) (hg0 : ∀ x ∉ K, g x = 0) :
    ∂_{v} (complexLp hw : 𝓢'(E, ℂ)) = (complexLp hg : 𝓢'(E, ℂ)) := by
  ext φ
  rw [lineDerivOp_apply_apply, map_neg, complexLp_apply, complexLp_apply]
  have hi : ∀ (φ : 𝓢(E, ℂ)) {w : E → ℝ}, MemLp w 2 volume → Integrable fun x => φ x * w x :=
    fun φ w hw => (φ.memLp 2 volume).integrable_mul (hw.ofReal (K := ℂ))
  have key : ∀ L : ℂ →L[ℝ] ℝ, (∀ z (r : ℝ), L (z * r) = L z * r) →
      L (-∫ x, (∂_{v} φ) x * (w x : ℂ)) = L (∫ x, φ x * (g x : ℂ)) := fun L hL => by
    have h1 := integral_fderiv_mul hK h hw0 hg0 (ψ := L ∘ φ) (L.contDiff.comp φ.smooth')
    have h2 : ∀ x, fderiv ℝ (L ∘ φ) x v = L ((∂_{v} φ) x) := fun x => by
      rw [fderiv_comp x L.differentiableAt φ.differentiableAt]
      simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [map_neg, ← L.integral_comp_comm (hi _ hw), ← L.integral_comp_comm (hi _ hg),
      neg_eq_iff_eq_neg]
    simpa [h2, hL] using h1
  exact Complex.ext (key Complex.reCLM fun z r => by simp) (key Complex.imCLM fun z r => by simp)

/-- The theorem for weak derivatives along the vectors of an orthonormal basis. -/
theorem exists_continuous_ae_eq_of_orthonormalBasis {ι : Type*} [Fintype ι] (hE : finrank ℝ E ≤ 3)
    (b : OrthonormalBasis ι ℝ E) {K : Set E} (hK : IsCompact K) {w : E → ℝ}
    (h : MemSobolevOn volume b K 2 w) : ∃ u : E → ℝ, Continuous u ∧ w =ᵐ[volume] u := by
  obtain ⟨⟨hw, hw0⟩, hd⟩ := h
  choose g hg hg1 using hd
  choose g' hg' hg1' using fun i => (hg1 i).2 i
  have h1 : Δ (complexLp hw : 𝓢'(E, ℂ)) =
      ((∑ i, complexLp (hg1' i).1 : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [laplacian_eq_sum b, ← Lp.toTemperedDistributionCLM_apply (∑ i, _), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lineDerivOp_complexLp hK (hg i) hw (hg1 i).1.1 hw0 (hg1 i).1.2,
      lineDerivOp_complexLp hK (hg' i) (hg1 i).1.1 (hg1' i).1 (hg1 i).1.2 (hg1' i).2]
    rfl
  obtain ⟨u, hu, hwu⟩ := exists_continuous_ae_eq_of_memSobolev (s := 2) (by
    have : (finrank ℝ E : ℝ) ≤ 3 := by exact_mod_cast hE
    linarith) (memSobolev_two_of_laplacian_eq h1)
  refine ⟨fun x => (u x).re, Complex.continuous_re.comp hu, ?_⟩
  filter_upwards [hwu, coeFn_complexLp hw] with x h2 h3
  rw [← h2, h3, Complex.ofReal_re]

end

/-- The classes of functions with weak derivatives in other linear coordinates. -/
theorem memSobolevOn_comp_symm {E E' F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure E} {μ' : Measure E'} (T : E ≃L[ℝ] E') (hT : MeasurePreserving T μ μ') {v : ι → E}
    {K : Set E} {k : ℕ} {w : E → F} (h : MemSobolevOn μ v K k w) :
    MemSobolevOn μ' (T ∘ v) (T '' K) k (w ∘ T.symm) := by
  have hT' : MeasurePreserving T.symm μ' μ := hT.symm T.toHomeomorph.toMeasurableEquiv
  have h0 : ∀ w : E → F, MemLp w 2 μ ∧ (∀ x ∉ K, w x = 0) →
      MemLp (w ∘ T.symm) 2 μ' ∧ ∀ y ∉ T '' K, (w ∘ T.symm) y = 0 := fun w hw =>
    ⟨hw.1.comp_measurePreserving hT', fun y hy => hw.2 _ fun hy' => hy ⟨_, hy', by simp⟩⟩
  induction k generalizing w with
  | zero => exact h0 w h
  | succ k ih =>
    refine ⟨h0 w h.1, fun i => ?_⟩
    obtain ⟨g, hg, hgk⟩ := h.2 i
    refine ⟨g ∘ T.symm, fun ψ hψ hψc => ?_, ih hgk⟩
    have h1 := hg (ψ ∘ T) (hψ.comp T.contDiff) (hψc.comp_homeomorph T.toHomeomorph)
    rw [← hT.integral_comp T.toHomeomorph.measurableEmbedding,
      ← hT.integral_comp T.toHomeomorph.measurableEmbedding]
    simpa [fderiv_comp _ (hψ.differentiable (by simp) _) T.differentiableAt, T.fderiv] using h1

/-- **Functions with two weak derivatives in dimension three are continuous.** -/
theorem exists_continuous_ae_eq_of_basis {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] (b : Basis ι ℝ E)
    (hE : finrank ℝ E ≤ 3) {K : Set E} (hK : IsCompact K) {w : E → ℝ}
    (h : MemSobolevOn b.addHaar b K 2 w) : ∃ u : E → ℝ, Continuous u ∧ w =ᵐ[b.addHaar] u := by
  set e := EuclideanSpace.basisFun ι ℝ
  set T : E ≃L[ℝ] EuclideanSpace ℝ ι := (b.equiv e.toBasis (Equiv.refl ι)).toContinuousLinearEquiv
  have hb : b.map T.toLinearEquiv = e.toBasis := Basis.eq_of_apply_eq fun i => by simp [T]
  have hT : MeasurePreserving T b.addHaar volume :=
    ⟨T.continuous.measurable, by rw [b.map_addHaar, hb, e.addHaar_eq_volume]⟩
  have h1 := memSobolevOn_comp_symm T hT h
  have h2 : T ∘ b = e := funext fun i => by simp [T]
  rw [h2] at h1
  obtain ⟨u, hu, hwu⟩ := exists_continuous_ae_eq_of_orthonormalBasis
    (T.toLinearEquiv.finrank_eq.symm.trans_le hE) e (hK.image T.continuous) h1
  refine ⟨u ∘ T, hu.comp T.continuous, ?_⟩
  filter_upwards [hT.quasiMeasurePreserving.ae hwu] with x hx
  simpa using hx

end Checks.SeibergWitten
