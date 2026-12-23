/-
Functionals on test maps that annihilate a Cauchy-Riemann operator: continuous densities and the
spreading of their zeros, for the standard complex structure.
-/
import Canon.Lemmas.FloerAnalysis.TR.DualBound
import Canon.Lemmas.FloerAnalysis.TR.WeakCarleman
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Densities of functionals that kill `∂_s + i ∂_t + B`

Such a functional has near every point a density, first in `L²` by the Riesz theorem, then
continuous, since the density solves the transposed equation weakly.  With the Carleman inequality
this makes the set where the functional vanishes spread over discs.

## Main results

* `FloerAnalysis.exists_continuous_density`, `FloerAnalysis.exists_nhds_vanishing`.
-/

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace ComplexConjugate

noncomputable section

namespace FloerAnalysis

variable {m : ℕ}

/-- The vector `T` with `re (c * T i) = ∑ j re (η j * b (c e_i) j)`: the transpose of the real
linear map `b` for the pairing `∑ re (η j * v j)`, applied to `η`. -/
def transposeVec (b : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) (η : Fin m → ℂ) (i : Fin m) : ℂ :=
  ∑ j, (((η j * b (Pi.single i 1) j).re : ℂ) -
    Complex.I * ((η j * b (Pi.single i Complex.I) j).re : ℝ))

/-- The defining property of the transpose. -/
theorem re_mul_transposeVec (b : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) (η : Fin m → ℂ) (i : Fin m)
    (c : ℂ) : (c * transposeVec b η i).re = ∑ j, (η j * b (Pi.single i c) j).re := by
  have hc : (Pi.single i c : Fin m → ℂ) =
      c.re • (Pi.single i 1 : Fin m → ℂ) + c.im • (Pi.single i Complex.I : Fin m → ℂ) := by
    rw [← Pi.single_smul', ← Pi.single_smul', ← Pi.single_add]
    congr 1
    simp [Complex.real_smul, Complex.re_add_im]
  rw [transposeVec, Finset.mul_sum, Complex.re_sum, hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [map_add, map_smul, Complex.real_smul]
  ring

/-- A bound for the transpose. -/
theorem norm_transposeVec_le (b : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) (η : Fin m → ℂ) (i : Fin m) :
    ‖transposeVec b η i‖ ≤ 2 * ‖b‖ * ∑ j, ‖η j‖ := by
  have h : ∀ c : ℂ, ‖c‖ ≤ 1 → ∀ j, |(η j * b (Pi.single i c) j).re| ≤ ‖b‖ * ‖η j‖ := by
    intro c hc j
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ j).trans ((b.le_opNorm _).trans ?_))
      (norm_nonneg _)
    rw [Pi.norm_single]
    exact mul_le_of_le_one_right (norm_nonneg _) hc
  rw [transposeVec, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith [h 1 (by simp) j, h Complex.I (by simp) j]

/-- The transpose applied to a field is, times a real function, the transpose of the scaled
operator. -/
theorem smul_transposeVec (b : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) (η : Fin m → ℂ) (i : Fin m)
    (r : ℝ) : r • transposeVec b η i = ∑ j,
      (((η j * b (r • (Pi.single i 1 : Fin m → ℂ)) j).re : ℂ) -
        Complex.I * ((η j * b (r • (Pi.single i Complex.I : Fin m → ℂ)) j).re : ℝ)) := by
  rw [transposeVec, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [map_smul, Complex.real_smul]
  ring

variable {O : Set ℂ} {B : ℂ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}

/-- The transpose of a continuous coefficient applied to a continuous field, cut off inside the
domain, is continuous. -/
theorem continuous_smul_transposeVec (hO : IsOpen O) (hB : ContinuousOn B O)
    {η : Fin m → ℂ → ℂ} (hη : ∀ j, Continuous (η j)) {χ : ℂ → ℝ} (hχ : Continuous χ)
    (hs : tsupport χ ⊆ O) (i : Fin m) :
    Continuous fun z => χ z • transposeVec (B z) (fun j => η j z) i := by
  simp only [smul_transposeVec]
  have h : ∀ v : Fin m → ℂ, Continuous fun z => B z (χ z • v) := fun v =>
    continuous_apply_of_tsupport_subset hO hB (hχ.smul continuous_const)
      ((tsupport_smul_subset_left χ _).trans hs)
  exact continuous_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp ((hη j).mul
      ((continuous_apply j).comp (h _))))).sub (continuous_const.mul (Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp ((hη j).mul ((continuous_apply j).comp (h _))))))

/-- The transpose of a continuous coefficient applied to a locally integrable field, cut off inside
the domain, is integrable. -/
theorem integrable_smul_transposeVec (hO : IsOpen O) (hB : ContinuousOn B O)
    {η : Fin m → ℂ → ℂ} (hη : ∀ j, LocallyIntegrable (η j)) {χ : ℂ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O) (i : Fin m) :
    Integrable fun z => χ z • transposeVec (B z) (fun j => η j z) i := by
  simp only [smul_transposeVec]
  have h : ∀ (v : Fin m → ℂ) (j : Fin m), Integrable fun z =>
      (((η j z * B z (χ z • v) j).re : ℝ) : ℂ) := fun v j => by
    have hbc : Continuous fun z => B z (χ z • v) j := (continuous_apply j).comp
      (continuous_apply_of_tsupport_subset hO hB (hχ.smul continuous_const)
        ((tsupport_smul_subset_left χ _).trans hs))
    have hbs : HasCompactSupport fun z => B z (χ z • v) j :=
      HasCompactSupport.intro hc fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
    have h := (hη j).integrable_smul_left_of_hasCompactSupport hbc hbs
    simp only [smul_eq_mul, mul_comm _ (η j _)] at h
    exact h.re.ofReal
  exact integrable_finsetSum _ fun j _ => (h _ j).sub ((h _ j).const_mul Complex.I)

variable {l : continuousTests (Fin m → ℂ) O →ₗ[ℝ] ℝ}

/-- The Riesz theorem: a functional bounded in `L²` on the maps supported in a closed disc is given
there by an `L²` density. -/
theorem exists_density_two {C : ℝ} {z₀ : ℂ} {r₀ : ℝ} (hsub : closedBall z₀ r₀ ⊆ O)
    (hl : ∀ f : continuousTests (Fin m → ℂ) O, tsupport (f : ℂ → Fin m → ℂ) ⊆ closedBall z₀ r₀ →
      |l f| ≤ C * (eLpNorm (f : ℂ → Fin m → ℂ) 2 volume).toReal) :
    ∃ η : Fin m → ℂ → ℂ, (∀ i, MemLp (η i) 2) ∧
      ∀ f : continuousTests (Fin m → ℂ) O, tsupport (f : ℂ → Fin m → ℂ) ⊆ closedBall z₀ r₀ →
        Integrable (fun z => ∑ i, (η i z * (f : ℂ → Fin m → ℂ) z i).re) ∧
        l f = ∫ z, ∑ i, (η i z * (f : ℂ → Fin m → ℂ) z i).re := by
  have hmem : ∀ (i : Fin m) (g : continuousTests ℂ (closedBall z₀ r₀)),
      (fun z => (Pi.single i ((g : ℂ → ℂ) z) : Fin m → ℂ)) ∈ continuousTests (Fin m → ℂ) O ∧
      tsupport (fun z => (Pi.single i ((g : ℂ → ℂ) z) : Fin m → ℂ)) ⊆ closedBall z₀ r₀ :=
    fun i g => by
      have hs : tsupport (fun z => (Pi.single i ((g : ℂ → ℂ) z) : Fin m → ℂ)) ⊆
          closedBall z₀ r₀ := (tsupport_comp_subset (Pi.single_zero i) _).trans g.2.2.2
      exact ⟨⟨(ContinuousLinearMap.single ℝ (fun _ : Fin m => ℂ) i).continuous.comp g.2.1,
        g.2.2.1.comp_left (Pi.single_zero i), hs.trans hsub⟩, hs⟩
  let T : continuousTests ℂ (closedBall z₀ r₀) →ₗ[ℝ] Lp ℂ 2 (volume : Measure ℂ) :=
    { toFun := fun g => (g.2.1.memLp_of_hasCompactSupport g.2.2.1).toLp _
      map_add' := fun g g' => MemLp.toLp_add _ _
      map_smul' := fun c g => MemLp.toLp_const_smul c _ }
  have hrep : ∀ i, ∃ h : ℂ → ℂ, MemLp h 2 ∧ ∀ g : continuousTests ℂ (closedBall z₀ r₀),
      Integrable (fun z => (h z * (g : ℂ → ℂ) z).re) ∧
      l ⟨_, (hmem i g).1⟩ = ∫ z, (h z * (g : ℂ → ℂ) z).re := by
    intro i
    let F : continuousTests ℂ (closedBall z₀ r₀) →ₗ[ℝ] ℝ :=
      { toFun := fun g => l ⟨_, (hmem i g).1⟩
        map_add' := fun g g' => by
          rw [← map_add]
          exact congrArg l (Subtype.ext (funext fun z => by simp [Pi.single_add]))
        map_smul' := fun c g => by
          rw [RingHom.id_apply, ← map_smul]
          exact congrArg l (Subtype.ext (funext fun z => by simp [← Pi.single_smul',
              Complex.real_smul])) }
    have hF : ∀ g, ‖F g‖ ≤ |C| * ‖T g‖ := fun g => by
      refine (hl ⟨_, (hmem i g).1⟩ (hmem i g).2).trans ?_
      refine mul_le_mul (le_abs_self C) (le_of_eq ?_) ENNReal.toReal_nonneg (abs_nonneg C)
      rw [show T g = (g.2.1.memLp_of_hasCompactSupport g.2.2.1).toLp _ from rfl, Lp.norm_toLp]
      congr 1
      exact eLpNorm_congr_norm_ae (Eventually.of_forall fun z => by simp [Pi.norm_single])
    have hker : LinearMap.ker T ≤ LinearMap.ker F := fun g hg => by
      rw [LinearMap.mem_ker] at hg ⊢
      have := hF g
      rw [hg, norm_zero, mul_zero] at this
      exact norm_le_zero_iff.1 this
    let φ : LinearMap.range T →ₗ[ℝ] ℝ :=
      ((LinearMap.ker T).liftQ F hker).comp T.quotKerEquivRange.symm.toLinearMap
    have hφ : ∀ g, φ ⟨T g, LinearMap.mem_range_self T g⟩ = F g := fun g => by
      simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [show T.quotKerEquivRange.symm ⟨T g, LinearMap.mem_range_self T g⟩ =
        Submodule.Quotient.mk g from T.quotKerEquivRange.symm_apply_eq.2 rfl]
      rfl
    have hφb : ∀ x, ‖φ x‖ ≤ |C| * ‖x‖ := fun x => by
      obtain ⟨g, hg⟩ := x.2
      obtain rfl : x = ⟨T g, LinearMap.mem_range_self T g⟩ := Subtype.ext hg.symm
      rw [hφ]
      exact hF g
    obtain ⟨G, hG, -⟩ := exists_extension_norm_eq (LinearMap.range T) (φ.mkContinuous |C| hφb)
    set h₀ := (InnerProductSpace.toDual ℝ (Lp ℂ 2 (volume : Measure ℂ))).symm G with hh₀
    refine ⟨fun z => conj (h₀ z),
      (Lp.memLp h₀).congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.memLp h₀).1)
        (Eventually.of_forall fun z => (Complex.norm_conj _).symm), fun g => ?_⟩
    have hae : (fun z => ⟪h₀ z, (T g : ℂ → ℂ) z⟫) =ᵐ[volume]
        fun z => (conj (h₀ z) * (g : ℂ → ℂ) z).re := by
      filter_upwards [(g.2.1.memLp_of_hasCompactSupport (μ := volume) (p := 2) g.2.2.1).coeFn_toLp]
        with z hz
      rw [show (T g : ℂ → ℂ) z = _ from hz, Complex.inner, mul_comm]
    refine ⟨(L2.integrable_inner h₀ (T g)).congr hae, ?_⟩
    rw [show l ⟨_, (hmem i g).1⟩ = F g from rfl, ← hφ g,
      ← LinearMap.mkContinuous_apply φ |C| hφb, ← hG ⟨T g, LinearMap.mem_range_self T g⟩]
    change G (T g) = _
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), ← hh₀, L2.inner_def]
    exact integral_congr_ae hae
  choose η hη hrep using hrep
  refine ⟨η, hη, fun f hs => ?_⟩
  have hfi : ∀ i, (fun z => (f : ℂ → Fin m → ℂ) z i) ∈ continuousTests ℂ (closedBall z₀ r₀) :=
    fun i => ⟨(continuous_apply i).comp f.2.1,
      f.2.2.1.comp_left (g := fun v : Fin m → ℂ => v i) rfl,
      (tsupport_comp_subset (g := fun v : Fin m → ℂ => v i) rfl _).trans hs⟩
  refine ⟨integrable_finsetSum _ fun i _ => (hrep i ⟨_, hfi i⟩).1, ?_⟩
  have hf : f = ∑ i, (⟨_, (hmem i ⟨_, hfi i⟩).1⟩ : continuousTests (Fin m → ℂ) O) := by
    refine Subtype.ext (funext fun z => ?_)
    simp [Finset.univ_sum_single]
  rw [integral_finsetSum _ fun i _ => (hrep i ⟨_, hfi i⟩).1]
  conv_lhs => rw [hf, map_sum]
  exact Finset.sum_congr rfl fun i _ => (hrep i ⟨_, hfi i⟩).2

/-- A density of a functional killing the image of `∂_s + i ∂_t + B` solves the transposed
equation weakly. -/
theorem weak_equation_of_density (hO : IsOpen O) (hB : ContinuousOn B O)
    (hker : ∀ ξ : ℂ → Fin m → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ O → ∀ f : continuousTests (Fin m → ℂ) O, (∀ z, (f : ℂ → Fin m → ℂ) z =
        fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I + B z (ξ z)) → l f = 0)
    {K : Set ℂ} (hK : K ⊆ O) {η : Fin m → ℂ → ℂ} (hη : ∀ i, LocallyIntegrable (η i))
    (hrep : ∀ f : continuousTests (Fin m → ℂ) O, tsupport (f : ℂ → Fin m → ℂ) ⊆ K →
      l f = ∫ z, ∑ i, (η i z * (f : ℂ → Fin m → ℂ) z i).re)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ K) (i : Fin m) :
    ∫ z, φ z • transposeVec (B z) (fun j => η j z) i =
      -∫ z, ((fderiv ℝ φ z 1 : ℂ) + Complex.I * fderiv ℝ φ z Complex.I) * η i z := by
  set ω : ℂ → ℂ := fun z => (fderiv ℝ φ z 1 : ℂ) + Complex.I * fderiv ℝ φ z Complex.I with hω
  have hfd := hφ.continuous_fderiv (by simp)
  have hωc : Continuous ω :=
    (Complex.continuous_ofReal.comp (hfd.clm_apply continuous_const)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hfd.clm_apply continuous_const)))
  have hωs : HasCompactSupport ω := HasCompactSupport.intro hc fun z hz => by
    simp [hω, fderiv_of_notMem_tsupport ℝ hz]
  have i₁ : Integrable fun z => ω z * η i z := by
    simpa [smul_eq_mul] using (hη i).integrable_smul_left_of_hasCompactSupport hωc hωs
  have i₂ := integrable_smul_transposeVec hO hB hη hφ.continuous hc (hs.trans hK) i
  suffices ∀ c : ℂ,
      (c * ((∫ z, ω z * η i z) + ∫ z, φ z • transposeVec (B z) (fun j => η j z) i)).re = 0 by
    have h1 := this 1
    have h2 := this Complex.I
    simp only [one_mul, Complex.I_mul_re, neg_eq_zero] at h1 h2
    exact eq_neg_of_add_eq_zero_right (Complex.ext h1 h2)
  intro c
  set ξ : ℂ → Fin m → ℂ := fun z => φ z • (Pi.single i c : Fin m → ℂ) with hξdef
  have hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ := hφ.smul contDiff_const
  have hξs : tsupport ξ ⊆ tsupport φ := tsupport_smul_subset_left φ _
  set f : ℂ → Fin m → ℂ := fun z => (Pi.single i (ω z * c) : Fin m → ℂ) + B z (ξ z) with hfdef
  have hf0 : ∀ z ∉ tsupport φ, f z = 0 := fun z hz => by
    simp [hfdef, hξdef, hω, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]
  have hfs : tsupport f ⊆ tsupport φ :=
    closure_minimal (fun z hz => by_contra fun h => Function.mem_support.1 hz (hf0 z h))
      (isClosed_tsupport φ)
  have hfmem : f ∈ continuousTests (Fin m → ℂ) O :=
    ⟨((ContinuousLinearMap.single ℝ (fun _ : Fin m => ℂ) i).continuous.comp
      (hωc.mul continuous_const)).add (continuous_apply_of_tsupport_subset hO hB hξ.continuous
        (hξs.trans (hs.trans hK))),
    HasCompactSupport.intro hc hf0, hfs.trans (hs.trans hK)⟩
  have h0 := hker ξ hξ hc.smul_right (hξs.trans (hs.trans hK)) ⟨f, hfmem⟩ fun z => by
    rw [hξdef, fderiv_fun_smul ((hφ.differentiable (by simp)) z) (differentiableAt_const _)]
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [hfdef, hξdef, hω, Complex.real_smul]
      ring
    · simp [hfdef, hξdef, Pi.single_eq_of_ne hj]
  rw [hrep ⟨f, hfmem⟩ (hfs.trans hs)] at h0
  rw [← integral_add i₁ i₂, ← integral_const_mul]
  have hcomm := Complex.reCLM.integral_comp_comm (μ := (volume : Measure ℂ))
    ((i₁.add i₂).const_mul c)
  simp only [Complex.reCLM_apply, Pi.add_apply] at hcomm
  rw [← hcomm, ← h0]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hfdef, hξdef, Pi.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib, map_smul,
    Pi.smul_apply]
  congr 1
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
    ring
  · rw [mul_smul_comm, Complex.smul_re, re_mul_transposeVec, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, Complex.smul_re]

/-- Cutting off a weak solution of `(∂_s + i ∂_t) v = T` on a set `K`. -/
theorem weak_cutoff {K : Set ℂ} {η T : ℂ → ℂ} (hη : LocallyIntegrable η)
    (hT : ∀ ψ : ℂ → ℝ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
      Integrable fun z => ψ z • T z)
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ K →
      ∫ z, φ z • T z = -∫ z, ((fderiv ℝ φ z 1 : ℂ) + Complex.I * fderiv ℝ φ z Complex.I) * η z)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ K) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ∫ z, φ z • (χ z • T z +
        ((fderiv ℝ χ z 1 : ℂ) + Complex.I * fderiv ℝ χ z Complex.I) * η z) =
      -∫ z, ((fderiv ℝ φ z 1 : ℂ) + Complex.I * fderiv ℝ φ z Complex.I) * ((χ z : ℂ) * η z) := by
  set ωχ : ℂ → ℂ := fun z => (fderiv ℝ χ z 1 : ℂ) + Complex.I * fderiv ℝ χ z Complex.I with hωχ
  set ωφ : ℂ → ℂ := fun z => (fderiv ℝ φ z 1 : ℂ) + Complex.I * fderiv ℝ φ z Complex.I with hωφ
  have hcont : ∀ f : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → Continuous fun z : ℂ =>
      ((fderiv ℝ f z 1 : ℝ) : ℂ) + Complex.I * (fderiv ℝ f z Complex.I : ℝ) := fun f hf => by
    have h := hf.continuous_fderiv (by simp)
    exact (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)))
  have hint : ∀ g : ℂ → ℂ, Continuous g → HasCompactSupport g →
      Integrable fun z => g z * η z := fun g hg hgs => by
    simpa [smul_eq_mul] using hη.integrable_smul_left_of_hasCompactSupport hg hgs
  have ia : Integrable fun z => (φ z * χ z) • T z :=
    hT _ (hφ.continuous.mul hχ.continuous) hc.mul_left ((tsupport_mul_subset_right).trans hs)
  have ib : Integrable fun z => (φ z : ℂ) * ωχ z * η z :=
    hint _ ((Complex.continuous_ofReal.comp hφ.continuous).mul (hcont χ hχ))
      (HasCompactSupport.intro hφc fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
  have ic : Integrable fun z => (χ z : ℂ) * ωφ z * η z :=
    hint _ ((Complex.continuous_ofReal.comp hχ.continuous).mul (hcont φ hφ))
      (HasCompactSupport.intro hc fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
  have h := hweak (fun z => φ z * χ z) (hφ.mul hχ) hc.mul_left
    ((tsupport_mul_subset_right).trans hs)
  have e : ∀ z, ((fderiv ℝ (fun z => φ z * χ z) z 1 : ℂ) +
      Complex.I * fderiv ℝ (fun z => φ z * χ z) z Complex.I) * η z =
      (φ z : ℂ) * ωχ z * η z + (χ z : ℂ) * ωφ z * η z := fun z => by
    rw [fderiv_fun_mul ((hφ.differentiable (by simp)) z) ((hχ.differentiable (by simp)) z)]
    simp [hωχ, hωφ]
    ring
  simp only [e] at h
  rw [integral_add ib ic] at h
  calc ∫ z, φ z • (χ z • T z + ωχ z * η z)
      = ∫ z, ((φ z * χ z) • T z + (φ z : ℂ) * ωχ z * η z) := integral_congr_ae
        (Eventually.of_forall fun z => by simp [Complex.real_smul]; ring)
    _ = -∫ z, (χ z : ℂ) * ωφ z * η z := by rw [integral_add ia ib, h]; ring
    _ = -∫ z, ωφ z * ((χ z : ℂ) * η z) := by
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun z => by ring)

/-- The cut-off right-hand side of the transposed equation lies in `L^q` with the field. -/
theorem memLp_cutoff_transpose (hO : IsOpen O) (hB : ContinuousOn B O) {η η' : Fin m → ℂ → ℂ}
    (hη : ∀ j, LocallyIntegrable (η j)) {q : ℝ≥0∞} (hη' : ∀ j, MemLp (η' j) q)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ O) (heq : ∀ j, ∀ z ∈ tsupport χ, η j z = η' j z) (i : Fin m) :
    MemLp (fun z => χ z • transposeVec (B z) (fun j => η j z) i +
      ((fderiv ℝ χ z 1 : ℂ) + Complex.I * fderiv ℝ χ z Complex.I) * η i z) q := by
  have hfd := hχ.continuous_fderiv (by simp)
  have hω : Continuous fun z : ℂ =>
      ((fderiv ℝ χ z 1 : ℝ) : ℂ) + Complex.I * (fderiv ℝ χ z Complex.I : ℝ) :=
    (Complex.continuous_ofReal.comp (hfd.clm_apply continuous_const)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hfd.clm_apply continuous_const)))
  obtain ⟨M₁, hM₁⟩ := hc.isCompact.exists_bound_of_continuousOn
    (((hχ.continuous.continuousOn (s := tsupport χ)).smul (hB.mono hs)))
  obtain ⟨M₂, hM₂⟩ := hc.isCompact.exists_bound_of_continuousOn hω.continuousOn
  have hg : MemLp (fun z => ∑ j, ‖η' j z‖) q := memLp_finsetSum _ fun j _ => (hη' j).norm
  have hm : AEStronglyMeasurable (fun z => χ z • transposeVec (B z) (fun j => η j z) i +
      ((fderiv ℝ χ z 1 : ℂ) + Complex.I * fderiv ℝ χ z Complex.I) * η i z) volume :=
    (integrable_smul_transposeVec hO hB hη hχ.continuous hc hs i).1.add
      (hω.aestronglyMeasurable.mul (hη i).aestronglyMeasurable)
  refine hg.of_le_mul (c := 2 * max M₁ 0 + max M₂ 0) hm (Eventually.of_forall fun z => ?_)
  have hS : 0 ≤ ∑ j, ‖η' j z‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hS, add_mul (2 * max M₁ 0)]
  by_cases hz : z ∈ tsupport χ
  swap
  · simp [image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz]
    positivity
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    simp only [heq _ z hz]
    refine (mul_le_mul_of_nonneg_left (norm_transposeVec_le _ _ i) (norm_nonneg _)).trans ?_
    rw [mul_assoc 2, ← mul_assoc, mul_comm ‖χ z‖ 2, mul_assoc 2, mul_assoc 2, ← mul_assoc ‖χ z‖]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hS) zero_le_two
    have := hM₁ z hz
    rw [Pi.smul_apply', norm_smul] at this
    exact this.trans (le_max_left _ _)
  · rw [norm_mul, heq i z hz]
    exact mul_le_mul ((hM₂ z hz).trans (le_max_left _ _))
      (Finset.single_le_sum (fun j _ => norm_nonneg (η' j z)) (Finset.mem_univ i))
      (norm_nonneg _) (le_max_right _ _)

/-- A functional bounded in `L^p`, `2 ≤ p` finite, that kills the image of `∂_s + i ∂_t + B` has a
continuous density near every point. -/
theorem exists_continuous_density (hO : IsOpen O) {p : ℝ≥0} (hp : 2 ≤ p) (hB : ContinuousOn B O)
    {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → Fin m → ℂ) p volume).toReal)
    (hker : ∀ ξ : ℂ → Fin m → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ O → ∀ f : continuousTests (Fin m → ℂ) O, (∀ z, (f : ℂ → Fin m → ℂ) z =
        fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I + B z (ξ z)) → l f = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ O) :
    ∃ r > 0, closedBall z₀ r ⊆ O ∧ ∃ η : Fin m → ℂ → ℂ, (∀ i, Continuous (η i)) ∧
      ∀ f : continuousTests (Fin m → ℂ) O, tsupport (f : ℂ → Fin m → ℂ) ⊆ closedBall z₀ r →
        l f = ∫ z, ∑ i, (η i z * (f : ℂ → Fin m → ℂ) z i).re := by
  obtain ⟨R, hR, hRO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz₀)
  have hsub : closedBall z₀ (R / 2) ⊆ O :=
    (closedBall_subset_closedBall (by linarith)).trans hRO
  obtain ⟨C', -, hb⟩ := exists_bound_two hO hp hB hC hl hker (half_pos hR) (half_lt_self hR) hRO
  obtain ⟨η, hη, hrep⟩ := exists_density_two hsub hb
  have hηl : ∀ i, LocallyIntegrable (η i) := fun i => (hη i).locallyIntegrable one_le_two
  have hT : ∀ i, ∀ ψ : ℂ → ℝ, Continuous ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ closedBall z₀ (R / 2) →
      Integrable fun z => ψ z • transposeVec (B z) (fun j => η j z) i := fun i ψ hψ hψc hψs =>
    integrable_smul_transposeVec hO hB hηl hψ hψc (hψs.trans hsub) i
  have hweak : ∀ i, ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ closedBall z₀ (R / 2) → ∫ z, φ z • transposeVec (B z) (fun j => η j z) i =
      -∫ z, ((fderiv ℝ φ z 1 : ℂ) + Complex.I * fderiv ℝ φ z Complex.I) * η i z :=
    fun i φ hφ hc hs => weak_equation_of_density hO hB hker hsub hηl
      (fun f hf => (hrep f hf).2) hφ hc hs i
  set χ₀ : ContDiffBump z₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  set χ₁ : ContDiffBump z₀ := ⟨R / 8, R / 4, by positivity, by linarith⟩
  set Rb := ‖z₀‖ + R
  have hball : ∀ r ≤ R, closedBall z₀ r ⊆ closedBall (0 : ℂ) Rb := fun r hr z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_le_norm_add_norm_sub' z z₀]
  have hcut : ∀ (χ : ContDiffBump z₀) (i : Fin m),
      MemLp (fun z => (χ z : ℂ) * η i z) 2 := fun χ i =>
    (hη i).of_le_mul (c := 1)
      ((Complex.continuous_ofReal.comp χ.continuous).aestronglyMeasurable.mul (hη i).1)
      (Eventually.of_forall fun z => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
        exact mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _))
  have hsupp : ∀ (χ : ContDiffBump z₀) (i : Fin m), χ.rOut ≤ R →
      (fun z => (χ z : ℂ) * η i z).support ⊆ closedBall 0 Rb := fun χ i hχ z hz => by
    refine hball _ hχ ?_
    rw [← χ.tsupport_eq]
    exact subset_tsupport _ fun h => hz (by simp [h])
  have h4 : ∀ i, MemLp (fun z => (χ₀ z : ℂ) * η i z) 4 := fun i =>
    memLp_four_of_weak_dbar (hcut χ₀ i)
      (memLp_cutoff_transpose hO hB hηl hη χ₀.contDiff χ₀.hasCompactSupport
        (by rw [χ₀.tsupport_eq]; exact hsub) (fun _ _ _ => rfl) i)
      (hsupp χ₀ i (by simp [χ₀]; linarith))
      fun φ hφ hφc => weak_cutoff (hηl i) (hT i) (hweak i) χ₀.contDiff χ₀.hasCompactSupport
        (le_of_eq χ₀.tsupport_eq) hφ hφc
  have hco : ∀ i, ∃ v : ℂ → ℂ, Continuous v ∧ (fun z => (χ₁ z : ℂ) * η i z) =ᵐ[volume] v :=
    fun i => by
    have hs₁ : tsupport χ₁ ⊆ closedBall z₀ (R / 2) := by
      rw [χ₁.tsupport_eq]
      exact closedBall_subset_closedBall (by simp [χ₁]; linarith)
    refine exists_continuous_of_weak_dbar (hcut χ₁ i) (memLp_cutoff_transpose hO hB hηl
      h4 χ₁.contDiff χ₁.hasCompactSupport (hs₁.trans hsub) (fun j z hz => ?_) i)
      (hsupp χ₁ i (by simp [χ₁]; linarith))
      fun φ hφ hφc => weak_cutoff (hηl i) (hT i) (hweak i) χ₁.contDiff χ₁.hasCompactSupport
        hs₁ hφ hφc
    rw [χ₁.tsupport_eq] at hz
    simp [χ₀.one_of_mem_closedBall hz]
  choose v hv hvae using hco
  refine ⟨R / 8, by positivity, (closedBall_subset_closedBall (by linarith)).trans hRO, v, hv,
    fun f hf => ?_⟩
  rw [(hrep f (hf.trans (closedBall_subset_closedBall (by linarith)))).2]
  refine integral_congr_ae ?_
  filter_upwards [eventually_all.2 hvae] with z hz
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hfz : z ∈ tsupport (f : ℂ → Fin m → ℂ)
  · rw [← hz i, χ₁.one_of_mem_closedBall (hf hfz)]
    simp
  · simp [image_eq_zero_of_notMem_tsupport hfz]

/-- Zeros spread: near every point, if the functional kills the maps supported close to a nearby
point, it kills those supported close to the point. -/
theorem exists_nhds_vanishing (hO : IsOpen O) {p : ℝ≥0} (hp : 2 ≤ p) (hB : ContinuousOn B O)
    {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → Fin m → ℂ) p volume).toReal)
    (hker : ∀ ξ : ℂ → Fin m → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ O → ∀ f : continuousTests (Fin m → ℂ) O, (∀ z, (f : ℂ → Fin m → ℂ) z =
        fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I + B z (ξ z)) → l f = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ O) :
    ∃ W ∈ 𝓝 z₀, ∀ a ∈ W, (∃ δ > 0, ∀ f : continuousTests (Fin m → ℂ) O,
        tsupport (f : ℂ → Fin m → ℂ) ⊆ closedBall a δ → l f = 0) →
      ∃ δ > 0, ∀ f : continuousTests (Fin m → ℂ) O,
        tsupport (f : ℂ → Fin m → ℂ) ⊆ closedBall z₀ δ → l f = 0 := by
  obtain ⟨r, hr, hrO, η, hη, hrep⟩ := exists_continuous_density hO hp hB hC hl hker hz₀
  refine ⟨ball z₀ (r / 8), ball_mem_nhds _ (by positivity), fun a ha ⟨δ, hδ, hzero⟩ => ?_⟩
  rw [mem_ball] at ha
  set χ : ContDiffBump z₀ := ⟨3 * r / 4, r, by positivity, by linarith⟩
  have hχs : tsupport χ ⊆ closedBall z₀ r := le_of_eq χ.tsupport_eq
  set ω : ℂ → ℂ := fun z => (fderiv ℝ χ z 1 : ℂ) + Complex.I * fderiv ℝ χ z Complex.I with hω
  set v : Fin m → ℂ → ℂ := fun i z => (χ z : ℂ) * η i z with hvdef
  set g : Fin m → ℂ → ℂ := fun i z =>
    χ z • transposeVec (B z) (fun j => η j z) i + ω z * η i z with hgdef
  have hηl : ∀ i, LocallyIntegrable (η i) := fun i => (hη i).locallyIntegrable
  have hωc : Continuous ω := by
    have h := (χ.contDiff (n := 1)).continuous_fderiv one_ne_zero
    exact (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)))
  -- the density vanishes on a small disc around `a`
  set δ' := min δ (r / 8)
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hη0 : ∀ i, EqOn (η i) 0 (ball a δ') := by
    intro i z hz
    by_contra hne
    rw [mem_ball] at hz
    set d := δ' - dist z a
    have hd : 0 < d := sub_pos.2 hz
    set β : ContDiffBump z := ⟨d / 2, d, half_pos hd, half_lt_self hd⟩
    set f : ℂ → Fin m → ℂ := fun y => (Pi.single i ((β y : ℂ) * conj (η i y)) : Fin m → ℂ)
    have hfs : tsupport f ⊆ closedBall z d := by
      rw [← β.tsupport_eq]
      refine closure_mono fun y hy => ?_
      contrapose! hy
      simp only [Function.notMem_support] at hy ⊢
      simp [f, hy]
    have hfa : tsupport f ⊆ closedBall a δ := hfs.trans (closedBall_subset_closedBall'
      (by linarith [min_le_left δ (r / 8)]))
    have hfr : tsupport f ⊆ closedBall z₀ r := hfs.trans (closedBall_subset_closedBall' (by
      linarith [min_le_right δ (r / 8), dist_triangle z a z₀]))
    have hmem : f ∈ continuousTests (Fin m → ℂ) O :=
      ⟨(ContinuousLinearMap.single ℝ (fun _ : Fin m => ℂ) i).continuous.comp
        ((Complex.continuous_ofReal.comp β.continuous).mul
          (Complex.continuous_conj.comp (hη i))),
      HasCompactSupport.intro (isCompact_closedBall z d) fun y hy =>
        image_eq_zero_of_notMem_tsupport fun h => hy (hfs h), hfr.trans hrO⟩
    have h0 := hzero ⟨f, hmem⟩ hfa
    rw [hrep ⟨f, hmem⟩ hfr] at h0
    set F : ℂ → ℝ := fun y => β y * ‖η i y‖ ^ 2
    have hpt : ∀ y, ∑ j, (η j y * f y j).re = F y := fun y => by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [f, Pi.single_eq_of_ne hj]) (by simp)]
      simp [f, F, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    simp only [hpt] at h0
    have hpos : 0 < ∫ y, F y :=
      (β.continuous.mul ((hη i).norm.pow 2)).integral_pos_of_hasCompactSupport_nonneg_nonzero
        (β.hasCompactSupport.mul_right) (fun y => mul_nonneg β.nonneg (sq_nonneg _))
        (x := z) (by
          simp [F, β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le),
            show η i z ≠ 0 by simpa using hne])
    linarith
  -- spreading
  have hv : ∀ i, Continuous (v i) := fun i =>
    (Complex.continuous_ofReal.comp χ.continuous).mul (hη i)
  have hg : ∀ i, Continuous (g i) := fun i =>
    (continuous_smul_transposeVec hO hB hη χ.continuous (hχs.trans hrO) i).add (hωc.mul (hη i))
  set Rb := ‖z₀‖ + r
  have hRb : closedBall z₀ r ⊆ closedBall (0 : ℂ) Rb := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_le_norm_add_norm_sub' z z₀]
  have hout : ∀ z ∉ closedBall z₀ r, ∀ i, v i z = 0 ∧ g i z = 0 := fun z hz i => by
    have hz' : z ∉ tsupport χ := fun h => hz (hχs h)
    simp [hvdef, hgdef, hω, image_eq_zero_of_notMem_tsupport hz', fderiv_of_notMem_tsupport ℝ hz']
  have hone : ∀ z ∈ ball a (r / 2), χ z = 1 ∧ ω z = 0 := fun z hz => by
    rw [mem_ball] at hz
    have hnear : (χ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1 :=
      χ.eventuallyEq_one_of_mem_ball (by
        rw [mem_ball]; simp only [χ]; linarith [dist_triangle z a z₀])
    exact ⟨hnear.eq_of_nhds, by simp [hω, hnear.fderiv_eq]⟩
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn (hB.mono hrO)
  have hvan := eqOn_zero_of_weak_dbar_le hv hg
    (fun i z hz => hRb (by_contra fun h => hz (hout z h i).1))
    (fun i z hz => hRb (by_contra fun h => hz (hout z h i).2))
    (fun i φ hφ hφc => weak_cutoff (hηl i)
      (fun ψ hψ hψc hψs => integrable_smul_transposeVec hO hB hηl hψ hψc (hψs.trans hrO) i)
      (fun φ hφ hc hs => weak_equation_of_density hO hB hker hrO hηl hrep hφ hc hs i)
      χ.contDiff χ.hasCompactSupport hχs hφ hφc)
    (a := a) (b := r / 2) (M := 2 * M₁) hδ' (fun z hz i => ?_)
    fun i z hz => by simp [hvdef, show η i z = 0 from hη0 i hz]
  · refine ⟨r / 8, by positivity, fun f hf => ?_⟩
    rw [hrep f (hf.trans (closedBall_subset_closedBall (by linarith)))]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => Finset.sum_eq_zero fun i _ => ?_)
    by_cases hfz : z ∈ tsupport (f : ℂ → Fin m → ℂ)
    · have hz := hf hfz
      rw [mem_closedBall] at hz
      have hzb : z ∈ ball a (r / 2) := mem_ball.2 (by linarith [dist_triangle_right z a z₀])
      have h := hvan i hzb
      simp only [hvdef, (hone z hzb).1, Complex.ofReal_one, one_mul, Pi.zero_apply] at h
      simp [h]
    · simp [image_eq_zero_of_notMem_tsupport hfz]
  · simp only [hgdef, hvdef, (hone z hz).1, (hone z hz).2, one_smul, zero_mul, add_zero,
      Complex.ofReal_one, one_mul]
    refine (norm_transposeVec_le _ _ i).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun j _ => norm_nonneg _))
    rw [mem_ball] at hz
    linarith [hM₁ z (mem_closedBall.2 (by linarith [dist_triangle z a z₀]))]

end FloerAnalysis
