/-
Gradients of functions on a Riemann surface, read in charts, for conformal metrics.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.IND.Chart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.PartitionOfUnity

/-!
# Gradients on a Riemann surface

The differential of a real function at a point of a Riemann surface is, in the chart at the
point, the real part of the product with the conjugate of one complex number, the flat gradient.
In another holomorphic chart the flat gradient is divided by the conjugate of the derivative of
the change of charts, so that its product with a conformal factor is a vector, the gradient for
a conformal metric.  A compact surface carries continuous conformal factors.

## Main results

* `FloerAnalysis.RegionIndex.chartGradient_eq`: the change of the flat gradient under charts.
* `FloerAnalysis.RegionIndex.exists_conformalFactor`: conformal factors exist.
* `FloerAnalysis.RegionIndex.continuousOn_gradient`: the gradient of a continuously
  differentiable function is continuous in every chart.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The complex number `g` with `L v = re (conj g * v)` for a real functional `L` of the plane. -/
def dualVector (L : ℂ →L[ℝ] ℝ) : ℂ := ⟨L 1, L Complex.I⟩

/-- A functional is given by its vector. -/
theorem apply_eq_re (L : ℂ →L[ℝ] ℝ) (v : ℂ) : L v = (conj (dualVector L) * v).re := by
  conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by apply Complex.ext <;> simp]
  rw [map_add, map_smul, map_smul]
  simp [dualVector]
  ring

/-- The vector is determined by the functional. -/
theorem eq_dualVector {L : ℂ →L[ℝ] ℝ} {g : ℂ} (h : ∀ v, L v = (conj g * v).re) :
    dualVector L = g := by
  apply Complex.ext
  · simpa [dualVector] using h 1
  · simpa [dualVector] using h Complex.I

/-- A functional vanishes exactly when its vector does. -/
theorem dualVector_eq_zero {L : ℂ →L[ℝ] ℝ} : dualVector L = 0 ↔ L = 0 := by
  refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => ?_⟩
  · rw [apply_eq_re, h]
    simp
  · rw [h]
    rfl

/-- The flat gradient of `f` at `p` in the chart at `p`. -/
def chartGradient (f : S → ℝ) (p : S) : ℂ :=
  dualVector (fderiv ℝ (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))

/-- The flat gradient depends only on the germ of the function. -/
theorem chartGradient_congr {f g : S → ℝ} {p : S} (h : f =ᶠ[𝓝 p] g) :
    chartGradient f p = chartGradient g p := by
  unfold chartGradient
  congr 1
  refine Filter.EventuallyEq.fderiv_eq ?_
  have := ((chartAt ℂ p).continuousAt_symm
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p))).tendsto
  rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at this
  exact this.eventually h

/-- The derivative at `p` of the change from the chart at `p` to the chart `φ`. -/
abbrev toChart (φ : OpenPartialHomeomorph S ℂ) (p : S) : ℂ :=
  deriv (φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)

variable [RiemannSurface S]

/-- The charts at the points are in the maximal atlas. -/
theorem chartAt_mem (p : S) : chartAt ℂ p ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
  IsManifold.chart_mem_maximalAtlas p

/-- The derivative of the change to a chart does not vanish. -/
theorem toChart_ne_zero {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S} (hp : p ∈ φ.source) : toChart φ p ≠ 0 :=
  ChartChange.deriv_ne_zero (chartAt_mem p) hφ (mem_chart_source ℂ p) hp

/-- The changes from the charts at the points to two charts differ by the change of the two. -/
theorem deriv_mul_toChart {φ ψ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {p : S} (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) :
    deriv (ψ ∘ φ.symm) (φ p) * toChart φ p = toChart ψ p :=
  ChartChange.deriv_mul_deriv (chartAt_mem p) hφ hψ (mem_chart_source ℂ p) hpφ hpψ

/-- A smooth function read in a chart of the holomorphic atlas is smooth. -/
theorem contDiffOn_comp_symm {n : ℕ∞} {f : S → ℝ} {U : Set S}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) n f U) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContDiffOn ℝ n (f ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' U) := by
  have hφn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n φ.symm φ.target := by
    intro z hz
    have hp := φ.map_target hz
    have hs : ContDiffAt ℝ n (chartAt ℂ (φ.symm z) ∘ φ.symm) z := by
      have h := ((ChartChange.contDiffOn hφ (chartAt_mem (φ.symm z))).contDiffAt
        ((φ.symm ≫ₕ chartAt ℂ (φ.symm z)).open_source.mem_nhds
          ⟨hz, mem_chart_source ℂ (φ.symm z)⟩)).restrict_scalars ℝ
      exact h.of_le le_top
    refine ((?_ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n
      ((chartAt ℂ (φ.symm z)).symm ∘ (chartAt ℂ (φ.symm z) ∘ φ.symm)) z).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
    · have h := (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := (n : ℕ∞ω))
        (x := φ.symm z)).contMDiffAt
        ((chartAt ℂ (φ.symm z)).open_target.mem_nhds
          ((chartAt ℂ (φ.symm z)).map_source (mem_chart_source ℂ (φ.symm z))))
      exact h.comp z hs.contMDiffAt
    · filter_upwards [(φ.continuousAt_symm hz).preimage_mem_nhds
        ((chartAt ℂ (φ.symm z)).open_source.mem_nhds (mem_chart_source ℂ (φ.symm z)))] with w hw
      exact ((chartAt ℂ (φ.symm z)).left_inv hw).symm
  have h := hf.comp (hφn.mono inter_subset_left) (fun z hz => hz.2)
  exact contMDiffOn_iff_contDiffOn.1 h

/-- **The flat gradient in another chart.** -/
theorem chartGradient_eq {f : S → ℝ} {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S} (hp : p ∈ φ.source)
    (hf : DifferentiableAt ℝ (f ∘ φ.symm) (φ p)) :
    chartGradient f p = conj (toChart φ p) * dualVector (fderiv ℝ (f ∘ φ.symm) (φ p)) := by
  set ψ := chartAt ℂ p with hψdef
  have hψ := chartAt_mem p
  have hd : HasDerivAt (φ ∘ ψ.symm) (toChart φ p) (ψ p) :=
    (ChartChange.hasStrictDerivAt hψ hφ (mem_chart_source ℂ p) hp).hasDerivAt
  have hR := hd.complexToReal_fderiv
  have hval : (φ ∘ ψ.symm) (ψ p) = φ p := by
    simp [hψdef, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  have hL := hf.hasFDerivAt
  rw [← hval] at hL
  have hcomp := hL.comp (ψ p) hR
  have heq : f ∘ ψ.symm =ᶠ[𝓝 (ψ p)] (f ∘ φ.symm) ∘ (φ ∘ ψ.symm) := by
    filter_upwards [(ψ.continuousAt_symm (ψ.map_source (mem_chart_source ℂ p))).preimage_mem_nhds
      (φ.open_source.mem_nhds (by rwa [ψ.left_inv (mem_chart_source ℂ p)]))] with z hz
    simp [φ.left_inv hz]
  unfold chartGradient
  rw [heq.fderiv_eq, hcomp.fderiv, hval]
  refine eq_dualVector fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, apply_eq_re, map_mul, Complex.conj_conj]
  simp [mul_comm, mul_assoc]

/-- A positive function `k` on the surface is a *conformal factor* when, multiplied by the
squared length of a vector of length one of the chart `φ`, it is continuous in every chart. -/
def IsConformalFactor (k : S → ℝ) : Prop :=
  (∀ p, 0 < k p) ∧ ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (fun p => k p * Complex.normSq (toChart φ p)) φ.source

/-- **Conformal factors exist.** -/
theorem exists_conformalFactor [CompactSpace S] :
    ∃ k : S → ℝ, IsConformalFactor k := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (isClosed_univ (X := S))
    (fun x : S => (chartAt ℂ x).source) (fun x => (chartAt ℂ x).open_source)
    fun x _ => mem_iUnion.2 ⟨x, mem_chart_source ℂ x⟩
  set k : S → ℝ := fun p => ∑ᶠ x, ρ x p / Complex.normSq (toChart (chartAt ℂ x) p) with hk
  have hsupp : ∀ p x, ρ x p ≠ 0 → p ∈ (chartAt ℂ x).source := fun p x h =>
    hρ x (subset_tsupport _ h)
  have hterm : ∀ p x, 0 ≤ ρ x p / Complex.normSq (toChart (chartAt ℂ x) p) := fun p x =>
    div_nonneg (ρ.nonneg x p) (Complex.normSq_nonneg _)
  refine ⟨k, fun p => ?_, fun φ hφ => ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, ρ x p ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := ρ.sum_eq_one (mem_univ p)
      rw [finsum_eq_zero_of_forall_eq_zero h] at h1
      exact zero_ne_one h1
    refine finsum_pos (hterm p) ⟨x, div_pos ((ρ.nonneg x p).lt_of_ne' hx)
      (Complex.normSq_pos.2 (toChart_ne_zero (chartAt_mem x) (hsupp p x hx)))⟩ ?_
    exact (ρ.locallyFinite.point_finite p).subset fun i hi => by
      simp only [Function.mem_support, ne_eq] at hi ⊢
      exact fun h => hi (by simp [show ρ i p = 0 from h])
  · set F : S → S → ℝ := fun x p =>
      ρ x p * Complex.normSq (deriv (φ ∘ (chartAt ℂ x).symm) (chartAt ℂ x p)) with hF
    have hcont : ∀ x, ContinuousOn (F x) φ.source := by
      intro x p hp
      by_cases hx : p ∈ tsupport (ρ x)
      · have h := (ChartChange.continuousOn_deriv (chartAt_mem x) hφ).continuousAt
          (((chartAt ℂ x).open_source.inter φ.open_source).mem_nhds ⟨hρ x hx, hp⟩)
        exact ((ρ x).continuous.continuousAt.mul
          (Complex.continuous_normSq.continuousAt.comp h)).continuousWithinAt
      · refine ContinuousAt.continuousWithinAt ((continuousAt_const (y := (0 : ℝ))).congr ?_)
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with q hq
        simp [hF, show ρ x q = 0 from image_eq_zero_of_notMem_tsupport hq]
    have hlf : LocallyFinite fun x => Function.support (F x) :=
      ρ.locallyFinite.subset fun x q hq => by
        simp only [hF, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hq ⊢
        exact hq.1
    refine ContinuousOn.congr (f := fun p => ∑ᶠ x, F x p) ?_ fun p hp => ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_finsum (fun x => (hcont x).domRestrict)
        (hlf.preimage_continuous continuous_subtype_val)
    · show k p * _ = _
      rw [hk, finsum_mul]
      refine finsum_congr fun x => ?_
      by_cases h : ρ x p = 0
      · simp [hF, h]
      · have hpx := hsupp p x h
        rw [hF, ← deriv_mul_toChart (chartAt_mem x) hφ hpx hp, map_mul]
        have := Complex.normSq_pos.2 (toChart_ne_zero (chartAt_mem x) hpx)
        field_simp

/-- The gradient of `f` at `p` for the conformal factor `k`, in the chart at `p`. -/
def gradient (k : S → ℝ) (f : S → ℝ) (p : S) : ℂ := k p * chartGradient f p

/-- In a chart the gradient is a positive multiple of the flat gradient of that chart. -/
theorem toChart_mul_gradient {k f : S → ℝ} {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S} (hp : p ∈ φ.source)
    (hf : DifferentiableAt ℝ (f ∘ φ.symm) (φ p)) :
    toChart φ p * gradient k f p = ((k p * Complex.normSq (toChart φ p) : ℝ) : ℂ) *
      dualVector (fderiv ℝ (f ∘ φ.symm) (φ p)) := by
  rw [gradient, chartGradient_eq hφ hp hf, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  ring

/-- **The gradient is continuous in every chart.** -/
theorem continuousOn_gradient {k f : S → ℝ} (hk : IsConformalFactor k) {U : Set S}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 f U) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContinuousOn (fun p => toChart φ p * gradient k f p) (φ.source ∩ U) := by
  have hc := contDiffOn_comp_symm (n := 1) hf hφ
  have ho : IsOpen (φ.target ∩ φ.symm ⁻¹' U) := φ.isOpen_inter_preimage_symm hU
  have hmaps : MapsTo φ (φ.source ∩ U) (φ.target ∩ φ.symm ⁻¹' U) := fun p hp =>
    ⟨φ.map_source hp.1, by simpa [φ.left_inv hp.1] using hp.2⟩
  have hdual : Continuous fun L : ℂ →L[ℝ] ℝ => dualVector L := by
    unfold dualVector
    have : (fun L : ℂ →L[ℝ] ℝ => (⟨L 1, L Complex.I⟩ : ℂ)) =
        fun L => ((L 1 : ℝ) : ℂ) + (L Complex.I : ℝ) * Complex.I :=
      funext fun L => (Complex.mk_eq_add_mul_I _ _)
    rw [this]
    fun_prop
  have hd := (hdual.comp_continuousOn (hc.continuousOn_fderiv_of_isOpen ho le_rfl)).comp
    (φ.continuousOn.mono inter_subset_left) hmaps
  refine (((Complex.continuous_ofReal.comp_continuousOn (hk.2 φ hφ)).mono
    inter_subset_left).mul hd).congr fun p hp => ?_
  exact toChart_mul_gradient hφ hp.1
    (((hc.differentiableOn one_ne_zero) _ (hmaps hp)).differentiableAt (ho.mem_nhds (hmaps hp)))

end RegionIndex

end FloerAnalysis

end
