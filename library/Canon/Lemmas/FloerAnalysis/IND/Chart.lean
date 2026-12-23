/-
Changes of charts of a Riemann surface and their derivatives.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Changes of charts of a Riemann surface

For two charts `φ`, `ψ` of the maximal atlas of a Riemann surface the change of charts `ψ ∘ φ⁻¹`
is holomorphic where it is defined, its derivative multiplies along a third chart and does not
vanish, and its difference quotients are continuous in both points.

## Main results

* `FloerAnalysis.ChartChange.deriv_mul_deriv`: the chain rule for three charts.
* `FloerAnalysis.ChartChange.exists_slope`: the difference quotient of two charts is continuous
  on pairs of points of both domains and does not vanish.
-/

noncomputable section

namespace FloerAnalysis

namespace ChartChange

open Set Filter
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {φ ψ χ : OpenPartialHomeomorph S ℂ}

/-- The change of charts is analytic where it is defined. -/
theorem contDiffOn (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContDiffOn ℂ ω (ψ ∘ φ.symm) (φ.symm ≫ₕ ψ).source := by
  have hcomp := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas hφ hψ
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
  have := hcomp.1
  simpa [contDiffPregroupoid, Function.comp_def] using this

omit [ChartedSpace ℂ S] in
/-- The image of a point of both domains is a point where the change of charts is defined. -/
theorem apply_mem_source {p : S} (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) :
    φ p ∈ (φ.symm ≫ₕ ψ).source := by
  refine ⟨φ.map_source hpφ, ?_⟩
  simpa [φ.left_inv hpφ] using hpψ

/-- The change of charts is strictly differentiable at a point of both domains. -/
theorem hasStrictDerivAt (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S} (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) :
    HasStrictDerivAt (ψ ∘ φ.symm) (deriv (ψ ∘ φ.symm) (φ p)) (φ p) :=
  ((contDiffOn hφ hψ).contDiffAt ((φ.symm ≫ₕ ψ).open_source.mem_nhds
    (apply_mem_source hpφ hpψ))).hasStrictDerivAt (by simp)

/-- The derivatives of changes of charts multiply. -/
theorem deriv_mul_deriv (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {p : S} (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) (hpχ : p ∈ χ.source) :
    deriv (χ ∘ ψ.symm) (ψ p) * deriv (ψ ∘ φ.symm) (φ p) = deriv (χ ∘ φ.symm) (φ p) := by
  have h1 := (hasStrictDerivAt hψ hχ hpψ hpχ).hasDerivAt
  have h2 := (hasStrictDerivAt hφ hψ hpφ hpψ).hasDerivAt
  have h3 := h1.comp_of_eq (φ p) h2 (by simp [φ.left_inv hpφ])
  refine ((h3.congr_of_eventuallyEq ?_).deriv).symm
  have hev : ∀ᶠ z in 𝓝 (φ p), φ.symm z ∈ ψ.source :=
    (φ.continuousAt_symm (φ.map_source hpφ)).preimage_mem_nhds
      (ψ.open_source.mem_nhds (by rwa [φ.left_inv hpφ]))
  filter_upwards [hev] with z hz
  simp [ψ.left_inv hz]

omit [ChartedSpace ℂ S] in
/-- The change of a chart to itself has derivative one. -/
theorem deriv_self {p : S} (hp : p ∈ φ.source) : deriv (φ ∘ φ.symm) (φ p) = 1 := by
  have : (φ ∘ φ.symm) =ᶠ[𝓝 (φ p)] id := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hp)] with z hz
    simp [φ.right_inv hz]
  rw [this.deriv_eq, deriv_id]

/-- The derivative of a change of charts does not vanish. -/
theorem deriv_ne_zero (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S} (hpφ : p ∈ φ.source) (hpψ : p ∈ ψ.source) :
    deriv (ψ ∘ φ.symm) (φ p) ≠ 0 := fun h => by
  have := deriv_mul_deriv hφ hψ hφ hpφ hpψ hpφ
  rw [h, mul_zero, deriv_self hpφ] at this
  exact zero_ne_one this

/-- The derivative of a change of charts depends continuously on the point. -/
theorem continuousOn_deriv (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContinuousOn (fun p => deriv (ψ ∘ φ.symm) (φ p)) (φ.source ∩ ψ.source) :=
  ((contDiffOn hφ hψ).continuousOn_deriv_of_isOpen (φ.symm ≫ₕ ψ).open_source (by simp)).comp
    (φ.continuousOn.mono inter_subset_left) fun _ hp => apply_mem_source hp.1 hp.2

/-- The derivative of a change of charts, in the coordinate of the first chart, is smooth. -/
theorem contDiffOn_deriv (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContDiffOn ℂ ω (deriv (ψ ∘ φ.symm)) (φ.symm ≫ₕ ψ).source :=
  (contDiffOn hφ hψ).deriv_of_isOpen (φ.symm ≫ₕ ψ).open_source (by simp)

/-- The difference quotient of the change of charts, at a pair of points of the coordinate of the
first chart. -/
theorem continuousAt_slope (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {z w : ℂ} (hz : z ∈ (φ.symm ≫ₕ ψ).source)
    (hw : w ∈ (φ.symm ≫ₕ ψ).source) :
    ContinuousAt (fun x : ℂ × ℂ => dslope (ψ ∘ φ.symm) x.1 x.2) (z, w) := by
  set h := ψ ∘ φ.symm with hh
  have hU := (φ.symm ≫ₕ ψ).open_source
  have hc : ∀ x ∈ (φ.symm ≫ₕ ψ).source, ContinuousAt h x := fun x hx =>
    (contDiffOn hφ hψ).continuousOn.continuousAt (hU.mem_nhds hx)
  by_cases hzw : z = w
  · subst hzw
    have hs : HasStrictDerivAt h (deriv h z) z :=
      ((contDiffOn hφ hψ).contDiffAt (hU.mem_nhds hz)).hasStrictDerivAt (by simp)
    have hd : ContinuousAt (deriv h) z :=
      ((contDiffOn_deriv hφ hψ).continuousOn).continuousAt (hU.mem_nhds hz)
    rw [ContinuousAt, dslope_same, Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Asymptotics.isLittleO_iff.1 hs.hasStrictFDerivAt.isLittleO) (half_pos hε)
    have h2 := (hd.comp_of_eq (continuous_fst.continuousAt (x := (z, z))) rfl).eventually
      (Metric.ball_mem_nhds (deriv h z) (half_pos hε))
    filter_upwards [h1, h2] with x hx hx2
    simp only [Function.comp_apply] at hx2
    by_cases hx12 : x.1 = x.2
    · rw [hx12, dslope_same, dist_eq_norm]
      rw [hx12, dist_eq_norm] at hx2
      linarith
    · rw [dslope_of_ne _ (Ne.symm hx12), slope_def_field, dist_eq_norm]
      have hne : x.2 - x.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hx12)
      have h3 : (h x.2 - h x.1) / (x.2 - x.1) - deriv h z =
          (h x.1 - h x.2 - deriv h z * (x.1 - x.2)) / (x.1 - x.2) := by
        field_simp [hne, sub_ne_zero.2 hx12]
        ring
      rw [h3, norm_div, div_lt_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hx12))]
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hx
      rw [mul_comm (x.1 - x.2) (deriv h z)] at hx
      refine lt_of_le_of_lt hx ?_
      exact mul_lt_mul_of_pos_right (half_lt_self hε) (norm_pos_iff.2 (sub_ne_zero.2 hx12))
  · have hev : (fun x : ℂ × ℂ => dslope h x.1 x.2) =ᶠ[𝓝 (z, w)]
        fun x => (h x.2 - h x.1) / (x.2 - x.1) := by
      filter_upwards [isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hzw] with x hx
      rw [dslope_of_ne _ (Ne.symm hx), slope_def_field]
    refine ContinuousAt.congr ?_ hev.symm
    exact (((hc w hw).comp_of_eq continuous_snd.continuousAt rfl).sub
      ((hc z hz).comp_of_eq continuous_fst.continuousAt rfl)).div
      (continuous_snd.sub continuous_fst).continuousAt (sub_ne_zero.2 (Ne.symm hzw))

/-- The coordinate differences of two charts differ by a factor that is continuous and non-zero
on the pairs of points of both domains; on the diagonal it is the derivative of the change of
charts. -/
theorem exists_slope (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ∃ g : S → S → ℂ, ContinuousOn (fun x : S × S => g x.1 x.2)
        ((φ.source ∩ ψ.source) ×ˢ (φ.source ∩ ψ.source)) ∧
      ∀ p ∈ φ.source ∩ ψ.source, g p p = deriv (ψ ∘ φ.symm) (φ p) ∧
        ∀ q ∈ φ.source ∩ ψ.source, g p q ≠ 0 ∧ ψ q - ψ p = g p q * (φ q - φ p) := by
  refine ⟨fun p q => dslope (ψ ∘ φ.symm) (φ p) (φ q), ?_,
    fun p hp => ⟨dslope_same _ _, fun q hq => ⟨?_, ?_⟩⟩⟩
  · intro x hx
    have h := continuousAt_slope hφ hψ (apply_mem_source hx.1.1 hx.1.2)
      (apply_mem_source hx.2.1 hx.2.2)
    have h1 : ContinuousAt (fun x : S × S => φ x.1) x :=
      (φ.continuousAt hx.1.1).comp_of_eq continuous_fst.continuousAt rfl
    have h2 : ContinuousAt (fun x : S × S => φ x.2) x :=
      (φ.continuousAt hx.2.1).comp_of_eq continuous_snd.continuousAt rfl
    exact (ContinuousAt.comp_of_eq (f := fun x : S × S => (φ x.1, φ x.2))
      (g := fun x : ℂ × ℂ => dslope (ψ ∘ φ.symm) x.1 x.2) h (h1.prodMk h2) rfl).continuousWithinAt
  · dsimp only
    by_cases h : φ q = φ p
    · rw [h, dslope_same]
      exact deriv_ne_zero hφ hψ hp.1 hp.2
    · rw [dslope_of_ne _ h, slope_def_field]
      refine div_ne_zero (sub_ne_zero.2 fun e => h ?_) (sub_ne_zero.2 h)
      simp only [Function.comp_apply, φ.left_inv hp.1, φ.left_inv hq.1] at e
      rw [ψ.injOn hq.2 hp.2 e]
  · have := sub_smul_dslope (ψ ∘ φ.symm) (φ p) (φ q)
    simp only [Function.comp_apply, φ.left_inv hp.1, φ.left_inv hq.1, smul_eq_mul] at this
    rw [← this, mul_comm]

end ChartChange

end FloerAnalysis
