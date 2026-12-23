import Canon.AlgebraicTopology.TQFT.Corners.Biadjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Manifold MorseDecomposition ClosedOrientedManifold Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section


local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "𝔼²" => EuclideanSpace ℝ (Fin 2)

namespace BirthDeathSaddle.Sanity

/-- The bilinear form `(v, w) ↦ 2c⟪v, w⟫`, the Hessian of `x ↦ c‖x‖²`. -/
def hessC (c : ℝ) : 𝔼² →L[ℝ] 𝔼² →L[ℝ] ℝ := (2 * c) • innerSL ℝ

/-- `hessC c v w = 2c⟪v, w⟫`. -/
theorem hessC_apply (c : ℝ) (v w : 𝔼²) : hessC c v w = 2 * c * ⟪v, w⟫ := rfl

/-- The derivative of `x ↦ c‖x‖²` at `x` is `hessC c x`. -/
theorem hasFDerivAt_cnormSq (c : ℝ) (x : 𝔼²) :
    HasFDerivAt (fun y : 𝔼² => c * ‖y‖ ^ 2) (hessC c x) x := by
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul c).congr_fderiv ?_
  ext w
  simp only [smul_apply, two_nsmul, add_apply, innerSL_apply_apply, smul_eq_mul, hessC_apply]
  ring

/-- The chart Hessian of `x ↦ c‖x‖²` on the model plane is `hessC c`. -/
theorem chartHessian_cnormSq (c : ℝ) (p : 𝔼²) :
    secondDerivInChart 𝓘(ℝ, 𝔼²) (fun y : 𝔼² => c * ‖y‖ ^ 2) p = hessC c := by
  have hd : fderiv ℝ (fun y : 𝔼² => c * ‖y‖ ^ 2) = ⇑(hessC c) :=
    funext fun x => (hasFDerivAt_cnormSq c x).fderiv
  simp only [secondDerivInChart, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id]
  rw [hd, ContinuousLinearMap.fderiv]

/-- The origin is a critical point of `x ↦ c‖x‖²`. -/
theorem mfderiv_cnormSq_zero (c : ℝ) :
    mfderiv 𝓘(ℝ, 𝔼²) 𝓘(ℝ) (fun y : 𝔼² => c * ‖y‖ ^ 2) 0 = 0 := by
  rw [mfderiv_eq_fderiv, (hasFDerivAt_cnormSq c 0).fderiv, map_zero]; rfl

/-- `x ↦ c‖x‖²` is `C²` at every point of the model plane. -/
theorem contMDiffAt_cnormSq (c : ℝ) (p : 𝔼²) :
    ContMDiffAt 𝓘(ℝ, 𝔼²) 𝓘(ℝ) 2 (fun y : 𝔼² => c * ‖y‖ ^ 2) p :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).contMDiff.contMDiffAt

/-- For `c ≠ 0` the form `hessC c` is nondegenerate. -/
theorem bijective_hessC {c : ℝ} (hc : c ≠ 0) : Function.Bijective (hessC c) := by
  refine ⟨fun v w h => ?_, fun φ => ⟨(InnerProductSpace.toDual ℝ 𝔼²).symm ((2 * c)⁻¹ • φ), ?_⟩⟩
  · refine ext_inner_right ℝ fun u => ?_
    have := congrArg (fun L => L u) h
    simp only [hessC_apply] at this
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hc) this
  · ext u
    rw [hessC_apply, InnerProductSpace.toDual_symm_apply, smul_apply, smul_eq_mul]
    field_simp

/-- `x ↦ ‖x‖²` has a birth (a minimum, index `0`) at the origin of `ℝ²`. -/
theorem isSurfaceCriticalPoint_normSq_birth :
    IsSurfaceCriticalPoint 𝓘(ℝ, 𝔼²) (fun y : 𝔼² => ‖y‖ ^ 2) .birth 0 := by
  have e : (fun y : 𝔼² => ‖y‖ ^ 2) = fun y => 1 * ‖y‖ ^ 2 := by simp
  rw [e]
  refine ⟨finrank_euclideanSpace_fin, contMDiffAt_cnormSq 1 0, mfderiv_cnormSq_zero 1, ?_, ?_⟩
  · rw [chartHessian_cnormSq]; exact bijective_hessC one_ne_zero
  rw [morseIndex, chartHessian_cnormSq]
  have : {n | ∃ V : Submodule ℝ 𝔼², Module.finrank ℝ V = n ∧
      ∀ v ∈ V, v ≠ 0 → hessC 1 v v < 0} = {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hessC_apply]
    constructor
    · rintro ⟨V, rfl, hV⟩
      have : V = ⊥ := (Submodule.eq_bot_iff V).2 fun v hv => by
        by_contra h0
        have := hV v hv h0
        nlinarith [real_inner_self_nonneg (x := v)]
      subst this; exact finrank_bot ℝ 𝔼²
    · rintro rfl
      exact ⟨⊥, finrank_bot ℝ 𝔼², fun v hv h0 => absurd ((Submodule.mem_bot ℝ).1 hv) h0⟩
  rw [this, csSup_singleton]; rfl

/-- `x ↦ -‖x‖²` has a death (a maximum, index `2`) at the origin of `ℝ²`. -/
theorem isSurfaceCriticalPoint_neg_normSq_death :
    IsSurfaceCriticalPoint 𝓘(ℝ, 𝔼²) (fun y : 𝔼² => -‖y‖ ^ 2) .death 0 := by
  have e : (fun y : 𝔼² => -‖y‖ ^ 2) = fun y => -1 * ‖y‖ ^ 2 := by simp
  rw [e]
  refine ⟨finrank_euclideanSpace_fin, contMDiffAt_cnormSq (-1) 0, mfderiv_cnormSq_zero (-1), ?_,
    ?_⟩
  · rw [chartHessian_cnormSq]; exact bijective_hessC (by norm_num)
  rw [morseIndex, chartHessian_cnormSq]
  refine IsGreatest.csSup_eq
    ⟨⟨⊤, by rw [finrank_top, finrank_euclideanSpace_fin]; rfl, fun v _ h0 => ?_⟩, ?_⟩
  · rw [hessC_apply]
    have := real_inner_self_pos.2 h0
    linarith
  · rintro n ⟨V, rfl, -⟩
    exact (Submodule.finrank_le V).trans_eq finrank_euclideanSpace_fin

/-- The constant function `0` on `ℝ²` (a degenerate critical point) is not a birth at the origin. -/
theorem not_isSurfaceCriticalPoint_zero_birth :
    ¬ IsSurfaceCriticalPoint 𝓘(ℝ, 𝔼²) (fun _ : 𝔼² => (0 : ℝ)) .birth 0 := fun h => by
  have e : (fun _ : 𝔼² => (0 : ℝ)) = fun y => 0 * ‖y‖ ^ 2 := by simp
  rw [e] at h
  have hb := h.2.2.2.1
  rw [chartHessian_cnormSq] at hb
  have := hb.1 (a₁ := EuclideanSpace.single 0 1) (a₂ := 0) (by ext u; simp [hessC_apply])
  simp at this

/-- `x ↦ x²` on the line has no birth at `0`: the kinds are defined on surfaces only. -/
theorem not_isSurfaceCriticalPoint_sq_line :
    ¬ IsSurfaceCriticalPoint 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2) .birth 0 := fun h => by
  have := h.1
  rw [Module.finrank_self] at this
  exact absurd this (by norm_num)

/-- `‖x‖²` with the value at the origin moved to `1`, discontinuous at `0`. Its
derivative is `hessC 1` everywhere, the junk value `0` at the origin included. -/
def gJ : 𝔼² → ℝ := fun y => if y = 0 then 1 else ‖y‖ ^ 2

/-- `gJ` is not continuous at the origin. -/
theorem not_continuousAt_gJ : ¬ ContinuousAt gJ 0 := fun hc => by
  have h1 : Tendsto gJ (𝓝[≠] (0 : 𝔼²)) (𝓝 1) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : 𝔼²)}ᶜ))
    simpa [gJ] using this
  have h0 : Tendsto gJ (𝓝[≠] (0 : 𝔼²)) (𝓝 0) := by
    have ht : Tendsto (fun y : 𝔼² => ‖y‖ ^ 2) (𝓝[≠] (0 : 𝔼²)) (𝓝 0) := by
      have := ((continuous_norm.pow 2).tendsto (0 : 𝔼²)).mono_left
        (nhdsWithin_le_nhds (s := {(0 : 𝔼²)}ᶜ))
      simpa [Pi.pow_def] using this
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    simp [gJ, hy']
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- A function discontinuous at the origin has no birth there, although its junk derivative and
chart Hessian at the origin are those of `‖x‖²`. -/
theorem not_isSurfaceCriticalPoint_gJ_birth :
    ¬ IsSurfaceCriticalPoint 𝓘(ℝ, 𝔼²) gJ .birth 0 := fun h =>
  not_continuousAt_gJ h.2.1.continuousAt

/-- A surface whose critical point is a birth has no incoming circle. -/
theorem isEmpty_ends_in_of_criticalType_eq_birth :
    ∀ e : ElementaryType, e.criticalType = .birth → IsEmpty e.ends.1
  | .cap, _ => inferInstanceAs (IsEmpty Empty)
  | .cup, h => nomatch h
  | .pants, h => nomatch h
  | .copants, h => nomatch h

/-- A surface whose critical point is a death has no outgoing circle. -/
theorem isEmpty_ends_out_of_criticalType_eq_death :
    ∀ e : ElementaryType, e.criticalType = .death → IsEmpty e.ends.2
  | .cup, _ => inferInstanceAs (IsEmpty Empty)
  | .cap, h => nomatch h
  | .pants, h => nomatch h
  | .copants, h => nomatch h

end BirthDeathSaddle.Sanity
