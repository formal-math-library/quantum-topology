/-
The graph of the differential of `log |x (1 - x)|` over the interval from `0` to `1`.
-/
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Line
import Canon.Lemmas.Topology.Sheaves.ConstantSheaf
import Canon.Topology.Sheaves.LocalSystem
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The standard Lagrangian of an interval

The interval from `0` to `1` is an open submanifold of the line, parametrised by the sigmoid
function. The function `|x (1 - x)|` is a defining function of its boundary, and the graph of the
differential of its logarithm over the interval is a closed curve in the plane. For a function that
jumps at the end points of the interval the graph is not closed.

## Main definitions

* `ComplementaryLemmas.LineBrane.intervalCurve`: the curve.
* `ComplementaryLemmas.LineBrane.intervalFunction`: the function `|x (1 - x)|`.
* `ComplementaryLemmas.LineBrane.constantSystem k X`: the constant local system of rank one.

## Main results

* `ComplementaryLemmas.LineBrane.range_curve_intervalCurve`: the curve is the graph of the differential.
* `ComplementaryLemmas.LineBrane.isClosed_range_intervalCurve`: it is closed.
* `ComplementaryLemmas.LineBrane.not_isClosed_jump`: for a function that jumps it is not closed.
-/

open CategoryTheory Function Manifold MicrolocalSheaf Set TopologicalSpace
open scoped Manifold ContDiff

universe u

noncomputable section

namespace ComplementaryLemmas.LineBrane

/-- The derivative of the sigmoid function is positive. -/
theorem deriv_sigmoid_pos (u : ℝ) : 0 < Real.sigmoid u * (1 - Real.sigmoid u) :=
  mul_pos (Real.sigmoid_pos u) (sub_pos.2 (Real.sigmoid_lt_one u))

/-- The derivative of the sigmoid function does not vanish. -/
theorem deriv_sigmoid_ne_zero (u : ℝ) : deriv Real.sigmoid u ≠ 0 := by
  rw [Real.deriv_sigmoid]
  exact (deriv_sigmoid_pos u).ne'

/-- The sigmoid function is a smooth embedding of the line in the line. -/
theorem isSmoothEmbedding_sigmoid : IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.sigmoid := by
  refine ⟨isImmersion_of_injective_mfderiv (by simp) (contDiff_sigmoid.of_le le_top).contMDiff
    fun u => ?_, Topology.IsEmbedding.subtypeVal.comp Topology.isEmbedding_sigmoid⟩
  rw [mfderiv_eq_fderiv, (Real.hasDerivAt_sigmoid u).hasFDerivAt.fderiv]
  exact smul_left_injective ℝ (deriv_sigmoid_pos u).ne'

/-- The curve `u ↦ (σ(u), -2 sinh u)`, where the sigmoid function `σ` parametrises the interval
from `0` to `1`. -/
def intervalCurve (u : ℝ) : ℝ × ℝ := (Real.sigmoid u, -2 * Real.sinh u)

/-- The velocity of the curve. -/
theorem hasDerivAt_intervalCurve (u : ℝ) : HasDerivAt intervalCurve
    (Real.sigmoid u * (1 - Real.sigmoid u), -2 * Real.cosh u) u :=
  (Real.hasDerivAt_sigmoid u).prodMk ((Real.hasDerivAt_sinh u).const_mul (-2))

/-- The curve is smooth. -/
theorem contDiff_intervalCurve : ContDiff ℝ ∞ intervalCurve :=
  (contDiff_sigmoid.of_le le_top).prodMk (contDiff_const.mul Real.contDiff_sinh)

/-- The parameter of a point of the curve, as a function of its second coordinate. -/
def intervalParameter (ξ : ℝ) : ℝ := Real.arsinh (ξ / -2)

/-- The parameter is a continuous function. -/
theorem continuous_intervalParameter : Continuous intervalParameter :=
  Real.continuous_arsinh.comp (continuous_id.div_const (-2))

/-- The parameter of the point `c(u)` of the curve is `u`. -/
theorem intervalParameter_intervalCurve (u : ℝ) : intervalParameter (intervalCurve u).2 = u := by
  rw [intervalParameter, intervalCurve, mul_div_cancel_left₀ _ (by norm_num), Real.arsinh_sinh]

/-- The curve is a homeomorphism onto its image. -/
theorem isEmbedding_intervalCurve : Topology.IsEmbedding intervalCurve :=
  LeftInverse.isEmbedding (f := fun p : ℝ × ℝ => intervalParameter p.2)
    intervalParameter_intervalCurve (continuous_intervalParameter.comp continuous_snd)
    contDiff_intervalCurve.continuous

/-- The curve is closed in the plane. -/
theorem isClosed_range_intervalCurve : IsClosed (range intervalCurve) := by
  have h : range intervalCurve = {p | p.1 = Real.sigmoid (intervalParameter p.2)} := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact congrArg Real.sigmoid (intervalParameter_intervalCurve u).symm
    · refine fun h => ⟨intervalParameter p.2, Prod.ext h.symm ?_⟩
      rw [intervalCurve, intervalParameter, Real.sinh_arsinh]
      ring
  rw [h]
  exact isClosed_eq continuous_fst
    (continuous_sigmoid.comp (continuous_intervalParameter.comp continuous_snd))

/-- A closed plane curve is closed in the cotangent bundle of the line. -/
theorem isClosed_range_curve {c : ℝ → ℝ × ℝ} (hc : IsClosed (range c)) :
    IsClosed (range (curve c)) := by
  have h : range (curve c) = (fun p => planeEquiv.symm (toPair p)) ⁻¹' range c := by
    ext p
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v 0, (planeEquiv.symm_apply_apply _).symm⟩
    · rintro ⟨u, hu⟩
      refine ⟨lineEquiv.symm u, ?_⟩
      have h1 : planeEquiv (c (lineEquiv (lineEquiv.symm u))) = toPair p := by
        rw [lineEquiv.apply_symm_apply, hu, planeEquiv.apply_symm_apply]
      exact congrArg ofPair h1
  rw [h]
  exact hc.preimage (planeEquiv.symm.continuous.comp continuous_toPair)

/-- The function `|x (1 - x)|`. -/
def intervalFunction (x : ℝ) : ℝ := |x * (1 - x)|

/-- The function is continuous. -/
theorem continuous_intervalFunction : Continuous intervalFunction :=
  (continuous_id.mul (continuous_const.sub continuous_id)).abs

/-- The zeros of the function are the end points of the interval. -/
theorem preimage_intervalFunction_zero :
    intervalFunction ⁻¹' {0} = closure (range Real.sigmoid) \ range Real.sigmoid := by
  rw [Real.range_sigmoid, closure_Ioo zero_ne_one]
  ext x
  rw [mem_preimage, mem_singleton_iff, intervalFunction, abs_eq_zero, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_contra h
    push Not at h
    exact h3 ⟨lt_of_le_of_ne h1 (Ne.symm h.1), lt_of_le_of_ne h2 (Ne.symm h.2)⟩

/-- The function is smooth where it is positive. -/
theorem contMDiffOn_intervalFunction :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ intervalFunction {x | 0 < intervalFunction x} := by
  refine contMDiffOn_iff_contDiffOn.2 fun x hx => ContDiffAt.contDiffWithinAt ?_
  exact ContDiffAt.comp x (contDiffAt_abs (abs_pos.1 hx)) (by fun_prop)

/-- The conormal bundle of an open submanifold of the line is the zero section over it. -/
theorem mem_conormalBundle_iff {j : ℝ → ℝ} (hd : ∀ u, deriv j u ≠ 0)
    (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) : p ∈ conormalBundle 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) j ↔
      p.proj ∈ range j ∧ (p.2 : ℝ →L[ℝ] ℝ) = 0 := by
  constructor
  · rintro ⟨a, ha, h⟩
    have h1 := h ((deriv j a)⁻¹ : ℝ)
    rw [mfderiv_eq_fderiv] at h1
    change (p.2 : ℝ →L[ℝ] ℝ) (fderiv ℝ j a (deriv j a)⁻¹) = 0 at h1
    rw [fderiv_eq_smul_deriv, smul_eq_mul, inv_mul_cancel₀ (hd a)] at h1
    exact ⟨⟨a, ha⟩, ContinuousLinearMap.ext_ring h1⟩
  · rintro ⟨⟨a, ha⟩, h⟩
    refine ⟨a, ha, fun v => ?_⟩
    rw [h]
    rfl

/-- The derivative of `log |x (1 - x)|` at the point `σ(u)` of the interval. -/
theorem hasDerivAt_log_intervalFunction (u : ℝ) :
    HasDerivAt (fun x => Real.log (intervalFunction x)) (-2 * Real.sinh u) (Real.sigmoid u) := by
  have h0 : (fun x => Real.log (intervalFunction x)) = fun x => Real.log (x * (1 - x)) :=
    funext fun x => Real.log_abs _
  have h1 := Real.sigmoid_pos u
  have h2 : 0 < 1 - Real.sigmoid u := sub_pos.2 (Real.sigmoid_lt_one u)
  have h3 : HasDerivAt (fun x : ℝ => x * (1 - x))
      (1 * (1 - Real.sigmoid u) + Real.sigmoid u * -1) (Real.sigmoid u) :=
    (hasDerivAt_id (Real.sigmoid u)).mul ((hasDerivAt_id (Real.sigmoid u)).const_sub 1)
  rw [h0]
  refine (h3.log (mul_pos h1 h2).ne').congr_deriv ?_
  have h4 : (Real.sigmoid u)⁻¹ = 1 + Real.exp (-u) := by rw [Real.sigmoid_def, inv_inv]
  have h5 : (1 - Real.sigmoid u)⁻¹ = 1 + Real.exp u := by
    rw [← Real.sigmoid_neg, Real.sigmoid_def, inv_inv, neg_neg]
  have h6 : (1 * (1 - Real.sigmoid u) + Real.sigmoid u * -1) /
      (Real.sigmoid u * (1 - Real.sigmoid u)) =
        (Real.sigmoid u)⁻¹ - (1 - Real.sigmoid u)⁻¹ := by
    field_simp
    ring
  rw [h6, h4, h5, Real.sinh_eq]
  ring

/-- **The curve is the graph of the differential** of `log |x (1 - x)|` over the interval. -/
theorem range_curve_intervalCurve :
    range (curve intervalCurve) = {p | 0 < intervalFunction p.proj ∧
      let ξ : ℝ →L[ℝ] ℝ := p.2
      let dlog : ℝ →L[ℝ] ℝ :=
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x => Real.log (intervalFunction x)) p.proj
      (⟨p.proj, ξ - dlog⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) ∈
        conormalBundle 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.sigmoid} := by
  have hl (u : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x => Real.log (intervalFunction x))
      (Real.sigmoid u) = (-2 * Real.sinh u) • ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv, (hasDerivAt_log_intervalFunction u).hasFDerivAt.fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    simp
  ext p
  rw [mem_ofPred_eq, mem_conormalBundle_iff deriv_sigmoid_ne_zero]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨abs_pos.2 (deriv_sigmoid_pos (v 0)).ne', ⟨v 0, rfl⟩, sub_eq_zero.2 (hl (v 0)).symm⟩
  · obtain ⟨x, ξ⟩ := p
    rintro ⟨-, ⟨u, hu⟩, h⟩
    change Real.sigmoid u = x at hu
    subst hu
    refine ⟨lineEquiv.symm u, congrArg ofPair (Prod.ext ?_ ?_ : _ = (Real.sigmoid u, ξ))⟩
    · exact congrArg Real.sigmoid (lineEquiv.apply_symm_apply u)
    · refine (congrArg (fun t : ℝ => (-2 * Real.sinh t) • ContinuousLinearMap.id ℝ ℝ)
        (lineEquiv.apply_symm_apply u)).trans ?_
      exact ((sub_eq_zero.1 h).trans (hl u)).symm

/-- The function that is `0` at the end points of the interval and `1` elsewhere. -/
def jump (x : ℝ) : ℝ := ({0, 1}ᶜ : Set ℝ).indicator 1 x

/-- **For a function that jumps** at the end points of the interval the graph of the differential
of the logarithm is not closed. -/
theorem not_isClosed_jump : ¬ IsClosed {p : CotangentBundle 𝓘(ℝ, ℝ) ℝ | 0 < jump p.proj ∧
    let ξ : ℝ →L[ℝ] ℝ := p.2
    let dlog : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x => Real.log (jump x)) p.proj
    (⟨p.proj, ξ - dlog⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) ∈
      conormalBundle 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.sigmoid} := by
  intro h
  have hl (x : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x => Real.log (jump x)) x = 0 := by
    have h0 : (fun x => Real.log (jump x)) = fun _ => 0 := funext fun x => by
      by_cases hx : x ∈ ({0, 1}ᶜ : Set ℝ) <;> simp [jump, hx]
    rw [h0]
    exact mfderiv_const
  have h1 : Continuous fun x : ℝ => (ofPair (x, 0) : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    continuous_ofPair.comp (continuous_id.prodMk continuous_const)
  have h2 : Ioo (0 : ℝ) 1 ⊆ (fun x : ℝ => (ofPair (x, 0) : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) ⁻¹'
      {p | 0 < jump p.proj ∧
        let ξ : ℝ →L[ℝ] ℝ := p.2
        let dlog : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x => Real.log (jump x)) p.proj
        (⟨p.proj, ξ - dlog⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) ∈
          conormalBundle 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.sigmoid} := by
    intro x hx
    refine ⟨?_, (mem_conormalBundle_iff deriv_sigmoid_ne_zero _).2 ⟨?_, ?_⟩⟩
    · change 0 < jump x
      rw [jump, indicator_of_mem (by simp [hx.1.ne', hx.2.ne])]
      exact one_pos
    · rwa [Real.range_sigmoid]
    · exact sub_eq_zero.2 (hl x).symm
  have h3 := closure_minimal h2 (h.preimage h1)
  rw [closure_Ioo zero_ne_one] at h3
  have h4 : 0 < jump 0 := (h3 (left_mem_Icc.2 zero_le_one)).1
  rw [jump, indicator_of_notMem (by simp)] at h4
  exact lt_irrefl 0 h4

/-- The constant local system of rank one over a space. -/
def constantSystem (k : Type u) [Field k] (X : TopCat.{u}) : TopCat.LocalSystem k X where
  sheaf := (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (ModuleCat.of k k)
  isLocallyConstant _ := ⟨⊤, trivial, TopCat.isConstant_sheafRestrict_constantSheaf ⊤ _⟩
  finiteDimensional_stalk x := Module.Finite.equiv
    (TopCat.constantSheafStalkIso X (ModuleCat.of k k) x).toLinearEquiv.symm

end ComplementaryLemmas.LineBrane
