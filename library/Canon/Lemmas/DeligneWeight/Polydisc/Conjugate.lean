/-
The conjugates of logarithmic forms with constant coefficients.
-/
import Canon.Lemmas.DeligneWeight.KaehlerForms.Types
import Canon.Lemmas.DeligneWeight.Polydisc.Germ

/-!
# Conjugates of logarithmic forms

The sum of `dz / z` and its conjugate is the exterior derivative of `log |z|²`.  So the conjugate of
a logarithmic form of degree `n` with constant coefficients is `(-1)^n` times the one with the
conjugate coefficients, up to the exterior derivative of a smooth form.

## Main definitions

* `FurtherNotions.DeligneWeight.conjCoefficients f`: the conjugate coefficients.

## Main results

* `FurtherNotions.DeligneWeight.exists_eventually_conjForm_constLogForm_eq`
-/

open Set Filter Metric
open scoped Topology ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d k n : ℕ} {S T : Finset (Fin d)} {x : Fin d → ℂ} {r : ℝ}

/-- The complex alternating map with the **conjugate coefficients**, that is, with the conjugate
values on the vectors with real coordinates. -/
def conjCoefficients (f : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ :=
  (exists_complex_extension (conjForm (f.restrictScalars ℝ))).choose

theorem conjCoefficients_apply (f : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) (u : Fin n → Fin d → ℝ) :
    conjCoefficients f (fun j i => (u j i : ℂ)) = conj (f fun j i => (u j i : ℂ)) :=
  (exists_complex_extension (conjForm (f.restrictScalars ℝ))).choose_spec u

theorem conjCoefficients_coordinates {f : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ}
    (hf : f.compContinuousLinearMap (coordinates S) = f) :
    (conjCoefficients f).compContinuousLinearMap (coordinates S) = conjCoefficients f := by
  refine eq_of_forall_real fun u => ?_
  have h1 : (fun j => coordinates S fun i => (u j i : ℂ)) =
      fun j i => ((if i ∈ S then u j i else 0 : ℝ) : ℂ) := by
    funext j i
    rw [coordinates_apply]
    split_ifs <;> simp
  show conjCoefficients f (fun j => coordinates S fun i => (u j i : ℂ)) = _
  rw [h1, conjCoefficients_apply, conjCoefficients_apply, ← h1]
  exact congrArg conj (DFunLike.congr_fun hf fun j i => (u j i : ℂ))

/-- The conjugate of a smooth form is smooth, and its exterior derivative is the conjugate one. -/
theorem extDeriv_conjForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : E → E [⋀^Fin n]→L[ℝ] ℂ} {z : E} (hβ : DifferentiableAt ℝ β z) :
    extDeriv (fun z => conjForm (β z)) z = conjForm (extDeriv β z) := by
  have h1 : HasFDerivAt (fun z => conjForm (β z))
      ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (Fin n)
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)).comp (fderiv ℝ β z)) z :=
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (Fin n)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)).hasFDerivAt.comp z hβ.hasFDerivAt
  ext v
  rw [extDeriv, h1.fderiv, conjForm_apply, extDeriv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_zsmul (starRingEnd ℂ) _ _).symm

theorem contDiffOn_conjForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {β : E → E [⋀^Fin n]→L[ℝ] ℂ} (hβ : ContDiffOn ℝ ∞ β U) :
    ContDiffOn ℝ ∞ (fun z => conjForm (β z)) U :=
  (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (Fin n)
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)).contDiff.comp_contDiffOn hβ

/-- **The conjugate of a logarithmic form with constant coefficients** on a punctured polydisc. -/
theorem exists_conjForm_constLogForm_eq (hS : ∀ i ∈ S, x i = 0) (hr : 0 < r)
    {f : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℂ] ℂ}
    (hf : f.compContinuousLinearMap (coordinates S) = f) :
    ∃ η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ,
      ContDiffOn ℝ ∞ η (puncturedPolydisc S x r) ∧ ∀ z ∈ puncturedPolydisc S x r,
        conjForm (constLogForm S f z) =
          (-1 : ℝ) ^ (k + 1) • constLogForm S (conjCoefficients f) z + extDeriv η z := by
  set U := puncturedPolydisc S x r
  have hU : IsOpen U := isOpen_puncturedPolydisc
  have hc : 0 < r / 2 := half_pos hr
  have hcr : r / 2 < r := half_lt_self hr
  have hd : ∀ z ∈ U, DifferentiableAt ℝ (constLogForm S f) z := fun z hz =>
    ((contDiffOn_constLogForm (x := x) (r := r) f).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hz)
  obtain ⟨η₁, hη₁, h1⟩ := exists_extDeriv_eq_toTorus_sub (S := S) hS hc hcr
    (contDiffOn_conjForm (contDiffOn_constLogForm f)) fun z hz => by
      rw [extDeriv_conjForm (hd z hz), extDeriv_constLogForm f hz.2]
      ext v
      exact map_zero conj
  obtain ⟨η₂, hη₂, h2⟩ := exists_extDeriv_eq_toTorus_sub (S := S) hS hc hcr
    (contDiffOn_constLogForm (conjCoefficients f)) fun z hz => extDeriv_constLogForm _ hz.2
  refine ⟨(-1 : ℝ) ^ (k + 1) • η₂ + (-1 : ℝ) • η₁,
    (hη₂.const_smul ((-1 : ℝ) ^ (k + 1))).add (hη₁.const_smul (-1 : ℝ)), fun z hz => ?_⟩
  have hd1 := (hη₁.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have hd2 := (hη₂.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  -- both sides have the same pull-back to the torus
  have h4 : (conjForm (constLogForm S f (toTorus S x (r / 2) z))).compContinuousLinearMap
      (fderiv ℝ (toTorus S x (r / 2)) z) = (-1 : ℝ) ^ (k + 1) • (constLogForm S
        (conjCoefficients f) (toTorus S x (r / 2) z)).compContinuousLinearMap
          (fderiv ℝ (toTorus S x (r / 2)) z) := by
    ext v
    have h5 : ∀ g : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℂ] ℂ,
        g (fun j i => (v j i / z i).im * Complex.I) =
          Complex.I ^ (k + 1) * g fun j i => (((v j i / z i).im : ℝ) : ℂ) := fun g => by
      have := g.toMultilinearMap.map_smul_univ (fun _ => Complex.I)
        fun j i => (((v j i / z i).im : ℝ) : ℂ)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      refine Eq.trans (congrArg g ?_) this
      funext j i
      exact mul_comm _ _
    have h6 := constLogForm_toTorus (x := x) hc.ne' hf hz.2 v
    have h7 := constLogForm_toTorus (x := x) hc.ne' (conjCoefficients_coordinates hf) hz.2 v
    refine (congrArg conj h6).trans ?_
    refine Eq.trans ?_ (congrArg (fun a => (-1 : ℝ) ^ (k + 1) • a) h7).symm
    simp only [h5, conjCoefficients_apply, map_mul, map_pow, Complex.conj_I, Complex.real_smul]
    rw [neg_pow]
    push_cast
    ring
  rw [extDeriv_add (hd2.const_smul _) (hd1.const_smul _), extDeriv_smul, extDeriv_smul, h1 z hz,
    h2 z hz, h4]
  module

/-- **The conjugate of a logarithmic form with constant coefficients** near a point `x`, in the
coordinates that vanish at `x`. -/
theorem exists_eventually_conjForm_constLogForm_eq (T : Finset (Fin d)) {x : Fin d → ℂ}
    {f : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℂ] ℂ}
    (hf : f.compContinuousLinearMap (coordinates (T.filter fun i => x i = 0)) = f) :
    ∃ η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ, ∀ᶠ z in 𝓝 x, (∀ i ∈ T, z i ≠ 0) →
      ContDiffAt ℝ ∞ η z ∧ conjForm (constLogForm T f z) =
        (-1 : ℝ) ^ (k + 1) • constLogForm T (conjCoefficients f) z + extDeriv η z := by
  obtain ⟨η, hη, h⟩ := exists_conjForm_constLogForm_eq (x := x)
    (fun i hi => (Finset.mem_filter.1 hi).2) one_pos hf
  refine ⟨η, ?_⟩
  filter_upwards [ball_mem_nhds x one_pos] with z hz h0
  have hzU : z ∈ puncturedPolydisc (T.filter fun i => x i = 0) x 1 :=
    ⟨hz, fun i hi => h0 i (Finset.mem_filter.1 hi).1⟩
  refine ⟨hη.contDiffAt (isOpen_puncturedPolydisc.mem_nhds hzU), ?_⟩
  rw [← constLogForm_eq_of_subset (Finset.filter_subset _ _) hf,
    ← constLogForm_eq_of_subset (Finset.filter_subset _ _) (conjCoefficients_coordinates hf)]
  exact h z hzU

end FurtherNotions.DeligneWeight
