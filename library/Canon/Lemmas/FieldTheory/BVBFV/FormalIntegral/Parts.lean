/-
Integration by parts in the stationary phase series.
-/
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.FrameChange
import Canon.Lemmas.FurtherNotions.BVBFV.WickParts

/-!
# Integration by parts in the stationary phase series

The terms of the series of a derivative along a line cancel those of the function times the
derivative of the weight, up to a shift by one.  So the integral of a derivative is zero, as soon as
the series converges.  Derivatives along parameters pass the terms of the series.

## Main results

* `phaseTerm_insertion`: derivatives along parameters.
* `hasSum_phaseTerm_parts`: the integral of a derivative along a line is zero.
-/

open BVBFV
open FurtherNotions.WickParts (source)

noncomputable section

namespace Supplements.FibreIntegral

variable {K : Type*} [Field K] [Algebra ℂ K] {W : GradedSpace.{0}} {m : ℕ} {deg : Fin m → ℤ}
  {q : GL (Fin m) ℝ} {s : K}

/-- A complex linear form passes a complex factor. -/
theorem comp_mul_algebraMap (φ : K →ₗ[ℂ] ℂ) (h : List W.Point → ℂ) (g : List W.Point → K) :
    φ ∘ mul (fun l => algebraMap ℂ K (h l)) g = mul h (φ ∘ g) := by
  funext l
  induction l generalizing h g with
  | nil =>
    rw [Function.comp_apply, mul_nil, mul_nil, ← Algebra.smul_def, map_smul]
    rfl
  | cons x l ih =>
    have h1 : twist (W.degree x.1) (fun l => algebraMap ℂ K (h l)) =
        fun l => algebraMap ℂ K (twist (W.degree x.1) h l) := funext fun l => by
      simp [twist, koszulSign]
    rw [Function.comp_apply, mul_cons, mul_cons, map_add, h1]
    exact congrArg₂ (· + ·) (ih (insertion x h) g) (ih (twist _ h) (insertion x g))

variable (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))

include hpar in
/-- **Derivatives along parameters pass the terms** of the stationary phase series. -/
theorem phaseTerm_insertion {g : List (W.prod (lineSpace deg)).Point → K}
    (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) K) (x : W.Point) (l : List W.Point) (k : ℕ) :
    phaseTerm deg q s (insertion (parameterPoint deg W x) g) l k =
      phaseTerm deg q s g (x :: l) k := by
  have h1 : (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k]
      (insertion (parameterPoint deg W x) g) (l.map (parameterPoint deg W)) =
        (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] g
          ((x :: l).map (parameterPoint deg W)) := by
    refine eq_of_forall_dual fun φ => ?_
    have h2 := congrFun (comp_iterate_wickContraction φ (q : Matrix (Fin m) (Fin m) ℝ)
      (insertion (parameterPoint deg W x) g) k) (l.map (parameterPoint deg W))
    have h3 := congrFun (comp_iterate_wickContraction φ (q : Matrix (Fin m) (Fin m) ℝ) g k)
      ((x :: l).map (parameterPoint deg W))
    rw [Function.comp_apply] at h2 h3
    rw [h2, h3]
    exact congrFun (FurtherNotions.WickParts.iterate_contraction_insertion
      (fun _ _ => even_of_inv_apply_ne_zero q.det_ne_zero hpar) (comp_mem φ hg) _ k) _
  rw [phaseTerm, phaseTerm, expectationValue, PowerSeries.coeff_mk, expectationValue,
    PowerSeries.coeff_mk]
  exact congrArg (fun z => _ • (_ * _ • z)) h1

/-- Constants pass the terms of the series. -/
theorem phaseTerm_smul (c : K) (g : List (W.prod (lineSpace deg)).Point → K) (l : List W.Point)
    (k : ℕ) : phaseTerm deg q s (c • g) l k = c * phaseTerm deg q s g l k := by
  have h1 (k : ℕ) : (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] (c • g) =
      c • (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] g := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      funext l
      simp only [wickContraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_smul_comm]
  rw [phaseTerm, phaseTerm, expectationValue, PowerSeries.coeff_mk, expectationValue,
    PowerSeries.coeff_mk, h1, Pi.smul_apply, smul_eq_mul, mul_smul_comm, mul_smul_comm,
    mul_left_comm]
  simp only [mul_smul_comm]

/-- The terms of the series are additive. -/
theorem phaseTerm_add (f g : List (W.prod (lineSpace deg)).Point → K) (l : List W.Point) (k : ℕ) :
    phaseTerm deg q s (f + g) l k = phaseTerm deg q s f l k + phaseTerm deg q s g l k := by
  have h1 (k : ℕ) : (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] (f + g) =
      (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] f +
        (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] g := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      funext l
      simp only [wickContraction, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  simp only [phaseTerm, expectationValue, PowerSeries.coeff_mk, h1, Pi.add_apply, smul_add, mul_add]

variable (hsym : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r)

include hpar hsym in
/-- **The terms of a derivative of the weight** are those of the derivative of the function, up to
sign and a shift. -/
theorem phaseTerm_source_mul (hs : s ≠ 0) {g : List (W.prod (lineSpace deg)).Point → K}
    (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) K) (t : Fin m) (l : List W.Point) :
    phaseTerm deg q s (mul (insertion (linePoint deg W t) fun l =>
        lineQuadratic deg q Complex.I W l • (s ^ 2)⁻¹) g) l 0 = 0 ∧
      ∀ k, phaseTerm deg q s (mul (insertion (linePoint deg W t) fun l =>
        lineQuadratic deg q Complex.I W l • (s ^ 2)⁻¹) g) l (k + 1) =
          -phaseTerm deg q s (insertion (linePoint deg W t) g) l k := by
  have h1 : mul (insertion (linePoint deg W t) fun l =>
      lineQuadratic deg q Complex.I W l • (s ^ 2)⁻¹) g =
        (s ^ 2)⁻¹ • mul (fun l => algebraMap ℂ K (source q Complex.I W t l)) g := by
    rw [← BVBFV.smul_mul']
    refine congrArg (mul · g) (funext fun l => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← Algebra.smul_def]
    rfl
  have h2 (k : ℕ) (φ : K →ₗ[ℂ] ℂ) := congrFun (comp_iterate_wickContraction φ
    (q : Matrix (Fin m) (Fin m) ℝ) (mul (fun l => algebraMap ℂ K (source q Complex.I W t l)) g) k)
      (l.map (parameterPoint deg W))
  simp only [Function.comp_apply, comp_mul_algebraMap] at h2
  have hdet := q.det_ne_zero
  rw [h1]
  refine ⟨?_, fun k => ?_⟩
  · have h3 : mul (fun l => algebraMap ℂ K (source q Complex.I W t l)) g
        (l.map (parameterPoint deg W)) = 0 := eq_of_forall_dual fun φ => by
      have h4 := h2 0 φ
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply] at h4
      rw [h4, FurtherNotions.WickParts.source_mul_parameters, map_zero]
    rw [phaseTerm_smul, phaseTerm, expectationValue, PowerSeries.coeff_mk,
      Function.iterate_zero_apply]
    rw [show _ = (0 : K) from h3]
    simp
  · have h3 : (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k + 1]
        (mul (fun l => algebraMap ℂ K (source q Complex.I W t l)) g)
          (l.map (parameterPoint deg W)) = (2 * (k + 1) * Complex.I) •
            (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k]
              (insertion (linePoint deg W t) g) (l.map (parameterPoint deg W)) :=
      eq_of_forall_dual fun φ => by
        rw [h2, FurtherNotions.WickParts.iterate_contraction_source_mul hpar hdet hsym (comp_mem φ hg),
          Pi.add_apply, FurtherNotions.WickParts.source_mul_parameters, zero_add, map_smul]
        exact congrArg ((2 * (k + 1) * Complex.I) • ·) (congrFun (comp_iterate_wickContraction φ
          (q : Matrix (Fin m) (Fin m) ℝ) (insertion (linePoint deg W t) g) k) _).symm
    rw [phaseTerm_smul, phaseTerm, expectationValue, PowerSeries.coeff_mk, phaseTerm,
      expectationValue, PowerSeries.coeff_mk]
    rw [show _ = _ from h3]
    have key (z α β γ : ℂ) (S S' x : K) (hαβ : α * β = -γ) (hS : (s ^ 2)⁻¹ * S = S') :
        (s ^ 2)⁻¹ * (z • (S * (α • β • x))) = -(z • (S' * (γ • x))) := by
      rw [smul_smul, hαβ, neg_smul, mul_neg, smul_neg, mul_neg, mul_smul_comm, ← mul_assoc, hS]
    refine key _ _ _ _ _ _ _ ?_ ?_
    · have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
      have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      field_simp
      rw [Complex.I_sq]
    · rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hs]
      congr 1
      push_cast
      ring

include hpar hsym in
/-- **Integration by parts**: the integral of a derivative along a line is zero, if the series of
the derivative of the cofactor converges. -/
theorem hasSum_phaseTerm_parts [TopologicalSpace K] [IsTopologicalRing K] (hs : s ≠ 0)
    {g : List (W.prod (lineSpace deg)).Point → K}
    (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) K) (t : Fin m) (l : List W.Point)
    (h : Summable (phaseTerm deg q s (insertion (linePoint deg W t) g) l)) :
    HasSum (phaseTerm deg q s (insertion (linePoint deg W t) g + mul (insertion (linePoint deg W t)
      fun l => lineQuadratic deg q Complex.I W l • (s ^ 2)⁻¹) g) l) 0 := by
  obtain ⟨h0, h1⟩ := phaseTerm_source_mul hpar hsym hs hg t l
  have h2 : HasSum (phaseTerm deg q s (mul (insertion (linePoint deg W t)
      fun l => lineQuadratic deg q Complex.I W l • (s ^ 2)⁻¹) g) l)
        (-∑' k, phaseTerm deg q s (insertion (linePoint deg W t) g) l k) :=
    (hasSum_nat_add_iff' 1).1 (by
      simpa only [h1, Finset.sum_range_one, h0, sub_zero] using h.hasSum.neg)
  refine (add_neg_cancel (∑' k, phaseTerm deg q s (insertion (linePoint deg W t) g) l k) ▸
    h.hasSum.add h2).congr_fun fun k => ?_
  rw [phaseTerm_add]

end Supplements.FibreIntegral
