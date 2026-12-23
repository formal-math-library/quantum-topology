/-
The moments of a ring in the plane.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
# Moments

A finite measure on a compact part of the plane is determined by the integrals of the monomials
`w ^ a * conj w ^ b`.  These are computed for a ring, and for a closed curve on a circle.

## Main results

* `BareCurves.eq_of_forall_moment_eq`: the moments determine the measure.
* `BareCurves.integral_ring_moment`: the moments of a ring.
* `BareCurves.integral_loop_moment`: the moments of a closed curve on a circle.
-/

open Complex MeasureTheory Set
open scoped BoundedContinuousFunction ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- **A finite measure on a compact part of the plane is determined by its moments.** -/
theorem eq_of_forall_moment_eq {K : Set ℂ} (hK : IsCompact K) {μ ν : Measure ℂ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0)
    (h : ∀ a b : ℕ, ∫ w, w ^ a * conj w ^ b ∂μ = ∫ w, w ^ a * conj w ^ b ∂ν) : μ = ν := by
  have hKm := hK.measurableSet
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hi {ρ : Measure ℂ} (hρ : ρ Kᶜ = 0) (a b : ℕ) :
      ∫ x : K, (x : ℂ) ^ a * conj (x : ℂ) ^ b ∂ρ.comap Subtype.val =
        ∫ w, w ^ a * conj w ^ b ∂ρ := by
    rw [integral_subtype_comap hKm fun w => w ^ a * conj w ^ b,
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hρ)]
  have hr {ρ : Measure ℂ} (hρ : ρ Kᶜ = 0) :
      (ρ.comap (Subtype.val : K → ℂ)).map Subtype.val = ρ := by
    rw [map_comap_subtype_coe hKm, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hρ)]
  let X : K →ᵇ ℂ := .mkOfCompact ⟨Subtype.val, continuous_subtype_val⟩
  refine (hr hμ).symm.trans ((congrArg (Measure.map Subtype.val) ?_).trans (hr hν))
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℂ)
    (A := StarAlgebra.adjoin ℂ {X}) (fun x y hxy => ?_) fun g hg => ?_
  · exact ⟨_, ⟨_, ⟨X, StarAlgebra.self_mem_adjoin_singleton ℂ X, rfl⟩, rfl⟩,
      fun h => hxy (Subtype.ext h)⟩
  · rw [← StarSubalgebra.mem_toSubalgebra, StarAlgebra.adjoin_toSubalgebra,
      ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, star_singleton] at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨a, b, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).1 hg
      exact (hi hμ a b).trans ((h a b).trans (hi hν a b).symm)
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (f.integrable _) (g.integrable _), hf, hg,
        integral_add (f.integrable _) (g.integrable _)]
    | smul c f _ hf =>
      simp only [BoundedContinuousFunction.coe_smul]
      rw [integral_smul, hf, integral_smul]

/-- **The moments of a ring.** -/
theorem integral_ring_moment {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (a b : ℕ) :
    ∫ w in {w : ℂ | ‖w‖ ∈ Icc r R}, w ^ a * conj w ^ b =
      if a = b then (Real.pi / (a + 1) * (R ^ (2 * a + 2) - r ^ (2 * a + 2)) : ℝ) else 0 := by
  have hm : MeasurableSet {w : ℂ | ‖w‖ ∈ Icc r R} :=
    (isClosed_Icc.preimage continuous_norm).measurableSet
  rw [← integral_indicator hm, ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  let F (x : ℝ) : ℂ := (Icc r R).indicator (fun x => ((x ^ (a + b + 1) : ℝ) : ℂ)) x
  let G (θ : ℝ) : ℂ := Complex.exp ((((a : ℂ) - b) * I) * θ)
  have h1 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 • {w : ℂ | ‖w‖ ∈ Icc r R}.indicator
      (fun w => w ^ a * conj w ^ b) (Complex.polarCoord.symm p) =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, F p.1 * G p.2 := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have h2 : Complex.polarCoord.symm p = p.1 * Complex.exp (p.2 * I) := by
      rw [Complex.polarCoord_symm_apply, exp_mul_I]
      push_cast
      rfl
    have h3 : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [norm_polarCoord_symm, abs_of_pos hp.1]
    by_cases h4 : p.1 ∈ Icc r R
    · have h5 : Complex.polarCoord.symm p ∈ {w : ℂ | ‖w‖ ∈ Icc r R} := by
        rwa [mem_ofPred_eq, h3]
      simp only [F, G]
      rw [indicator_of_mem h5, indicator_of_mem h4, h2, map_mul, conj_ofReal, ← Complex.exp_conj,
        mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, real_smul]
      have h6 : Complex.exp (a * (p.2 * I)) * Complex.exp (b * conj (p.2 * I)) =
          Complex.exp (((a : ℂ) - b) * I * p.2) := by
        rw [← Complex.exp_add]
        congr 1
        simp
        ring
      rw [← h6]
      push_cast
      ring
    · have h5 : Complex.polarCoord.symm p ∉ {w : ℂ | ‖w‖ ∈ Icc r R} := by
        rwa [mem_ofPred_eq, h3]
      simp only [F]
      rw [indicator_of_notMem h5, indicator_of_notMem h4, smul_zero, zero_mul]
  have h2 : ∫ x in Ioi (0 : ℝ), F x =
      ((R ^ (a + b + 2) - r ^ (a + b + 2)) / (a + b + 2) : ℝ) := by
    have h3 : (Ioi 0 ∩ Icc r R : Set ℝ) =ᵐ[volume] Ioc r R := by
      refine ((ae_eq_refl _).inter Ioc_ae_eq_Icc.symm).trans (.of_eq ?_)
      exact inter_eq_right.2 fun x hx => hr.trans_lt hx.1
    simp only [F]
    rw [setIntegral_indicator measurableSet_Icc, setIntegral_congr_set h3, integral_complex_ofReal,
      ← intervalIntegral.integral_of_le hrR, integral_pow]
    push_cast
    ring
  have h3 : ∫ θ in Ioo (-Real.pi) Real.pi, G θ = if a = b then (2 * Real.pi : ℝ) else 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by
      linarith [Real.pi_pos])]
    split_ifs with hab
    · simp [G, hab]
      ring
    · have h4 : ((a : ℂ) - b) * I ≠ 0 :=
        mul_ne_zero (sub_ne_zero.2 (Nat.cast_injective.ne hab)) I_ne_zero
      simp only [G]
      rw [integral_exp_mul_complex h4, ofReal_zero, div_eq_zero_iff]
      refine .inl (sub_eq_zero.2 (Complex.exp_eq_exp_iff_exists_int.2 ⟨(a : ℤ) - b, ?_⟩))
      push_cast
      ring
  rw [h1]
  refine (setIntegral_prod_mul F G _ _).trans ?_
  rw [h2, h3]
  split_ifs with hab
  · subst hab
    rw [← ofReal_mul]
    congr 1
    have h4 : (a : ℝ) + 1 ≠ 0 := by positivity
    have h5 : (a : ℝ) + a + 2 ≠ 0 := by positivity
    rw [← two_mul a]
    field_simp
    ring
  · simp

/-- The moments of a closed curve on a circle. -/
theorem integral_loop_moment {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (h1 : c 1 = c 0) {ρ : ℝ}
    (hρ : 0 < ρ) (hcρ : ∀ t, ‖c t‖ = ρ) (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, c t ^ a * conj (c t) ^ (b + 1) * deriv c t =
      if a = b then ρ ^ (2 * a + 2) * ∫ t in (0 : ℝ)..1, deriv c t / c t else 0 := by
  have h0 (t) : c t ≠ 0 := norm_ne_zero_iff.1 (by rw [hcρ]; exact hρ.ne')
  have h2 (t) : conj (c t) = ρ ^ 2 / c t := by
    rw [eq_div_iff (h0 t), conj_mul', hcρ]
  split_ifs with hab
  · subst hab
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    rw [h2, div_pow, ← pow_mul, pow_succ (c t), mul_add, mul_one]
    have := h0 t
    field_simp
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (a : ℤ) - b := ⟨_, rfl⟩
    have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
    have h3 (t : ℝ) : HasDerivAt (fun t => ρ ^ (2 * b + 2) / m * c t ^ m)
        (c t ^ a * conj (c t) ^ (b + 1) * deriv c t) t := by
      refine (((hasDerivAt_zpow m (c t) (.inl (h0 t))).scomp t (hc.differentiable (by simp)
        t).hasDerivAt).const_mul (ρ ^ (2 * b + 2) / m : ℂ)).congr_deriv ?_
      have h4 : c t ^ (m - 1) = c t ^ a / c t ^ (b + 1) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (h0 t), hm]
        congr 1
        push_cast
        ring
      rw [h2, h4, div_pow, ← pow_mul, mul_add, mul_one, smul_eq_mul]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h3 t), h1, sub_self]
    refine Continuous.intervalIntegrable ?_ _ _
    exact ((hc.continuous.pow a).mul ((continuous_conj.comp hc.continuous).pow _)).mul
      (hc.continuous_deriv (by simp))

end BareCurves
