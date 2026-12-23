/-
A spectral curve on the sphere that is not an A-spectral curve.
-/
import Canon.Lemmas.ComplementaryLemmas.KTwo.Point
import Canon.Lemmas.FurtherTheory.ArctanCurve.Functions
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The curve `u = i arctan s²`, `v = -2i arctan s` is not an A-spectral curve

At a zero of `m²` the tame symbol is the inverse of the value of `ℓ`, whose modulus is not `1`.

## Main result

* `ComplementaryLemmas.not_isASpectralPoint_arctanCurve`
-/

noncomputable section

open Filter Set
open scoped Topology Manifold

namespace ComplementaryLemmas

open Canon.Models.RiemannSphereOnePoint FurtherTheory.ArctanCurve

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A number whose square is `i` is a simple zero of `m²`. -/
theorem order_x_arctanCurve {s : ℂ} (hs : s ^ 2 = Complex.I) :
    RiemannSurface.order x (s : OnePoint ℂ) = (1 : ℤ) := by
  have h1 : 1 - Complex.I * s ^ 2 ≠ 0 := by
    rw [hs, Complex.I_mul_I]
    norm_num
  have h2 : s + s ≠ 0 := fun h => by
    rw [add_self_eq_zero.1 h, zero_pow two_ne_zero] at hs
    exact Complex.I_ne_zero hs.symm
  have h3 : meromorphicOrderAt (fun s : ℂ => (s ^ 2 - Complex.I) / (1 - Complex.I * s ^ 2)) s =
      (1 : ℤ) :=
    (meromorphicOrderAt_eq_int_iff (meromorphicAt_x s)).2
      ⟨fun z => (z + s) / (1 - Complex.I * z ^ 2), AnalyticAt.div (by fun_prop) (by fun_prop) h1,
        div_ne_zero h2 h1, Eventually.of_forall fun z => by
          show (z ^ 2 - Complex.I) / (1 - Complex.I * z ^ 2) = _
          rw [zpow_one, smul_eq_mul, ← mul_div_assoc]
          congr 1
          linear_combination hs⟩
  exact (congrArg (meromorphicOrderAt _) (chartZero_coe s)).trans h3

/-- At such a number `ℓ` has neither a zero nor a pole, and its value has not modulus `1`. -/
theorem order_ℓ_arctanCurve {s : ℂ} (hs : s ^ 2 = Complex.I) :
    RiemannSurface.order ℓ (s : OnePoint ℂ) = (0 : ℤ) ∧ ContinuousAt (fun z : ℂ => ℓ z) s ∧
      ℓ s ≠ 0 ∧ ‖ℓ s‖ ≠ 1 := by
  have h1 : s - Complex.I ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, Complex.I_sq] at hs
    simpa using congrArg Complex.re hs
  have h2 : 1 - Complex.I * s ≠ 0 := fun h => by
    have h3 : s = -Complex.I := by linear_combination Complex.I * h + s * Complex.I_sq
    rw [h3, neg_sq, Complex.I_sq] at hs
    simpa using congrArg Complex.re hs
  have h3 : AnalyticAt ℂ (fun s : ℂ => (1 - Complex.I * s) / (s - Complex.I)) s :=
    AnalyticAt.div (by fun_prop) (by fun_prop) h1
  refine ⟨(congrArg (meromorphicOrderAt _) (chartZero_coe s)).trans
    ((meromorphicOrderAt_eq_int_iff h3.meromorphicAt).2 ⟨_, h3, div_ne_zero h2 h1,
      Eventually.of_forall fun z => by rw [zpow_zero, one_smul]⟩), h3.continuousAt,
        div_ne_zero h2 h1, ?_⟩
  show ‖(1 - Complex.I * s) / (s - Complex.I)‖ ≠ 1
  intro h
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h1)] at h
  have h4 := congrArg (fun r => r ^ 2) h
  simp only [Complex.sq_norm, Complex.normSq_apply] at h4
  have h5 : s.im = 0 := by
    simp at h4
    linarith
  have h6 := congrArg Complex.im hs
  simp [sq, h5] at h6

/-- No point of the curve makes it an A-spectral curve. -/
theorem not_isASpectralPoint_arctanCurve (d : ℕ) (c : OnePoint ℂ) : ¬ IsASpectralPoint x ℓ d c := by
  rintro ⟨-, -, -, F, _, _, a, b, hab, hfin⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq Complex.I two_pos
  obtain ⟨h1, h2, h0, h3⟩ := order_ℓ_arctanCurve hs
  obtain ⟨ζ, hζ, ht⟩ := hab.exists_tendsto hfin (fun p _ => (meromorphic p).1)
    (fun p _ => (meromorphic p).2) (order_x_arctanCurve hs) h1
  have h4 : Tendsto ℓ (𝓝[≠] (s : OnePoint ℂ)) (𝓝 (ℓ s)) :=
    (OnePoint.continuousAt_coe.2 h2).tendsto.mono_left nhdsWithin_le_nhds
  have h5 : ζ * ℓ s = 1 := by
    refine tendsto_nhds_unique ((ht.mul h4).congr' ?_) tendsto_const_nhds
    filter_upwards [h4.eventually_ne h0] with q hq
    simp [hq]
  have h6 := congrArg norm h5
  rw [norm_mul, hζ.norm_eq_one, one_mul, norm_one] at h6
  exact h3 h6

end ComplementaryLemmas

end
