/-
Exponentials of large linear forms fade with all their derivatives where the form is small.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fading exponentials

For a linear map `ℓ` to the complex numbers the functions `exp (j (ℓ - a))` tend to zero for
`j → ∞`, uniformly with each derivative, on every compact set where the real part of `ℓ` is smaller
than that of `a`.

## Main results

* `norm_iteratedFDeriv_exp_le`: the derivatives of an exponential of a linear map.
* `eventually_norm_iteratedFDeriv_exp_le`: they become small.
-/

open Filter Topology

universe u

variable {V G : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The derivatives of an exponential of a linear map. -/
theorem norm_iteratedFDeriv_exp_le (ℓ : V →L[ℝ] ℂ) {c : ℝ} (hc : 0 ≤ c) (a : ℂ) (i : ℕ)
    (A : ℂ →L[ℝ] G) (x : V) :
    ‖iteratedFDeriv ℝ i (fun y => A (Complex.exp (c * (ℓ y - a)))) x‖ ≤
      ‖A‖ * (c * ‖ℓ‖) ^ i * ‖Complex.exp (c * (ℓ x - a))‖ := by
  induction i generalizing G with
  | zero => simpa using A.le_opNorm _
  | succ i ih =>
    let A' : ℂ →L[ℝ] V →L[ℝ] G := (ContinuousLinearMap.compL ℝ V ℂ G A).comp
      (((ContinuousLinearMap.compL ℝ V ℂ ℂ).flip (c • ℓ)).comp (ContinuousLinearMap.mul ℝ ℂ))
    have hA' : ∀ z v, A' z v = A (z * (c * ℓ v)) := fun z v =>
      congrArg (fun w => A (z * w)) (Complex.real_smul (x := c) (z := ℓ v))
    have hf : fderiv ℝ (fun y => A (Complex.exp (c * (ℓ y - a)))) =
        fun y => A' (Complex.exp (c * (ℓ y - a))) := funext fun y => by
      have h := A.hasFDerivAt.comp y
        ((ℓ.hasFDerivAt (x := y)).sub_const a |>.const_mul (c : ℂ)).cexp
      refine (h.fderiv.trans ?_ :)
      ext v
      simp [hA']
    have hn : ‖A'‖ ≤ ‖A‖ * (c * ‖ℓ‖) :=
      A'.opNorm_le_bound (by positivity) fun z => ContinuousLinearMap.opNorm_le_bound _
        (by positivity) fun v => by
        rw [hA']
        refine (A.le_opNorm _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
        calc ‖A‖ * (‖z‖ * (c * ‖ℓ v‖)) ≤ ‖A‖ * (‖z‖ * (c * (‖ℓ‖ * ‖v‖))) := by
              gcongr; exact ℓ.le_opNorm v
          _ = ‖A‖ * (c * ‖ℓ‖) * ‖z‖ * ‖v‖ := by ring
    rw [← norm_iteratedFDeriv_fderiv, hf]
    refine (ih A').trans ?_
    rw [pow_succ]
    calc ‖A'‖ * (c * ‖ℓ‖) ^ i * ‖Complex.exp (c * (ℓ x - a))‖ ≤
          ‖A‖ * (c * ‖ℓ‖) * (c * ‖ℓ‖) ^ i * ‖Complex.exp (c * (ℓ x - a))‖ := by gcongr
      _ = _ := by ring

/-- **Exponentials of large multiples of a linear map become small with all their derivatives** on
compact sets where its real part stays below a bound. -/
theorem eventually_norm_iteratedFDeriv_exp_le (ℓ : V →L[ℝ] ℂ) (a : ℂ) (A : ℂ →L[ℝ] G) {L : Set V}
    (hL : IsCompact L) (h : ∀ x ∈ L, (ℓ x).re < a.re) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun y => A (Complex.exp (((j : ℝ) : ℂ) * (ℓ y - a)))) x‖ ≤ ε := by
  obtain ⟨δ, hδ, hLδ⟩ : ∃ δ > 0, ∀ x ∈ L, (ℓ x).re ≤ a.re - δ := by
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨x₀, hx₀, hmax⟩ := hL.exists_isMaxOn hne
      (Complex.continuous_re.comp ℓ.continuous).continuousOn
    exact ⟨a.re - (ℓ x₀).re, sub_pos.2 (h x₀ hx₀), fun x hx => by simpa using hmax hx⟩
  have ht : Tendsto (fun j : ℕ => ‖A‖ * ‖ℓ‖ ^ i / δ ^ i * ((j * δ) ^ i * Real.exp (-(j * δ))))
      atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)).const_mul (‖A‖ * ‖ℓ‖ ^ i / δ ^ i)
  filter_upwards [ht.eventually_le_const hε] with j hj x hx
  refine (norm_iteratedFDeriv_exp_le ℓ (Nat.cast_nonneg j) a i A x).trans (le_trans ?_ hj)
  have he : ‖Complex.exp (((j : ℝ) : ℂ) * (ℓ x - a))‖ ≤ Real.exp (-(j * δ)) := by
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.re_ofReal_mul, Complex.sub_re]
    nlinarith [hLδ x hx, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  calc _ ≤ ‖A‖ * (j * ‖ℓ‖) ^ i * Real.exp (-(j * δ)) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow]
      field_simp
