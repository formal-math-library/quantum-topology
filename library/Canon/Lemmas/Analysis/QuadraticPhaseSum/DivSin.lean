/-
The leading term of quadratic phase sums of `h / sin`.
-/
import Canon.Lemmas.Analysis.QuadraticPhaseSum.Periodic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quadratic phase sums of a quotient by the sine

For an entire `h` the function `h t / sin (π t)` has residue `(-1) ^ m h m / π` at the integer `m`
and differs from its polar part by a function that is Lipschitz up to distance `1 / 2` from `m`.
This gives the leading term of the quadratic phase sums of such functions.

## Main results

* `QuadraticPhaseSum.exists_lipschitzOnWith_div_sin_sub`: the polar part.
* `QuadraticPhaseSum.tendsto_inv_mul_sum_div_sin_sub`: the leading term.
-/

open Real Finset Filter
open scoped FourierTransform Topology NNReal

namespace QuadraticPhaseSum

theorem sin_pi_mul_ne_zero {u : ℝ} (hu : u ≠ 0) (hu1 : |u| ≤ 1 / 2) : sin (π * u) ≠ 0 := fun h => by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  rw [mul_comm, mul_right_inj' pi_ne_zero] at hk
  rcases eq_or_ne k 0 with rfl | hk0
  · exact hu (by simpa using hk.symm)
  · have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    rw [hk] at this
    linarith

/-- The polar part of `h / sin (π ·)` at an integer. -/
theorem exists_lipschitzOnWith_div_sin_sub {h : ℂ → ℂ} (hh : Differentiable ℂ h) (m : ℕ) :
    ∃ (L : ℝ≥0) (G : ℝ → ℂ), LipschitzOnWith L G (Set.Icc (-(1 / 2)) (1 / 2)) ∧
      ∀ u : ℝ, u ≠ 0 → |u| ≤ 1 / 2 → h ((m + u : ℝ) : ℂ) / (sin (π * (m + u)) : ℂ) =
        ((-1) ^ m * h m / (π : ℂ)) / u + G u := by
  set ψ : ℂ → ℂ := dslope (fun z => Complex.sin (π * z)) 0 with hψdef
  have hψ : Differentiable ℂ ψ := by
    rw [← differentiableOn_univ, hψdef, Complex.differentiableOn_dslope univ_mem]
    exact (Complex.differentiable_sin.comp (differentiable_id.const_mul _)).differentiableOn
  have hψ0 : ψ 0 = π := by
    rw [hψdef, dslope_same]
    have := (Complex.hasDerivAt_sin _).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ))
    simpa [Function.comp_def] using this.deriv
  have hψu : ∀ u : ℝ, u ≠ 0 → ψ u = (sin (π * u) : ℂ) / u := fun u hu => by
    rw [hψdef, dslope_of_ne _ (Complex.ofReal_ne_zero.2 hu), slope_def_field]
    simp
  set U : Set ℂ := {z | ψ z ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne_fun hψ.continuous continuous_const
  have hU0 : U ∈ 𝓝 (0 : ℂ) := hU.mem_nhds (by simp [hUdef, hψ0, pi_ne_zero])
  set f : ℂ → ℂ := fun z => h (m + z) / ψ z with hfdef
  have hf : DifferentiableOn ℂ (dslope f 0) U :=
    (Complex.differentiableOn_dslope hU0).2 fun z hz =>
      (((hh.comp (differentiable_id.const_add _)) z).div (hψ z) hz).differentiableWithinAt
  have hcd : ContDiffOn ℝ 1 (fun u : ℝ => (-1 : ℂ) ^ m * dslope f 0 u)
      (Set.Icc (-(1 / 2)) (1 / 2)) := by
    refine contDiffOn_const.mul ?_
    refine ((hf.contDiffOn hU).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn ?_
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [hUdef, hψ0, pi_ne_zero]
    · show ψ u ≠ 0
      rw [hψu u hu0]
      exact div_ne_zero (Complex.ofReal_ne_zero.2 (sin_pi_mul_ne_zero hu0 (abs_le.2 hu)))
        (Complex.ofReal_ne_zero.2 hu0)
  obtain ⟨L, hL⟩ := hcd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨L, _, hL, fun u hu hu1 => ?_⟩
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu
  have hs : (sin (π * u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sin_pi_mul_ne_zero hu hu1)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
  have hs' : (sin (π * (m + u)) : ℂ) = (-1) ^ m * (sin (π * u) : ℂ) := by
    rw [mul_add, add_comm, mul_comm π (m : ℝ), Real.sin_add_nat_mul_pi]
    push_cast
    ring
  rw [hs', dslope_of_ne _ hu', slope_def_field, hfdef]
  simp only [hψu u hu, hψ0, add_zero, sub_zero, Complex.ofReal_add, Complex.ofReal_natCast]
  rcases neg_one_pow_eq_or ℂ m with h' | h' <;> rw [h'] <;> · field_simp; ring

variable {h : ℂ → ℂ} {N : ℕ} {b c : ℝ}

/-- The leading term of the quadratic phase sum of `h / sin (π ·)`. -/
theorem tendsto_inv_mul_sum_div_sin_sub (hh : Differentiable ℂ h) (hN : Even N)
    (hper : Function.Periodic (fun t : ℝ => h t) (N : ℝ)) (hc : c ≠ 0)
    (h1 : ∃ k : ℤ, 2 * c * N = k) (h2 : ∃ k : ℤ, c * (N : ℝ) ^ 2 = k)
    (h3 : ∃ k : ℤ, b * N = k) :
    Tendsto (fun r : ℕ => (r : ℂ)⁻¹ * ∑ n ∈ range (N * r) with ¬ r ∣ n,
        (𝐞 (c * (n : ℝ) ^ 2 / r + b * n) : ℂ) *
          (h ((n / r : ℝ) : ℂ) / (sin (π * (n / r)) : ℂ)) -
      ∑ m ∈ range N, (-1) ^ m * h m / (π : ℂ) *
        (𝐞 ((c * (m : ℝ) ^ 2 + b * m) * r) : ℂ) *
          (Complex.log (1 - (𝐞 (-(2 * c * m + b)) : ℂ)) -
            Complex.log (1 - (𝐞 (2 * c * m + b) : ℂ))))
      atTop (𝓝 0) := by
  choose L G hG hFm using fun m : ℕ => exists_lipschitzOnWith_div_sin_sub hh m
  refine tendsto_inv_mul_sum_periodic_sub (F := fun t : ℝ => h t / (sin (π * t) : ℂ))
    (L := ∑ m ∈ range N, L m) hc (fun t => ?_) h1 h2 h3
    (fun m hm => (hG m).weaken (single_le_sum (fun _ _ => zero_le) (mem_range.2 hm)))
    fun m _ u hu hu1 => hFm m u hu hu1
  show h ((t + N : ℝ) : ℂ) / (sin (π * (t + N)) : ℂ) = h t / (sin (π * t) : ℂ)
  rw [show h ((t + N : ℝ) : ℂ) = h t from hper t, mul_add, mul_comm π (N : ℝ),
    Real.sin_add_nat_mul_pi, hN.neg_one_pow, one_mul]

end QuadraticPhaseSum
