/-
The Kontsevich function on the rationals as a boundary value of an Eichler integral.
-/
import Canon.Lemmas.EichlerIntegral.StrangeIdentity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Kontsevich function on the rationals

For `x ∈ ℚ` put `φ(x) = exp (πix/12) ∑_n (ξ; ξ)_n` at `ξ = exp (2πix)`.  It is the limit of the
Eichler integral `-½ ∑ n χ(n) exp (πi τ n²/12)` of the eta function as `τ` tends to `x` inside a
cone of the upper half plane, and it changes by `exp (πi/12)` under `x ↦ x + 1`.

* `EichlerIntegral.tendsto_etaEichler`: the limit;
* `EichlerIntegral.kontsevichPhi_add_one`: the translation.
-/

open Filter Topology Finset

namespace EichlerIntegral

/-- The Kontsevich function `exp (πix/12) ∑_{n<m} (ξ; ξ)_n`, `ξ = exp (2πix)` of order `m`. -/
noncomputable def kontsevichPhi (x : ℚ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (x : ℂ) / 12) *
    ∑ n ∈ range x.den, ∏ i ∈ range n, (1 - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) ^ (i + 1))

/-- Under a translation by `1` the function changes by `exp (πi/12)`. -/
theorem kontsevichPhi_add_one (x : ℚ) :
    kontsevichPhi (x + 1) = Complex.exp (Real.pi * Complex.I / 12) * kontsevichPhi x := by
  have hξ : Complex.exp (2 * Real.pi * Complex.I * ((x + 1 : ℚ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
    push_cast
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hden : (x + 1).den = x.den := by
    have h := Complex.isPrimitiveRoot_exp_rat (x + 1)
    rw [hξ] at h
    exact h.unique (Complex.isPrimitiveRoot_exp_rat x)
  rw [kontsevichPhi, kontsevichPhi, hξ, hden, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The Eichler integral of the eta function, `-½ ∑ n χ(n) exp (πi τ n²/12)`. -/
noncomputable def etaEichler (τ : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * ∑' n : ℕ,
    (n : ℂ) * (sign12 n : ℂ) * Complex.exp (Real.pi * Complex.I * τ * (n : ℂ) ^ 2 / 12)

/-- **The boundary values.**  The Eichler integral tends to the Kontsevich function at every
rational point inside every cone. -/
theorem tendsto_etaEichler (x : ℚ) {ι : Type*} {l : Filter ι} {δ : ι → ℂ} {C : ℝ} (hC : 0 < C)
    (hδ : Tendsto δ l (𝓝 0)) (hcone : ∀ᶠ i in l, 0 < (δ i).im ∧ ‖δ i‖ ≤ C * (δ i).im) :
    Tendsto (fun i => etaEichler (x + δ i)) l (𝓝 (kontsevichPhi x)) := by
  have hs : Tendsto (fun i => -(2 * Real.pi * Complex.I) * δ i) l (𝓝 0) := by
    simpa using hδ.const_mul (-(2 * Real.pi * Complex.I))
  have hcone' : ∀ᶠ i in l, 0 < (-(2 * Real.pi * Complex.I) * δ i).re ∧
      ‖-(2 * Real.pi * Complex.I) * δ i‖ ≤ C * (-(2 * Real.pi * Complex.I) * δ i).re := by
    filter_upwards [hcone] with i ⟨h1, h2⟩
    have hre : (-(2 * Real.pi * Complex.I) * δ i).re = 2 * Real.pi * (δ i).im := by simp
    have hn : ‖-(2 * Real.pi * Complex.I) * δ i‖ = 2 * Real.pi * ‖δ i‖ := by
      simp [abs_of_pos Real.pi_pos]
    rw [hre, hn]
    exact ⟨by positivity, by
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]⟩
  have hmain := tendsto_strange_of_cone (Complex.isPrimitiveRoot_exp_rat x) x.den_pos hC hs hcone'
  have hpre : Tendsto (fun i => Complex.exp (Real.pi * Complex.I * ((x : ℂ) + δ i) / 12)) l
      (𝓝 (Complex.exp (Real.pi * Complex.I * (x : ℂ) / 12))) := by
    simpa [Function.comp_def] using ((by fun_prop : Continuous fun w : ℂ =>
      Complex.exp (Real.pi * Complex.I * ((x : ℂ) + w) / 12)).tendsto 0).comp hδ
  refine (hpre.mul hmain).congr fun i => ?_
  rw [etaEichler, mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  by_cases hn : sign12 n = 0
  · simp [hn]
  · have h := congrArg (Nat.cast : ℕ → ℂ) (sq_sub_one_div_mul hn)
    push_cast at h
    rw [mul_left_comm, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    linear_combination (Real.pi * Complex.I * ((x : ℂ) + δ i) / 12) * h

end EichlerIntegral
