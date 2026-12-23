/-
Tests of theta functions with characteristics.
-/
import Canon.Analysis.Complex.TopologicalRecursion.PrimeForm
import Canon.Geometry.Manifold.RiemannSurface.ThetaFunction
import Canon.Lemmas.Checks.RiemannTheta
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Tests of `RiemannSurface.thetaWithCharacteristic`

The value in genus `0`, the link with Jacobi's function in genus `1`, the two quasi-periods,
parity, the shift of the argument by a characteristic, and a zero at an odd characteristic.
For a matrix with positive definite imaginary part the series converges, to an entire function
other than zero; in genus `1` it diverges for all other matrices.
-/

noncomputable section

open scoped Real

namespace RiemannSurface.ThetaFunctionSanity

open Complex Matrix

variable {g : ℕ}

/-- In genus `0` the series has the single term `1`. -/
theorem theta_genus_zero (τ : Matrix (Fin 0) (Fin 0) ℂ) (μ ν w : Fin 0 → ℂ) :
    thetaWithCharacteristic τ μ ν w = 1 := by
  rw [thetaWithCharacteristic, tsum_eq_single (Fin.elim0 : Fin 0 → ℤ)]
  · simp [thetaTerm, dotProduct]
  · intro b hb
    exact absurd (Subsingleton.elim _ _) hb

/-- The characteristic `ν` is added to the argument. -/
theorem theta_nu (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν w : Fin g → ℂ) :
    thetaWithCharacteristic τ μ ν w = thetaWithCharacteristic τ μ 0 (w + ν) :=
  tsum_congr fun p => by simp [thetaTerm]

/-- In genus `1` with zero characteristic it is Jacobi's theta function. -/
theorem theta_genus_one (t z : ℂ) :
    thetaWithCharacteristic (g := 1) !![t] 0 0 ![z] = jacobiTheta₂ z t := by
  rw [thetaWithCharacteristic, jacobiTheta₂,
    ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  refine tsum_congr fun n => ?_
  simp [thetaTerm, jacobiTheta₂_term, dotProduct, Matrix.mulVec]
  ring_nf

/-- A shift of the argument by an integer vector multiplies by `exp (2 π i m ⬝ μ)`. -/
theorem theta_add_int (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν w : Fin g → ℂ) (m : Fin g → ℤ) :
    thetaWithCharacteristic τ μ ν (w + fun i => (m i : ℂ)) =
      cexp (2 * π * I * ((fun i => (m i : ℂ)) ⬝ᵥ μ)) * thetaWithCharacteristic τ μ ν w := by
  rw [thetaWithCharacteristic, thetaWithCharacteristic, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [thetaTerm, thetaTerm, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ i, m i * p i, ?_⟩
  simp only [dotProduct, Pi.add_apply, Int.cast_sum, Int.cast_mul, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  ring_nf

/-- A shift by a period of `τ`: Riemann's functional equation. -/
theorem theta_add_period (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.transpose = τ) (w : Fin g → ℂ)
    (n : Fin g → ℤ) :
    thetaWithCharacteristic τ 0 0 (w + τ *ᵥ fun i => (n i : ℂ)) =
      cexp (-(π * I) * (2 * ((fun i => (n i : ℂ)) ⬝ᵥ w) +
          (fun i => (n i : ℂ)) ⬝ᵥ (τ *ᵥ fun i => (n i : ℂ)))) *
        thetaWithCharacteristic τ 0 0 w := by
  rw [thetaWithCharacteristic, thetaWithCharacteristic, ← tsum_mul_left,
    ← (Equiv.addRight (-n)).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [thetaTerm, thetaTerm, ← Complex.exp_add]
  congr 1
  set a : Fin g → ℂ := fun i => (n i : ℂ)
  set b : Fin g → ℂ := fun i => (p i : ℂ)
  have h : (fun i => ((Equiv.addRight (-n) p) i : ℂ) + (0 : Fin g → ℂ) i) = b - a := by
    funext i
    simp [a, b]
    ring
  have hs : a ⬝ᵥ (τ *ᵥ b) = b ⬝ᵥ (τ *ᵥ a) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hτ, dotProduct_comm]
  have hb : (fun i => (p i : ℂ) + (0 : Fin g → ℂ) i) = b := by
    funext i
    simp [b]
  simp only [h, hb, add_zero, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    add_dotProduct, hs]
  rw [dotProduct_comm (τ *ᵥ a) b, dotProduct_comm (τ *ᵥ a) a, dotProduct_comm w b,
    dotProduct_comm w a]
  ring

/-- Riemann's theta function is even. -/
theorem theta_neg (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    thetaWithCharacteristic τ 0 0 (-w) = thetaWithCharacteristic τ 0 0 w := by
  rw [thetaWithCharacteristic, thetaWithCharacteristic, ← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  refine tsum_congr fun p => ?_
  have h : (fun i => ((Equiv.neg (Fin g → ℤ) p) i : ℂ) + (0 : Fin g → ℂ) i) =
      -fun i => (p i : ℂ) + (0 : Fin g → ℂ) i := by
    funext i
    simp
  simp only [thetaTerm, h, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, add_zero]

/-- The characteristic is a shift of the argument, up to an exponential factor. -/
theorem theta_characteristic (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.transpose = τ)
    (μ ν w : Fin g → ℂ) :
    thetaWithCharacteristic τ μ ν w =
      cexp (π * I * (μ ⬝ᵥ (τ *ᵥ μ)) + 2 * π * I * ((w + ν) ⬝ᵥ μ)) *
        thetaWithCharacteristic τ 0 0 (w + ν + τ *ᵥ μ) := by
  rw [thetaWithCharacteristic, thetaWithCharacteristic, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [thetaTerm, thetaTerm, ← Complex.exp_add]
  congr 1
  set b : Fin g → ℂ := fun i => (p i : ℂ)
  have hs : μ ⬝ᵥ (τ *ᵥ b) = b ⬝ᵥ (τ *ᵥ μ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hτ, dotProduct_comm]
  have h : (fun i => (p i : ℂ) + μ i) = b + μ := rfl
  have h0 : (fun i => (p i : ℂ) + (0 : Fin g → ℂ) i) = b := by
    funext i
    simp [b]
  simp only [h, h0, add_zero, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hs]
  rw [dotProduct_comm (τ *ᵥ μ) b]
  ring

/-- At the odd characteristic `(1/2, 1/2)` of genus `1` the function vanishes at `0`. -/
theorem theta_odd_zero (t : ℂ) :
    thetaWithCharacteristic (g := 1) !![t] ![1 / 2] ![1 / 2] 0 = 0 := by
  have e : ∀ q : Fin 1 → ℤ, thetaTerm !![t] ![1 / 2] ![1 / 2] 0 (fun i => -1 - q i) =
      -thetaTerm !![t] ![1 / 2] ![1 / 2] 0 q := by
    intro q
    simp only [thetaTerm, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.add_apply, Pi.zero_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.of_apply, zero_add, Int.cast_sub,
      Int.cast_neg, Int.cast_one]
    have hk : cexp (((-2 * q 0 - 1 : ℤ) : ℂ) * (π * I)) = -1 := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I, Odd.neg_one_zpow]
      exact ⟨-q 0 - 1, by ring⟩
    conv_rhs => rw [neg_eq_neg_one_mul, ← hk, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h := (Equiv.subLeft (fun _ : Fin 1 => (-1 : ℤ))).tsum_eq
    (thetaTerm !![t] ![1 / 2] ![1 / 2] 0)
  rw [show (fun q => thetaTerm !![t] ![1 / 2] ![1 / 2] 0
      ((Equiv.subLeft (fun _ : Fin 1 => (-1 : ℤ))) q)) =
      fun q => -thetaTerm !![t] ![1 / 2] ![1 / 2] 0 q from funext e, tsum_neg] at h
  exact neg_eq_self.1 h

/-- At `τ = i` the value at `0` of the even function is not `0`. -/
theorem theta_I_ne_zero : thetaWithCharacteristic (g := 1) !![I] 0 0 ![0] ≠ 0 := by
  rw [theta_genus_one, ← jacobiTheta_eq_jacobiTheta₂]
  intro h
  have hs := hasSum_nat_jacobiTheta (τ := I) (by simp)
  rw [h] at hs
  have hre := Complex.hasSum_re hs
  simp only [zero_sub, neg_re, one_re, div_ofNat_re] at hre
  have hnn : ∀ n : ℕ, 0 ≤ (cexp (π * I * ((n : ℂ) + 1) ^ 2 * I)).re := by
    intro n
    rw [show (π : ℂ) * I * ((n : ℂ) + 1) ^ 2 * I = ((-π * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) by
      push_cast; ring_nf; rw [I_sq]; ring, Complex.exp_ofReal_re]
    positivity
  linarith [hre.nonneg hnn]

/-- If the imaginary part of `τ` is positive definite, as for period matrices, the value is the sum
of a convergent series. -/
theorem hasSum_theta {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : (τ.map im).PosDef)
    (μ ν w : Fin g → ℂ) : HasSum (thetaTerm τ μ ν w) (thetaWithCharacteristic τ μ ν w) :=
  Checks.RiemannTheta.hasSum_thetaTerm hτ μ ν w

/-- It is then an entire function of the argument, and not zero, whatever the characteristic. -/
theorem differentiable_theta_and_ne_zero {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : (τ.map im).PosDef)
    (μ ν : Fin g → ℂ) :
    Differentiable ℂ (thetaWithCharacteristic τ μ ν) ∧ thetaWithCharacteristic τ μ ν ≠ 0 :=
  ⟨Checks.RiemannTheta.differentiable_thetaWithCharacteristic hτ μ ν, fun h =>
    let ⟨_, hw⟩ := Checks.RiemannTheta.exists_thetaWithCharacteristic_ne_zero hτ μ ν
    hw (congrFun h _)⟩

/-- In genus `1` the series diverges if the imaginary part is not positive. -/
theorem theta_of_im_nonpos {t : ℂ} (ht : t.im ≤ 0) (z : ℂ) :
    thetaWithCharacteristic (g := 1) !![t] 0 0 ![z] = 0 :=
  (theta_genus_one t z).trans (jacobiTheta₂_undef z ht)

/-- For a half-integral characteristic `(b / 2, a / 2)` it is the function `riemannThetaChar`. -/
theorem theta_eq_riemannThetaChar (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℤ)
    (v : Fin g → ℂ) :
    thetaWithCharacteristic τ (fun i => (b i : ℂ) / 2) (fun i => (a i : ℂ) / 2) v =
      riemannThetaChar τ a b v := by
  refine tsum_congr fun p => ?_
  simp only [thetaTerm, dotProduct, Matrix.mulVec, Pi.add_apply, Finset.mul_sum]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring

end RiemannSurface.ThetaFunctionSanity

end
