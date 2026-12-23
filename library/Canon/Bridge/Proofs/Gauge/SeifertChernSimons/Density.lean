import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.InvariantDirection
import Canon.Other.Proofs.Lemmas.Manifold.GaugeCovariance

/-!
# Chern–Simons densities of gauge transforms of elementary forms

A form on three-space that comes from the plane, or has constant values in the multiples of one
matrix, has density zero, and so has the pure gauge form of a map of rank at most two.  For the
gauge transform of the former by the latter only the exact term is left.

## Main results

* `Gauge.chernSimonsDensity_of_planar`, `Gauge.chernSimonsDensity_of_const_multiples`.
* `Gauge.chernSimonsDensity_pureGauge_of_dependent`,
  `Gauge.chernSimonsDensity_pureGauge_of_eq_zero`.
* `Gauge.chernSimonsDensity_gaugeTransformed_of_eq_zero`.
-/

noncomputable section

open Matrix Filter
open scoped Topology

namespace Gauge

variable {n : ℕ} {a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}

/-- A form without a component in the third direction that does not depend on the third
coordinate has density zero. -/
theorem chernSimonsDensity_of_planar {t : Fin 3 → ℝ}
    (h₂ : ∀ z, a z (Canon.coordinateVector 2) = 0)
    (hinv : ∀ k, Canon.directionalDerivative a t (Canon.coordinateVector 2)
      (Canon.coordinateVector k) = 0) :
    Canon.chernSimonsDensity a t = 0 := by
  have hd : ∀ k, Canon.directionalDerivative a t (Canon.coordinateVector k)
      (Canon.coordinateVector 2) = 0 := fun k => by
    ext i j
    simp [Canon.directionalDerivative, h₂]
  rw [Canon.chernSimonsDensity, Canon.ChernSimonsForm.alternation_apply fun i j k =>
    (Matrix.trace (a t (Canon.coordinateVector i) * Canon.directionalDerivative a t
        (Canon.coordinateVector j) (Canon.coordinateVector k) +
      (2 / 3 : ℂ) • (a t (Canon.coordinateVector i) * a t (Canon.coordinateVector j) *
        a t (Canon.coordinateVector k)))).re]
  simp [h₂, hinv, hd]

/-- A form with constant values in the multiples of one matrix has density zero. -/
theorem chernSimonsDensity_of_const_multiples (J : Matrix (Fin n) (Fin n) ℂ) (c : Fin 3 → ℝ)
    {t : Fin 3 → ℝ}
    (ha : ∀ᶠ z in 𝓝 t, ∀ k, a z (Canon.coordinateVector k) = c k • J) :
    Canon.chernSimonsDensity a t = 0 := by
  rw [Canon.chernSimonsDensity_of_multiples (F := fun k _ => c k)
    (fun k => differentiableAt_const _) ha]
  simp

/-- A unitary map two of whose partial derivatives give proportional values of `gᴴ dg` has pure
gauge density zero. -/
theorem chernSimonsDensity_pureGauge_of_dependent
    {g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {t : Fin 3 → ℝ}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) t) (hu : ∀ᶠ z in 𝓝 t, (g z)ᴴ * g z = 1)
    {W : Matrix (Fin n) (Fin n) ℂ} {p q : ℝ}
    (h₀ : Canon.pureGauge g t (Canon.coordinateVector 0) = p • W)
    (h₁ : Canon.pureGauge g t (Canon.coordinateVector 1) = q • W) :
    Canon.chernSimonsDensity (Canon.pureGauge g) t = 0 := by
  rw [Canon.chernSimonsDensity_pureGauge hg hu, Canon.ChernSimonsForm.alternation_apply
    fun i j k => (Matrix.trace (Canon.pureGauge g t (Canon.coordinateVector i) *
      Canon.pureGauge g t (Canon.coordinateVector j) *
      Canon.pureGauge g t (Canon.coordinateVector k))).re]
  set X := Canon.pureGauge g t (Canon.coordinateVector 2)
  simp only [h₀, h₁, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul]
  rw [Matrix.trace_mul_cycle W X W]
  rw [show (Matrix.trace (X * W * W)).re = (Matrix.trace (W * W * X)).re by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]]
  ring

/-- A unitary map with vanishing third partial derivative has pure gauge density zero. -/
theorem chernSimonsDensity_pureGauge_of_eq_zero
    {g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {t : Fin 3 → ℝ}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) t) (hu : ∀ᶠ z in 𝓝 t, (g z)ᴴ * g z = 1)
    (h₂ : Canon.matrixDeriv g t (Canon.coordinateVector 2) = 0) :
    Canon.chernSimonsDensity (Canon.pureGauge g) t = 0 := by
  rw [Canon.chernSimonsDensity_pureGauge hg hu, Canon.ChernSimonsForm.alternation_apply
    fun i j k => (Matrix.trace (Canon.pureGauge g t (Canon.coordinateVector i) *
      Canon.pureGauge g t (Canon.coordinateVector j) *
      Canon.pureGauge g t (Canon.coordinateVector k))).re]
  simp [show Canon.pureGauge g t (Canon.coordinateVector 2) = 0 by simp [Canon.pureGauge, h₂]]

/-- If a form and a pure gauge form have density zero, the gauge transform has the density of the
exact term. -/
theorem chernSimonsDensity_gaugeTransformed_of_eq_zero
    {g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {t : Fin 3 → ℝ}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) t) (hu : ∀ᶠ z in 𝓝 t, (g z)ᴴ * g z = 1)
    (ha : ∀ v i j, DifferentiableAt ℝ (fun z => a z v i j) t)
    (ha₀ : Canon.chernSimonsDensity a t = 0)
    (hg₀ : Canon.chernSimonsDensity (Canon.pureGauge g) t = 0) :
    Canon.chernSimonsDensity (Canon.gaugeTransformed g a) t = -Canon.gaugeExactTerm g a t := by
  rw [Canon.chernSimonsDensity_gaugeTransformed hg hu ha, ha₀, hg₀]
  ring

end Gauge

end
