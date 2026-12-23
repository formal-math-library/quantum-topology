/-
The weighted norms of 1-forms under a change of the metric by a constant factor.
-/
import Canon.InstantonFloer.Orientation.SobolevSections

/-!
# Scaling the metric

When the metric of a part of `ℝ × S³` is multiplied by `r²`, the volume grows by `r⁴` and the
squares of lengths of 1-forms shrink by `r²`.  The Levi-Civita connection stays the same.

## Main results

* `SingularInstanton.SobolevData.normSq_scaled`: the norm of 1-forms.
* `SingularInstanton.SobolevData.gradientNormSq_scaled`: the norm of their covariant derivatives.
-/

open scoped Quaternion RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace SingularInstanton.SobolevData

/-- The density of the volume of a metric, given by its matrices in the frame of `ℝ × S³`. -/
def metricDensity (G : ℝ → ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  Real.sqrt (G t x).det

/-- The pointwise norm of 1-forms in a metric, where `c` gives their components in the frame. -/
def metricNorm (c : PairPath → Fin 4 → ℝ → ℍ[ℝ] → ℍ[ℝ])
    (G : ℝ → ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (v : PairPath) (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  Real.sqrt (∑ μ, ∑ ν, (G t x)⁻¹ μ ν * inner ℝ (c v μ t x) (c v ν t x))

/-- The quaternions `1, i, j, k`.  The frame of `ℝ × S³` is `∂/∂t` and the fields `x i, x j, x k`. -/
def metricFrame : Fin 4 → ℍ[ℝ] :=
  ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- The components of the brackets of the fields of the frame. -/
def metricBracket (μ ν σ : Fin 4) : ℝ :=
  inner ℝ (metricFrame μ * metricFrame ν - metricFrame ν * metricFrame μ) (metricFrame σ)

/-- The derivative along a field of the frame. -/
def metricAlong {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : Fin 4)
    (f : ℝ → ℍ[ℝ] → F) (t : ℝ) (x : ℍ[ℝ]) : F :=
  if a = 0 then deriv (fun s => f s x) t
  else deriv (fun s => f t (Real.cos s • x + Real.sin s • (x * metricFrame a))) 0

/-- The products `⟨∇_μ e_ν, e_ρ⟩` of the Levi-Civita connection, by the formula of Koszul. -/
def koszul (G : ℝ → ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (μ ν ρ : Fin 4) (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  1 / 2 * (metricAlong μ (fun s y => G s y ν ρ) t x + metricAlong ν (fun s y => G s y ρ μ) t x -
    metricAlong ρ (fun s y => G s y μ ν) t x +
    ∑ σ, (metricBracket μ ν σ * G t x σ ρ - metricBracket ν ρ σ * G t x σ μ +
      metricBracket ρ μ σ * G t x σ ν))

/-- The components of the covariant derivative of the 1-form `u` by `A` and the Levi-Civita
connection. -/
def metricGradient (c : PairPath → Fin 4 → ℝ → ℍ[ℝ] → ℍ[ℝ])
    (G : ℝ → ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (A u : PairPath) (μ ν : Fin 4) (t : ℝ)
    (x : ℍ[ℝ]) : ℍ[ℝ] :=
  metricAlong μ (c u ν) t x + (c A μ t x * c u ν t x - c u ν t x * c A μ t x) -
    ∑ ρ, ∑ σ, (koszul G μ ν ρ t x * (G t x)⁻¹ ρ σ) • c u σ t x

/-- The square of the pointwise norm of the covariant derivative. -/
def metricGradientSq (c : PairPath → Fin 4 → ℝ → ℍ[ℝ] → ℍ[ℝ])
    (G : ℝ → ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (A u : PairPath) (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  ∑ μ, ∑ μ', ∑ ν, ∑ ν', (G t x)⁻¹ μ μ' * (G t x)⁻¹ ν ν' *
    inner ℝ (metricGradient c G A u μ ν t x) (metricGradient c G A u μ' ν' t x)

/-- The square of the weighted norm of the covariant derivative, where `m` is the measure on
`ℝ × S³`, or on a part of it, to which the density of the volume refers. -/
def gradientNormSq (c : PairPath → Fin 4 → ℝ → ℍ[ℝ] → ℍ[ℝ])
    (m : Measure (ℝ × EuclideanSpace ℝ (Fin 4))) (G : ℝ → ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ)
    (A : PairPath) (ε : ℝ) (u : PairPath) : ENNReal :=
  ∫⁻ p, ENNReal.ofReal (Real.exp (2 * ε * p.1) * metricDensity G p.1 (toQuaternion p.2) *
    metricGradientSq c G A u p.1 (toQuaternion p.2)) ∂m

variable (G : ℝ → ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) {r : ℝ} (hr : 0 < r)
include hr

/-- The inverse of the matrix of the metric. -/
theorem inv_scaled (M : Matrix (Fin 4) (Fin 4) ℝ) : (r ^ 2 • M)⁻¹ = (r ^ 2)⁻¹ • M⁻¹ := by
  have h0 : r ^ 2 ≠ 0 := by positivity
  by_cases h : IsUnit M.det
  · exact Matrix.inv_smul' M (Units.mk0 (r ^ 2) h0) h
  · have h1 : ¬ IsUnit (r ^ 2 • M).det := by
      rw [Matrix.det_smul]
      exact fun h2 => h (isUnit_of_mul_isUnit_right h2)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h1,
      smul_zero]

/-- The volume. -/
theorem density_scaled (t : ℝ) (x : ℍ[ℝ]) :
    metricDensity (fun t x => r ^ 2 • G t x) t x = r ^ 4 * metricDensity G t x := by
  have h : (r ^ 2) ^ 4 = (r ^ 4) ^ 2 := by ring
  rw [metricDensity, metricDensity, Matrix.det_smul, Fintype.card_fin, h,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Under the change of the metric by the factor `r²` the square of the norm of a 1-form grows by
the factor `r²`, since the volume grows by `r⁴`.  Here `D` has the volume and the norm of the
metric `G`, and `D'` those of `r² G`. -/
theorem normSq_scaled (c : PairPath → Fin 4 → ℝ → ℍ[ℝ] → ℍ[ℝ]) (D D' : SobolevData)
    (hV : D'.slice = D.slice)
    (hD : ∀ t x, D.density t x = metricDensity G t x)
    (hN : ∀ v t x, D.norm v t x = metricNorm c G v t x)
    (hD' : ∀ t x, D'.density t x = metricDensity (fun t x => r ^ 2 • G t x) t x)
    (hN' : ∀ v t x, D'.norm v t x = metricNorm c (fun t x => r ^ 2 • G t x) v t x)
    (ε : ℝ) (u : SectionClass) :
    normSq D' D'.norm ε u = ENNReal.ofReal (r ^ 2) * normSq D D.norm ε u := by
  have h (v : PairPath) (t : ℝ) (x : ℍ[ℝ]) : metricNorm c (fun t x => r ^ 2 • G t x) v t x =
      r⁻¹ * metricNorm c G v t x := by
    have h1 : r⁻¹ = Real.sqrt (r ^ 2)⁻¹ := by
      rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
    rw [metricNorm, metricNorm, h1, ← Real.sqrt_mul (by positivity)]
    simp only [inv_scaled hr, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have h2 (v : PairPath) (t : ℝ) (x : ℍ[ℝ]) : D'.density t x * D'.norm v t x ^ 2 =
      r ^ 2 * (D.density t x * D.norm v t x ^ 2) := by
    rw [hD', hN', hD, hN, density_scaled G hr, h]
    field_simp
  clear hD hN hD' hN'
  obtain ⟨V, d, hd, n, hn, m, hm⟩ := D
  obtain ⟨V', d', hd', n', hn', m', hm'⟩ := D'
  obtain rfl : V' = V := hV
  rw [normSq, normSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine congrArg ENNReal.ofReal ?_
  linear_combination Real.exp (2 * ε * p.1) * h2 (ofClass u) p.1 (toQuaternion p.2)

/-- The square of the norm of the covariant derivative stays the same. -/
theorem gradientNormSq_scaled (c : PairPath → Fin 4 → ℝ → ℍ[ℝ] → ℍ[ℝ])
    (m : Measure (ℝ × EuclideanSpace ℝ (Fin 4))) (A : PairPath) (ε : ℝ) (u : PairPath) :
    gradientNormSq c m (fun t x => r ^ 2 • G t x) A ε u =
      gradientNormSq c m G A ε u := by
  have h0 : r ^ 2 ≠ 0 := by positivity
  have h1 (μ ν ρ : Fin 4) (t : ℝ) (x : ℍ[ℝ]) : koszul (fun t x => r ^ 2 • G t x) μ ν ρ t x =
      r ^ 2 * koszul G μ ν ρ t x := by
    have h2 (a b c : Fin 4) : metricAlong a (fun s y => r ^ 2 * G s y b c) t x =
        r ^ 2 * metricAlong a (fun s y => G s y b c) t x := by
      simp only [metricAlong]
      split_ifs
      · exact deriv_const_mul_field (r ^ 2)
      · exact deriv_const_mul_field (r ^ 2)
    have h3 : ∑ σ, (metricBracket μ ν σ * (r ^ 2 * G t x σ ρ) - metricBracket ν ρ σ *
        (r ^ 2 * G t x σ μ) + metricBracket ρ μ σ * (r ^ 2 * G t x σ ν)) = r ^ 2 * ∑ σ,
          (metricBracket μ ν σ * G t x σ ρ - metricBracket ν ρ σ * G t x σ μ +
            metricBracket ρ μ σ * G t x σ ν) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    simp only [koszul, Matrix.smul_apply, smul_eq_mul, h2, h3]
    ring
  have h2 (μ ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) :
      metricGradient c (fun t x => r ^ 2 • G t x) A u μ ν t x =
        metricGradient c G A u μ ν t x := by
    have h3 (a b : ℝ) : r ^ 2 * a * ((r ^ 2)⁻¹ * b) = a * b := by
      field_simp
    simp only [metricGradient, h1, inv_scaled hr, Matrix.smul_apply, smul_eq_mul, h3]
  have h3 (t : ℝ) (x : ℍ[ℝ]) : r ^ 4 * metricGradientSq c (fun t x => r ^ 2 • G t x) A u t x =
      metricGradientSq c G A u t x := by
    simp only [metricGradientSq, h2, inv_scaled hr, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun μ' _ => Finset.sum_congr rfl
      fun ν _ => Finset.sum_congr rfl fun ν' _ => ?_
    field_simp
  rw [gradientNormSq, gradientNormSq]
  refine lintegral_congr fun p => congrArg ENNReal.ofReal ?_
  rw [density_scaled G hr, ← h3]
  ring

end SingularInstanton.SobolevData
