/-
The zeros and signs of the heights of round circles near a core.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.NearCircles

/-!
# Where a moved circle crosses the core

The height of the circle moved by `p η` and enlarged by `q η` has at an angle the sign of the
cosine less the cosine at the common points with the core, and it falls on the upper half.  As `η`
tends to zero these common points tend to the angles with cosine `-q / p`.

## Main results

* `FarFloer.Signs.shiftHeight_pos_iff`, `shiftHeight_neg_iff`: the signs.
* `FarFloer.Signs.deriv_shiftHeight_neg`: it falls on the upper half.
* `FarFloer.Signs.tendsto_crossCos`: the limit of the zeros.
-/

noncomputable section

open Set Function Filter Topology
open scoped Real

namespace FarFloer.Signs

variable {R δ p q η : ℝ}

/-- The cosine at the common points of the moved circle and the core. -/
def crossCos (R p q η : ℝ) : ℝ :=
  (p ^ 2 * η - 2 * R * q - q ^ 2 * η) / (2 * R * p)

/-- It is continuous in the displacement. -/
theorem tendsto_crossCos (hR : R ≠ 0) (hp : p ≠ 0) :
    Tendsto (crossCos R p q) (𝓝 0) (𝓝 (-q / p)) := by
  have h : Continuous (crossCos R p q) := by unfold crossCos; fun_prop
  convert h.tendsto 0 using 2
  simp only [crossCos, mul_zero, zero_sub, sub_zero]
  field_simp

variable (hR : 0 < R) (hδ : 0 < δ) (hp : 0 < p) (hη : 0 < η) (h : |p * η| < R + q * η)
include h

/-- For small displacements the height is defined at all angles. -/
theorem mem_shiftDomain_of_lt (θ : ℝ) : (η, θ) ∈ shiftDomain R p q := by
  have h2 : (p * η) ^ 2 < (R + q * η) ^ 2 := sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2
  have := Real.sin_sq_add_cos_sq θ
  have hg : 0 < shiftGap R p q (η, θ) ∧ (p * η * Real.cos θ) ^ 2 < shiftGap R p q (η, θ) := by
    unfold shiftGap
    constructor <;> nlinarith [sq_nonneg (p * η * Real.cos θ)]
  refine ⟨hg.1, ?_⟩
  have := abs_lt.1 (abs_lt_of_sq_lt_sq (a := p * η * Real.cos θ)
    (by rw [Real.sq_sqrt hg.1.le]; exact hg.2) (Real.sqrt_nonneg _))
  unfold shiftRadius
  linarith

include hR hδ hp hη

/-- Outside the core, on it or inside it according to the cosine. -/
theorem shiftHeight_sign (θ : ℝ) :
    (0 < shiftHeight R δ p q (η, θ) ↔ crossCos R p q η < Real.cos θ) ∧
      (shiftHeight R δ p q (η, θ) < 0 ↔ Real.cos θ < crossCos R p q η) := by
  obtain ⟨hg, hρ⟩ := mem_shiftDomain_of_lt h θ
  set ρ := shiftRadius R p q (η, θ) with hρdef
  have hroot : ρ ^ 2 - 2 * ρ * (p * η * Real.cos θ) + (p * η) ^ 2 - (R + q * η) ^ 2 = 0 := by
    have hs := Real.sq_sqrt hg.le
    rw [hρdef]
    unfold shiftRadius shiftGap at *
    linear_combination hs - (p * η) ^ 2 * Real.sin_sq_add_cos_sq θ
  -- the value of the form at the core
  have key : (ρ - R) * (ρ + R - 2 * (p * η * Real.cos θ)) =
      2 * R * p * η * (Real.cos θ - crossCos R p q η) := by
    unfold crossCos
    field_simp
    linear_combination hroot
  have hsum : 0 < ρ + R - 2 * (p * η * Real.cos θ) := by
    have : 0 < ρ - 2 * (p * η * Real.cos θ) := by
      nlinarith [sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2]
    linarith
  have hscale : 0 < 2 * R * p * η := by positivity
  have hden : 0 < 2 * δ * ρ := by positivity
  have e : shiftHeight R δ p q (η, θ) = (ρ ^ 2 - R ^ 2) / (2 * δ * ρ) := rfl
  rw [e, div_pos_iff_of_pos_right hden, div_neg_iff]
  refine ⟨⟨fun hh => ?_, fun hh => ?_⟩, ⟨fun hh => ?_, fun hh => Or.inr ⟨?_, hden⟩⟩⟩
  · have : 0 < ρ - R := by nlinarith
    have := mul_pos this hsum
    rw [key] at this
    linarith [(mul_pos_iff_of_pos_left hscale).1 this]
  · have h1 : 0 < (ρ - R) * (ρ + R - 2 * (p * η * Real.cos θ)) :=
      key ▸ mul_pos hscale (sub_pos.2 hh)
    nlinarith [(mul_pos_iff_of_pos_right hsum).1 h1]
  · rcases hh with ⟨-, h'⟩ | ⟨h', -⟩
    · linarith
    have : ρ - R < 0 := by nlinarith
    have := mul_neg_of_neg_of_pos this hsum
    rw [key] at this
    nlinarith
  · have h1 : (ρ - R) * (ρ + R - 2 * (p * η * Real.cos θ)) < 0 :=
      key ▸ mul_neg_of_pos_of_neg hscale (sub_neg.2 hh)
    have : ρ - R < 0 := by nlinarith
    nlinarith

/-- The height is outside the core where the cosine is above the common value. -/
theorem shiftHeight_pos_iff (θ : ℝ) :
    0 < shiftHeight R δ p q (η, θ) ↔ crossCos R p q η < Real.cos θ :=
  (shiftHeight_sign hR hδ hp hη h θ).1

/-- It is inside where it is below. -/
theorem shiftHeight_neg_iff (θ : ℝ) :
    shiftHeight R δ p q (η, θ) < 0 ↔ Real.cos θ < crossCos R p q η :=
  (shiftHeight_sign hR hδ hp hη h θ).2

/-- **It falls on the upper half.** -/
theorem deriv_shiftHeight_neg {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    deriv (fun u => shiftHeight R δ p q (η, u)) θ < 0 := by
  obtain ⟨hg, hρ⟩ := mem_shiftDomain_of_lt h θ
  set g := shiftGap R p q (η, θ) with hgdef
  set ρ := shiftRadius R p q (η, θ) with hρdef
  have hsq := Real.sqrt_pos.2 hg
  have hdg : HasDerivAt (fun u => shiftGap R p q (η, u))
      (-((p * η) ^ 2 * (2 * Real.sin θ * Real.cos θ))) θ := by
    have := (((Real.hasDerivAt_sin θ).pow 2).const_mul ((p * η) ^ 2)).const_sub ((R + q * η) ^ 2)
    simpa [shiftGap, mul_comm, mul_assoc, mul_left_comm] using this
  have hdρ : HasDerivAt (fun u => shiftRadius R p q (η, u))
      (-(p * η * Real.sin θ) * ρ / √g) θ := by
    refine ((((Real.hasDerivAt_cos θ).const_mul (p * η)).add (hdg.sqrt hg.ne')).congr_deriv ?_)
    rw [hρdef, hgdef]
    unfold shiftRadius
    rw [← hgdef]
    field_simp
    ring
  have hd : HasDerivAt (fun u => shiftHeight R δ p q (η, u))
      (-(p * η * Real.sin θ) * ρ / √g * ((ρ ^ 2 + R ^ 2) / (2 * δ * ρ ^ 2))) θ := by
    refine ((((hdρ.pow 2).sub_const (R ^ 2)).div (hdρ.const_mul (2 * δ))
      (mul_pos (mul_pos two_pos hδ) hρ).ne').congr_deriv ?_)
    simp only [Pi.pow_apply, ← hρdef]
    field_simp
    ring
  rw [hd.deriv]
  have := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have : 0 < p * η * Real.sin θ * ρ / √g * ((ρ ^ 2 + R ^ 2) / (2 * δ * ρ ^ 2)) := by positivity
  rw [neg_mul, neg_div, neg_mul]
  linarith

end FarFloer.Signs

end
