/-
A regular zigzag in a window.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A long regular curve of winding zero

For an amplitude `A ≥ 0` the curve `s ↦ (s - A s * sin (2 K s), A s * sin (K s))` is regular
however large `K` is, and is fast where `A` is a positive constant.

## Main definitions

* `PuncturedTorus.zigzag`, `PuncturedTorus.zigzagDeriv`.
-/

open Filter Set Real
open scoped Topology ContDiff

noncomputable section

namespace PuncturedTorus

variable (A : ℝ → ℝ) (K : ℝ)

/-- The zigzag of amplitude `A` and frequency `K`. -/
def zigzag (s : ℝ) : ℝ × ℝ :=
  (s - A s * sin (2 * (K * s)), A s * sin (K * s))

/-- The velocity of the zigzag. -/
def zigzagDeriv (s : ℝ) : ℝ × ℝ :=
  (1 - (deriv A s * sin (2 * (K * s)) + A s * (cos (2 * (K * s)) * (2 * K))),
    deriv A s * sin (K * s) + A s * (cos (K * s) * K))

variable {A K}

theorem hasDerivAt_zigzag (hA : Differentiable ℝ A) (s : ℝ) :
    HasDerivAt (zigzag A K) (zigzagDeriv A K s) s := by
  have h1 : HasDerivAt (fun s => K * s) K s := by simpa using (hasDerivAt_id s).const_mul K
  have h2 : HasDerivAt (fun s => 2 * (K * s)) (2 * K) s := h1.const_mul 2
  exact ((hasDerivAt_id s).sub ((hA s).hasDerivAt.mul h2.sin)).prodMk
    ((hA s).hasDerivAt.mul h1.sin)

theorem contDiff_zigzag (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (zigzag A K) :=
  (contDiff_id.sub (hA.mul (contDiff_const.mul (contDiff_const.mul contDiff_id)).sin)).prodMk
    (hA.mul (contDiff_const.mul contDiff_id).sin)

theorem contDiff_zigzagDeriv (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (zigzagDeriv A K) := by
  have hd : ContDiff ℝ ∞ (deriv A) := (contDiff_infty_iff_deriv.1 hA).2
  have hl : ContDiff ℝ ∞ fun s : ℝ => K * s := contDiff_const.mul contDiff_id
  have hl2 : ContDiff ℝ ∞ fun s : ℝ => 2 * (K * s) := contDiff_const.mul hl
  exact (contDiff_const.sub ((hd.mul hl2.sin).add (hA.mul (hl2.cos.mul contDiff_const)))).prodMk
    ((hd.mul hl.sin).add (hA.mul (hl.cos.mul contDiff_const)))

/-- Where the amplitude vanishes near a time the curve is the straight segment. -/
theorem zigzag_of_eventually_zero {s : ℝ} (h : A =ᶠ[𝓝 s] fun _ => 0) :
    zigzag A K s = (s, 0) ∧ zigzagDeriv A K s = (1, 0) := by
  have h' : deriv A s = 0 := h.deriv_eq.trans (by simp)
  simp [zigzag, zigzagDeriv, h.eq_of_nhds, h']

/-- The zigzag is regular. -/
theorem zigzagDeriv_ne_zero {s : ℝ} (hA : 0 ≤ A s) (hK : 0 ≤ K) : zigzagDeriv A K s ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [zigzagDeriv, Prod.fst_zero, Prod.snd_zero, sin_two_mul, cos_two_mul] at h1 h2
  have h3 := sin_sq_add_cos_sq (K * s)
  have h4 : 1 + 2 * (A s * K * sin (K * s) ^ 2) = 0 := by
    linear_combination h1 + 2 * cos (K * s) * h2 + 2 * A s * K * h3
  nlinarith [mul_nonneg (mul_nonneg hA hK) (sq_nonneg (sin (K * s)))]

/-- Where the amplitude is a constant the zigzag is fast. -/
theorem le_abs_zigzagDeriv {s α : ℝ} (hA : A s = α) (hd : deriv A s = 0) (hα : 0 ≤ α)
    (hK : 0 ≤ K) :
    α * K / 2 ≤ |(zigzagDeriv A K s).1| + |(zigzagDeriv A K s).2| := by
  simp only [zigzagDeriv, hA, hd, zero_mul, zero_add, cos_two_mul]
  have hαK : 0 ≤ α * K := mul_nonneg hα hK
  set c := cos (K * s)
  rcases le_or_gt (1 / 2) |c| with hc | hc
  · have : α * (c * K) = α * K * c := by ring
    rw [this, abs_mul (α * K) c, abs_of_nonneg hαK]
    nlinarith [mul_le_mul_of_nonneg_left hc hαK,
      abs_nonneg (1 - α * ((2 * c ^ 2 - 1) * (2 * K)))]
  · have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs c, abs_nonneg c]
    nlinarith [le_abs_self (1 - α * ((2 * c ^ 2 - 1) * (2 * K))), abs_nonneg (α * (c * K)),
      mul_nonneg hαK (sub_nonneg.2 hc2)]

end PuncturedTorus

end
