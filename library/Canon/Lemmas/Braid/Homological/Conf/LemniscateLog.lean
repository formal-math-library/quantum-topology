import Canon.Lemmas.Braid.Homological.Conf.Lemniscate
import Canon.Lemmas.Topology.CircleLog

/-!
# The figure eight lifts to the cover of the two logarithms

The figure eight winds as often around a point of its right lobe as against it around the mirror
point of its left lobe, so the logarithm of the product of its differences with the two points can
be chosen of period one.

## Main results

* `Braid.Lemniscate.exists_log`: logarithms of the differences with a point of the axis.
* `Braid.Lemniscate.log_add_log_periodic`: for two mirror points their sum has period one.
-/

open Real Topology Set ComplexConjugate

namespace Braid.Lemniscate

variable {m w h p : ℝ}

/-- The logarithm of the difference with a point of the axis off the node and the ends, starting
with the branch cut upwards. -/
theorem exists_log (hw : 0 < w) (hh : 0 < h) (hp : p ≠ m) (hp' : |p - m| ≠ w) :
    ∃ L : ℝ → ℂ, Continuous L ∧ (∀ θ, Complex.exp (L θ) = curve m w h θ - p) ∧
      L 0 = LKCover.lowerLog ((m - p : ℝ) : ℂ) := by
  obtain ⟨l, hl, hexp⟩ := CircleLog.exists_continuous_log (fun θ => curve m w h θ - p)
    (continuous_curve.sub continuous_const) (curve_sub_ne_zero hw hh hp hp')
  refine ⟨fun θ => l θ - l 0 + LKCover.lowerLog ((m - p : ℝ) : ℂ),
    (hl.sub continuous_const).add continuous_const, fun θ => ?_, by simp⟩
  have hne : ((m - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm hp))
  rw [Complex.exp_add, Complex.exp_sub, hexp, hexp, LKCover.exp_lowerLog hne, curve_zero,
    ← Complex.ofReal_sub, div_mul_cancel₀ _ hne]

/-- Half a period later the curve is at the mirror image in the vertical line through the
node. -/
theorem curve_add_half (θ : ℝ) :
    curve m w h (θ + 1 / 2) = ((2 * m : ℝ) : ℂ) - conj (curve m w h θ) := by
  apply Complex.ext
  · show m + w * Real.sin (2 * π * (θ + 1 / 2)) =
      (((2 * m : ℝ) : ℂ) - conj (curve m w h θ)).re
    rw [Complex.sub_re, Complex.conj_re, Complex.ofReal_re, re_curve,
      show 2 * π * (θ + 1 / 2) = 2 * π * θ + π by ring, Real.sin_add_pi]
    ring
  · show -(h * Real.sin (4 * π * (θ + 1 / 2))) =
      (((2 * m : ℝ) : ℂ) - conj (curve m w h θ)).im
    rw [Complex.sub_im, Complex.conj_im, Complex.ofReal_im,
      show 4 * π * (θ + 1 / 2) = 4 * π * θ + 2 * π by ring, Real.sin_add_two_pi]
    simp [curve]

/-- **Mirror points.**  The sum of the logarithms at two mirror points has period one. -/
theorem log_add_log_periodic {a b : ℝ} (hab : a + b = 2 * m) {La Lb : ℝ → ℂ} (hLa : Continuous La)
    (hLb : Continuous Lb) (ha : ∀ θ, Complex.exp (La θ) = curve m w h θ - a)
    (hb : ∀ θ, Complex.exp (Lb θ) = curve m w h θ - b) :
    Function.Periodic (fun θ => La θ + Lb θ) 1 := by
  let l : ℝ → ℂ := fun θ => La θ + Lb θ
  have hconj : ∀ θ, Complex.exp (l (θ + 1 / 2)) = Complex.exp (conj (l θ)) := by
    intro θ
    have hm : ((2 * m : ℝ) : ℂ) = a + b := by rw [← Complex.ofReal_add, hab]
    show Complex.exp (La (θ + 1 / 2) + Lb (θ + 1 / 2)) = Complex.exp (conj (La θ + Lb θ))
    rw [Complex.exp_conj, Complex.exp_add, Complex.exp_add, ha, hb, ha, hb, curve_add_half, hm,
      map_mul, map_sub, map_sub, Complex.conj_ofReal, Complex.conj_ofReal]
    ring
  have hcont : Continuous fun θ => l (θ + 1 / 2) - conj (l θ) :=
    ((hLa.add hLb).comp (continuous_id.add continuous_const)).sub
      (Complex.continuous_conj.comp (hLa.add hLb))
  have hint : ∀ θ, ∃ k : ℤ, l (θ + 1 / 2) - conj (l θ) = k * (2 * π * Complex.I) := fun θ => by
    rw [← Complex.exp_eq_one_iff, Complex.exp_sub, hconj, div_self (Complex.exp_ne_zero _)]
  intro θ
  have h1 := Complex.eq_of_continuous_of_forall_exists_int_mul hcont hint (θ + 1 / 2) θ
  obtain ⟨k, hk⟩ := hint θ
  rw [show θ + 1 / 2 + 1 / 2 = θ + 1 by ring, hk] at h1
  have h2 := congrArg conj hk
  rw [map_sub, Complex.conj_conj, map_mul, map_mul, map_mul, map_intCast, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I] at h2
  show l (θ + 1) = l θ
  linear_combination h1 + h2

end Braid.Lemniscate
