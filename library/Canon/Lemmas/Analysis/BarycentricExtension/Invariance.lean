/-
Invariance of the dilatation of the barycentric extension.
-/
import Canon.Lemmas.Analysis.BarycentricExtension.Derivative
import Canon.Lemmas.Kleinian.Uniformisation.Dilatation

/-!
# The dilatation and real Möbius maps

If two maps of the line correspond under real Möbius maps on the two sides then so do their
extensions, and the dilatations have equal moduli at corresponding points.

## Main results

* `BarycentricExtension.hasDerivAt_realMoebius`: the derivative of a real Möbius map.
* `BarycentricExtension.norm_dilatationOf_moebius`: the invariance.
-/

open Complex Filter MeasureTheory Set Topology
open Kleinian.Uniformisation (IsDilatationOn)
open scoped ComplexConjugate

noncomputable section

namespace BarycentricExtension

variable {a b c d a' b' c' d' : ℝ} {z : ℂ}

/-- The derivative of a real Möbius map. -/
theorem hasDerivAt_realMoebius (hdet : 0 < a * d - b * c) (hz : z.im ≠ 0) :
    HasDerivAt (realMoebius a b c d)
      (((a * d - b * c : ℝ) : ℂ) / ((c : ℂ) * z + d) ^ 2) z := by
  have h := (((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)).div
    (((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ)) (denom_ne_zero hdet hz)
  refine h.congr_deriv ?_
  push_cast
  simp only [id_eq, mul_one]
  ring

/-- Real Möbius maps of positive determinant have no critical point. -/
theorem deriv_realMoebius_ne_zero (hdet : 0 < a * d - b * c) (hz : z.im ≠ 0) :
    deriv (realMoebius a b c d) z ≠ 0 := by
  rw [(hasDerivAt_realMoebius hdet hz).deriv]
  exact div_ne_zero (ofReal_ne_zero.2 hdet.ne') (pow_ne_zero 2 (denom_ne_zero hdet hz))

/-- Real Möbius maps are holomorphic on the upper half-plane. -/
theorem differentiableOn_realMoebius (hdet : 0 < a * d - b * c) :
    DifferentiableOn ℂ (realMoebius a b c d) upper := fun _ hz =>
  (hasDerivAt_realMoebius hdet (ne_of_gt hz)).differentiableAt.differentiableWithinAt

/-- **The modulus of the dilatation is invariant.** -/
theorem norm_dilatationOf_moebius (φ ψ : ℝ ≃o ℝ) (hdet : 0 < a * d - b * c)
    (hdet' : 0 < a' * d' - b' * c')
    (h : ∀ᵐ x, ψ ((a * x + b) / (c * x + d)) = (a' * φ x + b') / (c' * φ x + d'))
    (hz : 0 < z.im) :
    ‖dilatationOf ψ (realMoebius a b c d z)‖ = ‖dilatationOf φ z‖ := by
  set γ := realMoebius a b c d
  set g := realMoebius a' b' c' d'
  have hγ' : ∀ w ∈ upper, deriv γ w ≠ 0 := fun w hw => deriv_realMoebius_ne_zero hdet (ne_of_gt hw)
  have h1 := ((isDilatationOn_extension φ).comp_left isOpen_upper isOpen_upper
    (differentiableOn_realMoebius hdet')
    (fun w hw => deriv_realMoebius_ne_zero hdet' (ne_of_gt hw))
    fun w hw => im_extension_pos φ hw).congr_fun isOpen_upper
      (g := extension ψ ∘ γ) fun w hw => extension_moebius φ ψ hdet hdet' h hw
  have h2 := (isDilatationOn_extension ψ).comp_right isOpen_upper isOpen_upper
    (differentiableOn_realMoebius hdet) hγ' (fun w hw => im_realMoebius_pos hdet hw)
    (ν := fun w => dilatationOf ψ (γ w) * conj (deriv γ w) / deriv γ w)
    fun w hw => (div_mul_cancel₀ _ (hγ' w hw)).symm
  have h3 := congrArg norm (h2.eqOn h1 hz)
  rw [norm_div, norm_mul, norm_conj, mul_div_assoc,
    div_self (norm_ne_zero_iff.2 (hγ' z hz)), mul_one] at h3
  exact h3

end BarycentricExtension
