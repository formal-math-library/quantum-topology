/-
The element `-1` of the pin group of the line.
-/
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Line

/-!
# The element `-1` of the pin group of the line

## Main results

* `ComplementaryLemmas.LineBrane.negOne_val`: the element is `-1` in the Clifford algebra.
* `ComplementaryLemmas.LineBrane.pinPlusTwistedAd_negOne`: it covers the identity matrix.
-/

open CliffordAlgebra Manifold

noncomputable section

namespace ComplementaryLemmas.LineBrane

/-- The quadratic form `x²` on the line. -/
abbrev lineForm : QuadraticForm ℝ (Fin 1 → ℝ) := QuadraticMap.weightedSumSquares ℝ fun _ => (1 : ℝ)

/-- A unit vector of the line as an element of the pin group. -/
def unitVector (v : Fin 1 → ℝ) (hv : lineForm v = 1) : Lorentz.pinPlusGroup 1 :=
  have h : ι lineForm v * ι lineForm v = 1 := by rw [ι_sq_scalar, hv, map_one]
  ⟨⟨ι lineForm v, ι lineForm v, h, h⟩, Subgroup.subset_closure ⟨v, hv, rfl⟩⟩

/-- The element `-1` of the pin group. -/
def negOne : Lorentz.pinPlusGroup 1 :=
  unitVector (fun _ => -1) (by simp [QuadraticMap.weightedSumSquares_apply]) *
    unitVector (fun _ => 1) (by simp [QuadraticMap.weightedSumSquares_apply])

/-- The element is `-1` in the Clifford algebra. -/
theorem negOne_val : negOne.val.val = -1 := by
  have h : (fun _ => -1 : Fin 1 → ℝ) = -fun _ => 1 := rfl
  change ι lineForm (fun _ => -1) * ι lineForm (fun _ => 1) = -1
  rw [h, map_neg, neg_mul, ι_sq_scalar]
  simp [QuadraticMap.weightedSumSquares_apply]

/-- The square of the element is `1`. -/
theorem negOne_mul_self : negOne * negOne = 1 :=
  Subtype.ext (Units.ext ((congrArg₂ (· * ·) negOne_val negOne_val).trans (by simp)))

/-- The element `-1` covers the identity matrix. -/
theorem pinPlusTwistedAd_negOne : pinPlusTwistedAd 1 negOne = 1 := by
  rw [← pinPlusTwistedAd_one 1]
  have h1 : (negOne.val⁻¹).val = -1 :=
    (congrArg (fun u : Lorentz.pinPlusGroup 1 => u.val.val)
      (inv_eq_of_mul_eq_one_left negOne_mul_self)).trans negOne_val
  have h2 : ∀ x : CliffordAlgebra lineForm, involute negOne.val.val * x * (negOne.val⁻¹).val =
      involute (1 : Lorentz.pinPlusGroup 1).val.val * x *
        ((1 : Lorentz.pinPlusGroup 1).val⁻¹).val :=
    fun x => by
      rw [h1, negOne_val]
      simp
  unfold pinPlusTwistedAd
  refine congrArg Matrix.of (funext₂ fun r s => ?_)
  rw [h2]

end ComplementaryLemmas.LineBrane
