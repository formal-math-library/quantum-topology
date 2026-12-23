/-
Turns of a disc about one of its points.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Turns of a disc about a point

The Möbius map of the disc of squared radius `ρ` which carries a point of the disc to the centre
conjugates the rotations about the centre to the turns about that point.

## Main definitions

* `DefectTQFT.HandlebodyModel.discMap`: the Möbius map.
* `DefectTQFT.HandlebodyModel.discTurn`: the turn about a point by an angle.

## Main results

* `DefectTQFT.HandlebodyModel.normSq_discTurn_le`, `normSq_discTurn_eq_iff`: a turn keeps the disc
  and its circle.
* `DefectTQFT.HandlebodyModel.discTurn_neg`: the opposite turn undoes it.
-/

open scoped ContDiff
open Complex ComplexConjugate

noncomputable section

namespace DefectTQFT.HandlebodyModel

/-- The Möbius map of the disc of squared radius `ρ` which carries `p` to the centre. -/
def discMap (ρ : ℝ) (p v : ℂ) : ℂ :=
  ρ * (v - p) / (ρ - conj p * v)

/-- The turn of the disc of squared radius `ρ` about `p` by the angle `φ`. -/
def discTurn (ρ : ℝ) (p : ℂ) (φ : ℝ) (v : ℂ) : ℂ :=
  discMap ρ (-p) (Circle.exp φ * discMap ρ p v)

variable {ρ : ℝ} {p v : ℂ}

/-- The denominator of the Möbius map does not vanish on the disc. -/
theorem discMap_den_ne_zero (hp : normSq p < ρ) (hv : normSq v ≤ ρ) :
    (ρ : ℂ) - conj p * v ≠ 0 := fun h => by
  have e : normSq (ρ : ℂ) = normSq (conj p * v) := congrArg normSq (sub_eq_zero.1 h)
  rw [normSq_ofReal, map_mul, normSq_conj] at e
  nlinarith [normSq_nonneg p, normSq_nonneg v]

/-- The distance of the image from the circle. -/
theorem sub_normSq_discMap (hp : normSq p < ρ) (hv : normSq v ≤ ρ) :
    ρ - normSq (discMap ρ p v) =
      ρ * (ρ - normSq p) * (ρ - normSq v) / normSq ((ρ : ℂ) - conj p * v) := by
  have h := normSq_pos.2 (discMap_den_ne_zero hp hv)
  rw [discMap, map_div₀, map_mul, normSq_ofReal, eq_div_iff h.ne', sub_mul,
    div_mul_cancel₀ _ h.ne']
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
  ring

/-- The Möbius map keeps the disc. -/
theorem normSq_discMap_le (hp : normSq p < ρ) (hv : normSq v ≤ ρ) :
    normSq (discMap ρ p v) ≤ ρ := by
  have h := sub_normSq_discMap hp hv
  have h0 : 0 ≤ ρ * (ρ - normSq p) * (ρ - normSq v) / normSq ((ρ : ℂ) - conj p * v) :=
    div_nonneg (mul_nonneg (mul_nonneg ((normSq_nonneg p).trans hp.le) (by linarith))
      (by linarith)) (normSq_nonneg _)
  linarith

/-- The Möbius map keeps the circle, and only the circle goes to the circle. -/
theorem normSq_discMap_eq_iff (hp : normSq p < ρ) (hv : normSq v ≤ ρ) :
    normSq (discMap ρ p v) = ρ ↔ normSq v = ρ := by
  have h := sub_normSq_discMap hp hv
  have hρ : 0 < ρ := lt_of_le_of_lt (normSq_nonneg p) hp
  have hd := normSq_pos.2 (discMap_den_ne_zero hp hv)
  constructor <;> intro e
  · rw [e, sub_self, eq_comm, div_eq_zero_iff, or_iff_left hd.ne', mul_eq_zero,
      or_iff_right (mul_pos hρ (sub_pos.2 hp)).ne'] at h
    linarith
  · rw [e, sub_self, mul_zero, zero_div] at h
    linarith

/-- The opposite Möbius map undoes it. -/
theorem discMap_neg_discMap (hp : normSq p < ρ) (hv : normSq v ≤ ρ) :
    discMap ρ (-p) (discMap ρ p v) = v := by
  have h1 := discMap_den_ne_zero hp hv
  have h2 := discMap_den_ne_zero (p := -p) (by rwa [normSq_neg]) (normSq_discMap_le hp hv)
  rw [discMap, div_eq_iff h2]
  have e : discMap ρ p v * ((ρ : ℂ) - conj p * v) = ρ * (v - p) := div_mul_cancel₀ _ h1
  simp only [map_neg]
  linear_combination e

/-- The Möbius map carries the point to the centre. -/
theorem discMap_self : discMap ρ p p = 0 := by
  simp [discMap]

theorem normSq_exp_mul (φ : ℝ) (w : ℂ) : normSq ((Circle.exp φ : ℂ) * w) = normSq w := by
  rw [map_mul, Circle.normSq_coe, one_mul]

/-- A turn keeps the disc. -/
theorem normSq_discTurn_le (φ : ℝ) (hp : normSq p < ρ) (hv : normSq v ≤ ρ) :
    normSq (discTurn ρ p φ v) ≤ ρ :=
  normSq_discMap_le (by rwa [normSq_neg])
    ((normSq_exp_mul φ _).le.trans (normSq_discMap_le hp hv))

/-- A turn keeps the circle, and only the circle goes to the circle. -/
theorem normSq_discTurn_eq_iff (φ : ℝ) (hp : normSq p < ρ) (hv : normSq v ≤ ρ) :
    normSq (discTurn ρ p φ v) = ρ ↔ normSq v = ρ := by
  rw [discTurn, normSq_discMap_eq_iff (by rwa [normSq_neg])
    ((normSq_exp_mul φ _).le.trans (normSq_discMap_le hp hv)), normSq_exp_mul,
    normSq_discMap_eq_iff hp hv]

/-- The Möbius map undoes the opposite one. -/
theorem discMap_discMap_neg (hp : normSq p < ρ) (hv : normSq v ≤ ρ) :
    discMap ρ p (discMap ρ (-p) v) = v := by
  simpa using discMap_neg_discMap (p := -p) (v := v) (by rwa [normSq_neg]) hv

/-- The opposite turn undoes a turn. -/
theorem discTurn_neg (φ : ℝ) (hp : normSq p < ρ) (hv : normSq v ≤ ρ) :
    discTurn ρ p (-φ) (discTurn ρ p φ v) = v := by
  rw [discTurn, discTurn, discMap_discMap_neg hp
    ((normSq_exp_mul φ _).le.trans (normSq_discMap_le hp hv)), ← mul_assoc, ← Circle.coe_mul,
    ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, Circle.coe_one, one_mul,
    discMap_neg_discMap hp hv]

/-- A turn by whole turns is the identity. -/
theorem discTurn_of_int {φ : ℝ} {n : ℤ} (h : φ = n * (2 * Real.pi)) (hp : normSq p < ρ)
    (hv : normSq v ≤ ρ) : discTurn ρ p φ v = v := by
  rw [discTurn, h, Circle.exp_int_mul_two_pi, Circle.coe_one, one_mul, discMap_neg_discMap hp hv]

/-- The point stands still. -/
theorem discTurn_self (φ : ℝ) (hρ : ρ ≠ 0) : discTurn ρ p φ p = p := by
  simp [discTurn, discMap, Complex.ofReal_ne_zero.2 hρ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R φ : E → ℝ} {P V : E → ℂ} {x : E}

/-- The Möbius map is smooth in all its arguments. -/
theorem contDiffAt_discMap (hR : ContDiffAt ℝ ∞ R x) (hP : ContDiffAt ℝ ∞ P x)
    (hV : ContDiffAt ℝ ∞ V x) (hd : (R x : ℂ) - conj (P x) * V x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => discMap (R y) (P y) (V y)) x := by
  have hR' : ContDiffAt ℝ ∞ (fun y => (R y : ℂ)) x := ofRealCLM.contDiff.contDiffAt.comp x hR
  exact (hR'.mul (hV.sub hP)).mul
    ((hR'.sub ((conjCLE.contDiff.contDiffAt.comp x hP).mul hV)).inv hd)

/-- The turn is smooth in all its arguments. -/
theorem contDiffAt_discTurn (hR : ContDiffAt ℝ ∞ R x) (hP : ContDiffAt ℝ ∞ P x)
    (hφ : ContDiffAt ℝ ∞ φ x) (hV : ContDiffAt ℝ ∞ V x) (hp : normSq (P x) < R x)
    (hv : normSq (V x) ≤ R x) :
    ContDiffAt ℝ ∞ (fun y => discTurn (R y) (P y) (φ y) (V y)) x := by
  have he : ContDiffAt ℝ ∞ (fun y => (Circle.exp (φ y) : ℂ)) x := by
    simp only [Circle.coe_exp]
    exact ((ofRealCLM.contDiff.contDiffAt.comp x hφ).mul contDiffAt_const).cexp
  exact contDiffAt_discMap hR hP.neg
    (he.mul (contDiffAt_discMap hR hP hV (discMap_den_ne_zero hp hv)))
    (discMap_den_ne_zero (by rwa [Complex.normSq_neg])
      ((normSq_exp_mul _ _).le.trans (normSq_discMap_le hp hv)))

end DefectTQFT.HandlebodyModel

end
