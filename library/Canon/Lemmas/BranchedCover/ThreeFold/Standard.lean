/-
The standard three-fold covering of the 3-sphere over a two-component unlink.
-/
import Canon.Lemmas.Knot.OpenBook
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The standard simple three-fold covering of the 3-sphere

In the coordinates `(z₁, z₂)` of `ℂ²` the map of the 3-sphere to itself is the normalisation of
`(z₁³ - 3 z₁ |z₂|², z₂ |z₂|²)`.  Off the circle `z₂ = 0` the sphere is `ℂ × S¹` by
`(z, θ) ↦ (z, e^{iθ}) / √(1 + |z|²)`, and the map is `(z, θ) ↦ (z³ - 3 z, θ)`.  The cubic
`z³ - 3 z` has the two critical values `± 2`, so the map is branched over the two circles
`z = 2` and `z = -2`, which form an unlink, with sheets `0, 1` exchanged around the first and
`0, 2` around the second.  In the variable `s` with `z = 2 cos s` the cubic is `s ↦ 3 s`.

## Main definitions

* `BranchedCover.axisPoint`: the coordinates `(z, θ)`.
* `BranchedCover.cubicCover`: the covering.
* `BranchedCover.cubicBranch`: the two branch circles.

## Main results

* `BranchedCover.cubicCover_axisPoint`, `BranchedCover.cubic_two_mul_cos`.
-/

open Metric Set Knot.OpenBook

noncomputable section

namespace BranchedCover

/-- The length of a pair of complex numbers as a vector of `ℝ⁴`. -/
def pairLength (a b : ℂ) : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)

/-- A pair other than `(0, 0)` has positive length. -/
theorem pairLength_pos {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < pairLength a b := by
  refine Real.sqrt_pos.2 ?_
  rcases h with h | h <;> positivity

/-- The point of the sphere in the direction of a pair of complex numbers other than `(0, 0)`. -/
def unitPoint (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨(pairLength a b)⁻¹ • pt a b, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (pairLength_pos h).le,
      show ‖pt a b‖ = pairLength a b by
        rw [pairLength, ← Real.sqrt_sq (norm_nonneg (pt a b)), norm_sq_eq, z₁_pt, z₂_pt]]
    exact inv_mul_cancel₀ (pairLength_pos h).ne'⟩

/-- The cubic `z³ - 3 z`. -/
def cubic (z : ℂ) : ℂ := z ^ 3 - 3 * z

/-- In the variable `s` with `z = 2 cos s` the cubic is `s ↦ 3 s`. -/
theorem cubic_two_mul_cos (s : ℂ) : cubic (2 * Complex.cos s) = 2 * Complex.cos (3 * s) := by
  rw [Complex.cos_three_mul, cubic]
  ring

/-- The point `(z, e^{iθ}) / √(1 + |z|²)` of the sphere. -/
def axisPoint (q : ℂ × ℝ) : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  unitPoint q.1 (Complex.exp (q.2 * Complex.I)) (.inr (Complex.exp_ne_zero _))

/-- The two coordinates of the cubic covering before normalisation do not both vanish. -/
theorem cubicCover_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    z₁ x.1 ^ 3 - 3 * z₁ x.1 * (‖z₂ x.1‖ : ℂ) ^ 2 ≠ 0 ∨ z₂ x.1 * (‖z₂ x.1‖ : ℂ) ^ 2 ≠ 0 := by
  by_cases hb : z₂ x.1 = 0
  · refine .inl ?_
    have hn := norm_sq_eq x.1
    rw [mem_sphere_zero_iff_norm.1 x.2, hb, norm_zero] at hn
    have ha : z₁ x.1 ≠ 0 := fun ha => by simp [ha] at hn
    simp [hb, ha]
  · exact .inr (mul_ne_zero hb (pow_ne_zero 2 (by simpa using hb)))

/-- The standard three-fold covering of the sphere. -/
def cubicCover (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  unitPoint _ _ (cubicCover_ne_zero x)

/-- The two branch circles `z = 2` and `z = -2`. -/
def cubicBranch : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  range (fun θ : ℝ => axisPoint (2, θ)) ∪ range fun θ : ℝ => axisPoint (-2, θ)

/-- A positive multiple of a pair gives the same point of the sphere. -/
theorem unitPoint_smul {a b : ℂ} {c : ℝ} (hc : 0 < c) (h : a ≠ 0 ∨ b ≠ 0)
    (h' : (c : ℂ) * a ≠ 0 ∨ (c : ℂ) * b ≠ 0) :
    unitPoint ((c : ℂ) * a) ((c : ℂ) * b) h' = unitPoint a b h := by
  refine Subtype.ext ?_
  have hl : pairLength ((c : ℂ) * a) ((c : ℂ) * b) = c * pairLength a b := by
    rw [pairLength, pairLength, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
      mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hp : pt ((c : ℂ) * a) ((c : ℂ) * b) = c • pt a b := by
    ext i
    fin_cases i <;> simp [pt]
  show (pairLength _ _)⁻¹ • pt _ _ = (pairLength a b)⁻¹ • pt a b
  rw [hl, hp, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Off the circle `z₂ = 0` the covering is `(z, θ) ↦ (z³ - 3 z, θ)`. -/
theorem cubicCover_axisPoint (q : ℂ × ℝ) :
    cubicCover (axisPoint q) = axisPoint (cubic q.1, q.2) := by
  set e := Complex.exp (q.2 * Complex.I)
  have hl := pairLength_pos (a := q.1) (b := e) (.inr (Complex.exp_ne_zero _))
  set c := (pairLength q.1 e)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hl
  have h1 : z₁ (axisPoint q).1 = (c : ℂ) * q.1 := by
    apply Complex.ext <;> simp [axisPoint, unitPoint, pt, c, e]
  have h2 : z₂ (axisPoint q).1 = (c : ℂ) * e := by
    apply Complex.ext <;> simp [axisPoint, unitPoint, pt, c, e]
  have hn : (‖z₂ (axisPoint q).1‖ : ℂ) = c := by
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    simp [e, Complex.norm_exp_ofReal_mul_I]
  refine Eq.trans ?_ (unitPoint_smul (pow_pos hc0 3) (a := cubic q.1) (b := e)
    (.inr (Complex.exp_ne_zero _))
    (.inr (mul_ne_zero (by exact_mod_cast (pow_pos hc0 3).ne') (Complex.exp_ne_zero _))))
  have ha : z₁ (axisPoint q).1 ^ 3 - 3 * z₁ (axisPoint q).1 * (‖z₂ (axisPoint q).1‖ : ℂ) ^ 2 =
      ((c ^ 3 : ℝ) : ℂ) * cubic q.1 := by
    rw [hn, h1, cubic]; push_cast; ring
  have hb : z₂ (axisPoint q).1 * (‖z₂ (axisPoint q).1‖ : ℂ) ^ 2 = ((c ^ 3 : ℝ) : ℂ) * e := by
    rw [hn, h2]; push_cast; ring
  unfold cubicCover
  congr 1

end BranchedCover
