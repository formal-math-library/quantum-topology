/-
A round sphere across a great circle is a great sphere up to homeomorphism.
-/
import Canon.FurtherTheorems.GraphKnot.Proofs.SphereCoords

/-!
# Round spheres across a great circle

The points of the 3-sphere whose second complex coordinate lies on a chord of the unit disc form a
round 2-sphere.  A homeomorphism of the 3-sphere carries it to a great sphere, and the circle of the
points with vanishing first coordinate to a great circle.

## Main results

* `FurtherTheorems.GraphKnot.exists_homeomorph_level`
-/

noncomputable section

open Canon Canon.SphereThree
open scoped ComplexConjugate

namespace FurtherTheorems.GraphKnot

theorem one_sub_mul_pos {s : ℝ} (hs : s ^ 2 < 1) (x : SphereThree) : 0 < 1 - s * x.1 0 := by
  have h1 := Knot.sum_sq_apply_sphere x
  nlinarith [sq_nonneg (s - x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]

/-- The Möbius transformation of the 3-sphere along the first axis that carries the points with
first coordinate `s` to a great sphere. -/
def boost (s : ℝ) (hs : s ^ 2 < 1) (x : SphereThree) : SphereThree :=
  Knot.sphereMk ((x.1 0 - s) / (1 - s * x.1 0)) (√(1 - s ^ 2) * x.1 1 / (1 - s * x.1 0))
    (√(1 - s ^ 2) * x.1 2 / (1 - s * x.1 0)) (√(1 - s ^ 2) * x.1 3 / (1 - s * x.1 0)) (by
    have h2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
    have h3 := (one_sub_mul_pos hs x).ne'
    simp only [div_pow, ← add_div]
    rw [div_eq_one_iff_eq (pow_ne_zero 2 h3)]
    linear_combination (1 - s ^ 2) * Knot.sum_sq_apply_sphere x +
      (x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2) * h2)

theorem boost_boost {s t : ℝ} (hs : s ^ 2 < 1) (ht : t ^ 2 < 1) (hst : t = -s) (x : SphereThree) :
    boost t ht (boost s hs x) = x := by
  subst hst
  have h2 : √(1 - s ^ 2) * √(1 - s ^ 2) = 1 - s ^ 2 := Real.mul_self_sqrt (by linarith)
  have h3 := (one_sub_mul_pos hs x).ne'
  have h4 : 1 - s ^ 2 ≠ 0 := by linarith
  have h5 : 1 - -s * (boost s hs x).1 0 = (1 - s ^ 2) / (1 - s * x.1 0) := by
    show 1 - -s * ((x.1 0 - s) / (1 - s * x.1 0)) = _
    rw [eq_div_iff h3, sub_mul, mul_assoc, div_mul_cancel₀ _ h3]
    ring
  have h6 (a : ℝ) : √(1 - (-s) ^ 2) * (√(1 - s ^ 2) * a / (1 - s * x.1 0)) /
      ((1 - s ^ 2) / (1 - s * x.1 0)) = a := by
    rw [neg_sq, ← mul_div_assoc, div_div_div_cancel_right₀ h3, ← mul_assoc, h2,
      mul_div_cancel_left₀ _ h4]
  refine Knot.sphere_ext_apply ?_ ((congrArg _ h5).trans (h6 _)) ((congrArg _ h5).trans (h6 _))
    ((congrArg _ h5).trans (h6 _))
  show ((boost s hs x).1 0 - -s) / (1 - -s * (boost s hs x).1 0) = x.1 0
  rw [h5, div_eq_iff (div_ne_zero h4 h3)]
  show (x.1 0 - s) / (1 - s * x.1 0) - -s = _
  rw [← mul_div_assoc, eq_div_iff h3, sub_mul, div_mul_cancel₀ _ h3]
  ring

theorem continuous_boost {s : ℝ} (hs : s ^ 2 < 1) : Continuous (boost s hs) := by
  have h (x : SphereThree) : 1 - s * x.1 0 ≠ 0 := (one_sub_mul_pos hs x).ne'
  refine Knot.continuous_sphereMk ?_ ?_ ?_ ?_ _ <;> fun_prop (disch := exact h _)

/-- The map of the 3-sphere that turns the second complex coordinate and exchanges it with the
first. -/
def turnSwap (u : Circle) (y : SphereThree) : SphereThree :=
  spherePoint (u * secondCoord y) (firstCoord y) (by
    rw [norm_mul, u.norm_coe, one_mul, add_comm, norm_sq_firstCoord_add])

theorem continuous_turnSwap (u : Circle) : Continuous (turnSwap u) :=
  continuous_spherePoint (continuous_const.mul continuous_secondCoord) continuous_firstCoord _

theorem turnSwap_injective (u : Circle) : Function.Injective (turnSwap u) := fun _ _ h =>
  eq_of_coord_eq (congrArg secondCoord h) (mul_left_cancel₀ u.coe_ne_zero (congrArg firstCoord h))

/-- **Round spheres across a great circle.** -/
theorem exists_homeomorph_level (u : Circle) {s : ℝ} (hs : s ^ 2 < 1) :
    ∃ M : SphereThree ≃ₜ SphereThree,
      (∀ y, 0 < (M y).1 0 ↔ s < (u * secondCoord y).re) ∧
      (∀ y, (M y).1 0 < 0 ↔ (u * secondCoord y).re < s) ∧
      ∀ y, (M y).1 2 = 0 ∧ (M y).1 3 = 0 ↔ firstCoord y = 0 := by
  have hc : Continuous (boost s hs ∘ turnSwap u) :=
    (continuous_boost hs).comp (continuous_turnSwap u)
  have hi : Function.Injective (boost s hs ∘ turnSwap u) :=
    (Function.LeftInverse.injective fun x =>
      boost_boost hs (by rwa [neg_sq]) (Eq.refl (-s)) x).comp (turnSwap_injective u)
  have hs' : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  refine ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨hi, Manifold3.CompressibleTorus.surjective_of_injective hc hi⟩), fun y => ?_, fun y => ?_,
      fun y => ?_⟩ <;> have hd := one_sub_mul_pos hs (turnSwap u y)
  · exact (div_pos_iff_of_pos_right hd).trans sub_pos
  · exact (div_lt_iff₀ hd).trans (by rw [zero_mul]; exact sub_neg)
  · have h (a : ℝ) : √(1 - s ^ 2) * a / (1 - s * (turnSwap u y).1 0) = 0 ↔ a = 0 := by
      rw [div_eq_zero_iff, or_iff_left hd.ne', mul_eq_zero, or_iff_right hs']
    exact (and_congr (h _) (h _)).trans (Complex.ext_iff (z := firstCoord y) (w := 0)).symm

end FurtherTheorems.GraphKnot
