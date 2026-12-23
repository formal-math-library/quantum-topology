import Canon.Braid.Homological.HalfTwist
import Canon.Lemmas.Braid.Homological.Ray.Sector

/-!
# Rays near two neighbouring standard punctures

For the `n` standard punctures the coordinate `Braid.twistCoord n i` puts `p_i` and `p_{i+1}` at
`-1` and `1`; in it the half twist is `Braid.Ray.halfTurn`, the other punctures have real part at
distance at least `3` from `0`, and the disc lies within distance `2 (n + 1)`.  With final angles
within `Braid.angleTol n` of `-π / 2` the curved rays stay in two strips on either side of `0`
that meet no other puncture, and on the right they compare with the straight ray as on the left.

## Main statements

* `Braid.twistCoord_halfTwist`: the half twist in the coordinate.
* `Braid.three_le_abs_re_twistCoord`: the other punctures are far.
* `Braid.Ray.straight_mul_side_pos'`: the straight ray below `1` against a right ray.
* `Braid.re_mem_of_mem_straightSet_of_norm_le_one`: the strip of a left ray.
-/

open Complex

namespace Braid

namespace Ray

/-- In the lower half plane, outside the mirror of the set between the straight ray below `-1` and
a left ray, the straight ray below `1` and the right ray have the same side. -/
theorem straight_mul_side_pos' {c : ℝ} {z : ℂ} (hz : z.im < 0)
    (hzs : mirror z ∉ straightSet (-Real.pi - c)) :
    0 < (z.re - 1) * side (rightGraph c ‖z‖) z := by
  have h := straight_mul_side_pos (c := -Real.pi - c) (z := mirror z)
    (by simpa using hz) hzs
  rw [mirror_re, norm_mirror, side_mirror] at h
  have e : -Real.pi - leftGraph (-Real.pi - c) ‖z‖ = rightGraph c ‖z‖ := by
    unfold leftGraph rightGraph
    ring
  rw [e] at h
  nlinarith

end Ray

/-- The coordinate in which the punctures `i` and `i + 1` are `-1` and `1`. -/
noncomputable def twistCoord (n i : ℕ) (z : ℂ) : ℂ :=
  (z - (standardMid n i : ℂ)) * ((n : ℂ) + 1)

/-- How far the final angles of the curved rays may be from `-π / 2`. -/
noncomputable def angleTol (n : ℕ) : ℝ :=
  1 / (8 * ((n : ℝ) + 1))

/-- The tolerance is positive. -/
theorem angleTol_pos (n : ℕ) : 0 < angleTol n := by
  unfold angleTol
  positivity

/-- The tolerance is less than a quarter turn. -/
theorem angleTol_lt (n : ℕ) : angleTol n < Real.pi / 2 := by
  have h : angleTol n ≤ 1 / 8 := by
    rw [angleTol]
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  linarith [Real.two_le_pi]

/-- The coordinate is continuous. -/
theorem continuous_twistCoord (n i : ℕ) : Continuous (twistCoord n i) := by
  unfold twistCoord
  fun_prop

/-- The real part of the coordinate. -/
theorem twistCoord_re (n i : ℕ) (z : ℂ) :
    (twistCoord n i z).re = (z.re - standardMid n i) * ((n : ℝ) + 1) := by
  simp [twistCoord]

/-- The imaginary part of the coordinate. -/
theorem twistCoord_im (n i : ℕ) (z : ℂ) : (twistCoord n i z).im = z.im * ((n : ℝ) + 1) := by
  simp [twistCoord]

/-- The coordinate keeps the lower half plane. -/
theorem twistCoord_im_neg_iff (n i : ℕ) (z : ℂ) : (twistCoord n i z).im < 0 ↔ z.im < 0 := by
  rw [twistCoord_im]
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  constructor <;> intro hz <;> nlinarith

/-- The norm of the coordinate. -/
theorem norm_twistCoord (n i : ℕ) (z : ℂ) :
    ‖twistCoord n i z‖ = ‖z - (standardMid n i : ℂ)‖ * ((n : ℝ) + 1) := by
  rw [twistCoord, norm_mul]
  congr 1
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The disc lies within distance `2 (n + 1)` of `0` in the coordinate. -/
theorem norm_twistCoord_le {n i : ℕ} (hi : i < n - 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖twistCoord n i z‖ ≤ 2 * ((n : ℝ) + 1) := by
  rw [norm_twistCoord]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h := norm_standardMid_add_le hi (two_div_le_three_div n)
  have h2 : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
  calc ‖z - (standardMid n i : ℂ)‖ ≤ ‖z‖ + ‖(standardMid n i : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by linarith
    _ = 2 := by norm_num

/-- The left puncture is `-1`. -/
theorem twistCoord_left (n i : ℕ) : twistCoord n i (standardCoord n i) = -1 := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [twistCoord, standardCoord, standardMid]
  push_cast
  field_simp
  ring

/-- The right puncture is `1`. -/
theorem twistCoord_right (n i : ℕ) : twistCoord n i (standardCoord n (i + 1)) = 1 := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [twistCoord, standardCoord, standardMid]
  push_cast
  field_simp
  ring

/-- The other punctures have real part at distance at least `3` from `0`. -/
theorem three_le_abs_re_twistCoord (n : ℕ) {i j : ℕ} (h : j ≠ i) (h' : j ≠ i + 1) :
    3 ≤ |(twistCoord n i (standardCoord n j)).re| := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [twistCoord_re, ofReal_re, standardCoord, standardMid, ← sub_div,
    div_mul_cancel₀ _ hn.ne']
  rcases Nat.lt_or_ge j i with hlt | hge
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    exact le_trans (by linarith) (neg_le_abs _)
  · have : (i : ℝ) + 2 ≤ j := by exact_mod_cast (show i + 2 ≤ j by omega)
    exact le_trans (by linarith) (le_abs_self _)

/-- The coordinate is injective. -/
theorem twistCoord_injective (n i : ℕ) : Function.Injective (twistCoord n i) := fun z w h => by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simpa [twistCoord, hn] using h

/-- A marked point with coordinate in the open strip `|re| < 3` is one of the two punctures. -/
theorem eq_or_eq_of_mem_punctures {n i : ℕ} {z : ℂ} (hz : z ∈ punctures (standardPunctures n))
    (h : |(twistCoord n i z).re| < 3) : twistCoord n i z = -1 ∨ twistCoord n i z = 1 := by
  obtain ⟨j, rfl⟩ := mem_punctures_standardPunctures.1 hz
  by_cases h1 : (j : ℕ) = i
  · exact Or.inl (by rw [h1, twistCoord_left])
  by_cases h2 : (j : ℕ) = i + 1
  · exact Or.inr (by rw [h2, twistCoord_right])
  exact absurd (three_le_abs_re_twistCoord n h1 h2) h.not_ge

/-- **The half twist in the coordinate** is the half turn. -/
theorem twistCoord_halfTwist {n : ℕ} (i : Fin (n - 1)) (z : Metric.closedBall (0 : ℂ) 1) :
    twistCoord n i ((halfTwist n i).1 z : ℂ) = Ray.halfTurn (twistCoord n i z) := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h : ((halfTwist n i).1 z : ℂ) =
      DiscTwist.rotate (standardMid n i) (2 * (1 / ((n : ℝ) + 1))) Real.pi (z : ℂ) := by
    rw [mul_one_div]
    rfl
  rw [h, Ray.rotate_eq_add_mul_halfTurn _ (by positivity), twistCoord, add_sub_cancel_left]
  push_cast
  rw [div_div_eq_mul_div, div_one, mul_comm (1 / ((n : ℂ) + 1)), mul_assoc,
    one_div_mul_cancel hn, mul_one]
  rfl

/-- The half twist fixes the points at distance at least two from `0` in the coordinate. -/
theorem halfTwist_eq_self {n : ℕ} (i : Fin (n - 1)) (z : Metric.closedBall (0 : ℂ) 1)
    (h : 2 ≤ ‖twistCoord n i z‖) : (halfTwist n i).1 z = z :=
  Subtype.ext (twistCoord_injective n i
    ((twistCoord_halfTwist i z).trans (Ray.halfTurn_of_two_le_norm h)))

/-- Between the straight ray below `-1` and a left ray whose final angle is just before `-π / 2`,
inside the disc: the open strip left of `0` that meets no other puncture. -/
theorem re_mem_of_mem_straightSet_of_norm_le_one {n i : ℕ} (hi : i < n - 1) {c : ℝ}
    (hc : -(Real.pi / 2) - angleTol n ≤ c) (hc' : c < -(Real.pi / 2)) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hm : twistCoord n i z ∈ Ray.straightSet c) (him : z.im < 0) :
    -(5 / 2) < (twistCoord n i z).re ∧ (twistCoord n i z).re < 0 := by
  have h := Ray.re_mem_of_mem_straightSet (angleTol_lt n) hc hc' hm
    ((twistCoord_im_neg_iff n i z).2 him) (norm_twistCoord_le hi hz)
  have h2 : 2 * ((n : ℝ) + 1) * angleTol n = 1 / 4 := by
    rw [angleTol]
    field_simp
    ring
  rw [h2] at h
  exact ⟨by linarith [h.1], h.2⟩

/-- A window of left rays with final angles within the tolerance stays, inside the disc, in the
strip of the two punctures. -/
theorem abs_re_lt_of_mem_leftWindow {n i : ℕ} (hi : i < n - 1) {a b : ℝ}
    (ha : -(Real.pi / 2) - angleTol n ≤ a) (hb : b ≤ -(Real.pi / 2) + angleTol n) (hab : a ≤ b)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hm : twistCoord n i z ∈ Ray.leftWindow a b) :
    |(twistCoord n i z).re| < 5 / 2 := by
  have h := Ray.abs_re_le_of_mem_leftWindow (angleTol_pos n).le (angleTol_lt n) ha hb hab hm
    (norm_twistCoord_le hi hz)
  have h2 : 2 * ((n : ℝ) + 1) * angleTol n = 1 / 4 := by
    rw [angleTol]
    field_simp
    ring
  linarith

end Braid
