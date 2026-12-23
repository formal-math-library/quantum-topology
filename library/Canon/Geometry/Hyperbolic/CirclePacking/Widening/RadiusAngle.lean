import Canon.Geometry.Hyperbolic.CirclePacking

namespace CirclePackingWidening.RadiusAngle

open CirclePacking

/-- Two unit circles of the Euclidean plane meeting at the angle `2π/3` have centres at distance
`1`: `1 + 1 + 2 cos (2π/3) = 1`. -/
theorem centerDist_zero_two_pi_div_three : centerDist 0 (2 * Real.pi / 3) 1 1 = 1 := by
  show √(1 ^ 2 + 1 ^ 2 + 2 * 1 * 1 * Real.cos (2 * Real.pi / 3)) = 1
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  norm_num

/-- Three unit circles of the Euclidean plane meeting pairwise at the angle `2π/3`: the triangle
of centres is equilateral of side `1`, and its angle is `π/3`. -/
theorem triangleAngle_zero_two_pi_div_three :
    triangleAngle 0 (2 * Real.pi / 3) (2 * Real.pi / 3) (2 * Real.pi / 3) 1 1 1 = Real.pi / 3 := by
  show Real.arccos ((centerDist 0 (2 * Real.pi / 3) 1 1 ^ 2 +
    centerDist 0 (2 * Real.pi / 3) 1 1 ^ 2 - centerDist 0 (2 * Real.pi / 3) 1 1 ^ 2) /
    (2 * centerDist 0 (2 * Real.pi / 3) 1 1 * centerDist 0 (2 * Real.pi / 3) 1 1)) = _
  rw [centerDist_zero_two_pi_div_three,
    show ((1 : ℝ) ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1 * 1) = Real.cos (Real.pi / 3) by
      rw [Real.cos_pi_div_three]; norm_num,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- The source's assumption on the angle, as we formalise it, fails in Lean here: `2π/3` is not in `[0, π/2]`. -/
theorem two_pi_div_three_not_mem_Icc : 2 * Real.pi / 3 ∉ Set.Icc 0 (Real.pi / 2) := by
  rintro ⟨-, h⟩
  linarith [Real.pi_pos]

/-- On the unit sphere (`κ = 1`) two tangent circles of angular radius `π/4` have centres at
angular distance `π/2`. -/
theorem centerDist_one_pi_div_four :
    centerDist 1 0 (Real.pi / 4) (Real.pi / 4) = Real.pi / 2 := by
  show Real.arccos (Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4) -
    Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4) * Real.cos 0) = Real.pi / 2
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_zero,
    show √2 / 2 * (√2 / 2) - √2 / 2 * (√2 / 2) * 1 = (0 : ℝ) by ring, Real.arccos_zero]

/-- Three mutually tangent circles of angular radius `π/4` on the unit sphere: the triangle of
centres is the octant, of angle `π/2` (three of them sum to more than `π`). -/
theorem triangleAngle_one_pi_div_four :
    triangleAngle 1 0 0 0 (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) = Real.pi / 2 := by
  show Real.arccos ((Real.cos (centerDist 1 0 (Real.pi / 4) (Real.pi / 4)) -
    Real.cos (centerDist 1 0 (Real.pi / 4) (Real.pi / 4)) *
      Real.cos (centerDist 1 0 (Real.pi / 4) (Real.pi / 4))) /
    (Real.sin (centerDist 1 0 (Real.pi / 4) (Real.pi / 4)) *
      Real.sin (centerDist 1 0 (Real.pi / 4) (Real.pi / 4)))) = _
  rw [centerDist_one_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- The source's assumption on the curvature fails here: the sign `1` (spherical) is neither `0`
(Euclidean) nor `-1` (hyperbolic). -/
theorem one_ne_zero_and_ne_neg_one : (1 : SignType) ≠ 0 ∧ (1 : SignType) ≠ -1 := by
  decide

/-- The printed case back: circles of radii `x, y ≥ 0` tangent in the Euclidean plane have centres
at distance `x + y`. -/
theorem centerDist_zero_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : centerDist 0 0 x y = x + y := by
  show √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos 0) = x + y
  rw [Real.cos_zero, show x ^ 2 + y ^ 2 + 2 * x * y * 1 = (x + y) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

end CirclePackingWidening.RadiusAngle
