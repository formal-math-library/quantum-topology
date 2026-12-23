/-
Tests for `Canon.Hyperbolic.FigureEightVolume`.
-/
import Canon.Hyperbolic.FigureEightVolume
import Canon.Lemmas.Hyperbolic.FigureEightClosedForm
import Canon.Lemmas.Hyperbolic.FigureEightModulus
import Canon.Lemmas.Hyperbolic.FigureEightVolume
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.Knot.FigureEightAPolynomial
import Canon.Lemmas.Knot.FigureEightCurvePath
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Tests for the volume function of the figure-eight knot

The longitude eigenvalue `l` is checked against the A-polynomial of the figure-eight knot in the
3-sphere, for every real `y`: the pair `(l, exp (iy))` is a zero of it, and `l` is the root of the
larger modulus.  Its values are computed at `0`, `π/6`, `π/2`; it is real and at most `-1` for
`|y| ≤ π/3` and of modulus `1` for `π/3 ≤ y ≤ 2π/3`.

The volume is a function on the A-polynomial curve: its value depends only on the eigenvalue
`m = exp (iy)`, and it is the same for `m`, `m⁻¹` and `-m`.  So the complete structure, at `y = 0`
and at every other multiple of `π`, has the volume `6 Λ(π/3) = 2 (Λ(7π/6) - Λ(5π/6)) = 2.0298…`.
The volume function is also checked through its derivative, which is `-2 log |l|` for
`0 < y < π/2`, `2 log |l|` for `-π/2 < y < 0` and `0` at `y = 0`, and for `0 < y ≤ π/3` is the
classical `-2 arcosh (1 + cos 2y - cos 4y)`; through its strict decrease on `[0, π/3]`, so that
every structure with `0 < |y| ≤ π/3` has less volume than the complete one; and through its
vanishing on `[π/3, 2π/3]`.

The integral is evaluated in closed form: for every real `y` and `θ = arccos (cos 2y - 1/2) / 2`
the volume is `2 (Λ(θ + y) + Λ(θ - y))`, the function that describes the growth of the coloured
Jones polynomials in the source; for `0 ≤ y ≤ π/3` the modulus of `l` is
`sin (θ + y) / sin (θ - y)`.  In particular the volume is `2 (Λ(5π/12) + Λ(π/12))` at `y = π/6`, it
is positive for `|y| < π/3`, and it vanishes at `y = π/3`, the cone angle `2π/3` at which the
structures degenerate to a Euclidean one.  In the parameter `a = 1 + y/π` the volume is twice the
function `Λ(aπ + θ(a)/2) - Λ(aπ - θ(a)/2)`, and its second derivative at the complete structure is
`-4√3`.
-/

namespace Hyperbolic

namespace FigureEightVolumeSanity

open Real MeasureTheory intervalIntegral

/-! ### The longitude eigenvalue -/

/-- At the complete structure, where the meridian has the eigenvalue `1`, the longitude has the
eigenvalue `-1`. -/
theorem longitude_zero : figureEightVolume.longitude 0 = -1 :=
  FigureEightLongitude.complex_apply_zero fun _ => rfl

/-- At `y = π/6` the equation for the longitude is `l + l⁻¹ = -4`, and the eigenvalue is the root
`-2 - √3`, not the root `-2 + √3`. -/
theorem longitude_pi_div_six : figureEightVolume.longitude (π / 6) = ((-2 - √3 : ℝ) : ℂ) :=
  FigureEightLongitude.complex_apply_pi_div_six fun _ => rfl

/-- At `y = π/2`, where the meridian has the eigenvalue `i`, the longitude has the
eigenvalue `1`. -/
theorem longitude_pi_div_two : figureEightVolume.longitude (π / 2) = 1 :=
  FigureEightLongitude.complex_apply_pi_div_two fun _ => rfl

/-- The eigenvalue depends continuously on `y`. -/
theorem continuous_longitude : Continuous figureEightVolume.longitude :=
  FigureEightLongitude.continuous_complex fun _ => rfl

/-- For `|y| ≤ π/3` the eigenvalue is the real number `c - √(c² - 1)`, with the real square root
and `c = cos 4y - cos 2y - 1`. -/
theorem longitude_eq_ofReal {y : ℝ} (hy : |y| ≤ π / 3) :
    figureEightVolume.longitude y =
      ((cos (4 * y) - cos (2 * y) - 1 - √((cos (4 * y) - cos (2 * y) - 1) ^ 2 - 1) : ℝ) : ℂ) :=
  FigureEightLongitude.complex_eq_ofReal (fun _ => rfl) hy

/-- For `|y| ≤ π/3` the eigenvalue is real and at most `-1`. -/
theorem longitude_im_re {y : ℝ} (hy : |y| ≤ π / 3) :
    (figureEightVolume.longitude y).im = 0 ∧ (figureEightVolume.longitude y).re ≤ -1 := by
  rw [longitude_eq_ofReal hy, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, FigureEightLongitude.le_neg_one
    (L := fun t => cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    (fun _ => rfl) hy⟩

/-- For `0 < |y| < π/3` the eigenvalue is smaller than `-1`: the longitude is not a rotation. -/
theorem longitude_re_lt {y : ℝ} (h0 : y ≠ 0) (hy : |y| < π / 3) :
    (figureEightVolume.longitude y).re < -1 := by
  rw [longitude_eq_ofReal hy.le, Complex.ofReal_re]
  exact FigureEightLongitude.lt_neg_one
    (L := fun t => cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    (fun _ => rfl) h0 hy

/-- For `π/3 ≤ y ≤ 2π/3` the eigenvalue has modulus `1`: the longitude is a rotation. -/
theorem norm_longitude_eq_one {y : ℝ} (h1 : π / 3 ≤ y) (h2 : y ≤ 2 * π / 3) :
    ‖figureEightVolume.longitude y‖ = 1 :=
  FigureEightLongitude.norm_eq_one (fun _ => rfl) h1 h2

/-- The eigenvalue `l` satisfies `l + l⁻¹ = 2 cos 4y - 2 cos 2y - 2`, for every real `y`. -/
theorem longitude_add_inv (y : ℝ) :
    figureEightVolume.longitude y + (figureEightVolume.longitude y)⁻¹ =
      2 * ((cos (4 * y) - cos (2 * y) - 1 : ℝ) : ℂ) :=
  FigureEightLongitude.complex_add_inv (fun _ => rfl) y

/-- The pair `(l, m)` of the eigenvalue `l` of the longitude and the eigenvalue `m = exp (iy)` of
the meridian lies on the A-polynomial curve of the figure-eight knot,
`-2 + m⁴ + m⁻⁴ - m² - m⁻² - l - l⁻¹ = 0`, for every real `y`. -/
theorem aPolynomial_longitude (y : ℝ) :
    (-2 : ℂ) + Complex.exp (y * Complex.I) ^ 4 + (Complex.exp (y * Complex.I))⁻¹ ^ 4 -
        Complex.exp (y * Complex.I) ^ 2 - (Complex.exp (y * Complex.I))⁻¹ ^ 2 -
        figureEightVolume.longitude y - (figureEightVolume.longitude y)⁻¹ = 0 := by
  have hC : figureEightVolume.longitude y + (figureEightVolume.longitude y)⁻¹ =
      2 * (Complex.cos (4 * y) - Complex.cos (2 * y) - 1) := by
    rw [longitude_add_inv]
    push_cast
    ring
  have h4 : Complex.exp (y * Complex.I) ^ 4 + (Complex.exp (y * Complex.I))⁻¹ ^ 4 =
      2 * Complex.cos (4 * y) := by
    rw [Complex.two_cos, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2 <;> push_cast <;> ring
  have h2 : Complex.exp (y * Complex.I) ^ 2 + (Complex.exp (y * Complex.I))⁻¹ ^ 2 =
      2 * Complex.cos (2 * y) := by
    rw [Complex.two_cos, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2 <;> push_cast <;> ring
  linear_combination h4 - h2 - hC

/-- The pair `(l, m)` is a zero of every A-polynomial of the figure-eight knot in the 3-sphere, in
the sense of `Knot.IsAPolynomial`, for every real `y`. -/
theorem aeval_longitude_eq_zero {A : MvPolynomial (Fin 2) ℤ}
    (hA : Knot.IsAPolynomial Knot.figureEight.toSphere A) (y : ℝ) :
    MvPolynomial.aeval ![figureEightVolume.longitude y, Complex.exp (y * Complex.I)] A = 0 := by
  have h := Knot.FigureEightCurvePath.aeval_poly_path y
  rcases Knot.isAPolynomial_figureEight_toSphere.eq_or_eq_neg hA with rfl | rfl
  · exact h
  · rw [map_neg, h, neg_zero]

/-- The modulus of the eigenvalue is at least `1`, for every real `y`. -/
theorem one_le_norm_longitude (y : ℝ) : 1 ≤ ‖figureEightVolume.longitude y‖ :=
  FigureEightLongitude.one_le_norm (fun _ => rfl) y

/-- The geometric branch: of the two roots `l` of the equation over `m = exp (iy)` the eigenvalue
is the one of the larger modulus. -/
theorem norm_le_norm_longitude {y : ℝ} {l : ℂ}
    (hl : l + l⁻¹ = 2 * ((cos (4 * y) - cos (2 * y) - 1 : ℝ) : ℂ)) (h0 : l ≠ 0) :
    ‖l‖ ≤ ‖figureEightVolume.longitude y‖ := by
  have h1 := one_le_norm_longitude y
  have hadd := longitude_add_inv y
  have hL : figureEightVolume.longitude y ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [← hadd] at hl
  generalize figureEightVolume.longitude y = L at *
  have hprod : (l - L) * (l * L - 1) = 0 := by
    field_simp at hl
    linear_combination hl
  rcases mul_eq_zero.1 hprod with h | h
  · rw [sub_eq_zero.1 h]
  · have hn : ‖l‖ * ‖L‖ = 1 := by
      rw [← norm_mul, sub_eq_zero.1 h, norm_one]
    nlinarith [norm_nonneg l]

/-! ### The volume as a function on the curve -/

/-- The volume is a function on the A-polynomial curve: if `exp (iy)` and `exp (iz)` are the same
eigenvalue of the meridian, then the volume at `y` is the volume at `z`. -/
theorem figureEightVolume_eq_of_exp_eq {y z : ℝ}
    (h : Complex.exp (y * Complex.I) = Complex.exp (z * Complex.I)) :
    figureEightVolume y = figureEightVolume z := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hyz : y = z + (2 * n : ℤ) * π := by
    have h' := congrArg Complex.im hn
    simp at h'
    push_cast
    linarith
  rw [hyz, figureEightVolume_add_int_mul_pi]

/-- The eigenvalues `m` and `-m` of the meridian belong to one structure: the volume has the
period `π`. -/
theorem figureEightVolume_add_pi (y : ℝ) : figureEightVolume (y + π) = figureEightVolume y := by
  simpa using figureEightVolume_add_int_mul_pi y 1

/-- At `y = 2π`, where the eigenvalues `(l, m) = (-1, 1)` are those of the complete structure, the
volume is that of the complete structure. -/
theorem figureEightVolume_two_pi : figureEightVolume (2 * π) = 6 * lobachevsky (π / 3) := by
  have h := figureEightVolume_add_int_mul_pi 0 2
  rw [zero_add, Int.cast_ofNat] at h
  rw [h]
  simp [figureEightVolume]

/-! ### The volume -/

/-- At the complete structure the volume is `6 Λ(π/3)`, the volume of two regular ideal
tetrahedra. -/
theorem figureEightVolume_zero : figureEightVolume 0 = 6 * lobachevsky (π / 3) := by
  simp [figureEightVolume]

/-- The volume at the complete structure is also `2 (Λ(7π/6) - Λ(5π/6))`. -/
theorem figureEightVolume_zero_eq :
    figureEightVolume 0 = 2 * (lobachevsky (7 * π / 6) - lobachevsky (5 * π / 6)) := by
  rw [figureEightVolume_zero, show 7 * π / 6 = π / 6 + π by ring,
    show 5 * π / 6 = -(π / 6) + π by ring, lobachevsky_add_pi, lobachevsky_add_pi, lobachevsky_neg,
    lobachevsky_pi_div_six]
  ring

/-- The volume at the complete structure lies between `2.02986` and `2.02992`. -/
theorem figureEightVolume_zero_bounds :
    2.02986 < figureEightVolume 0 ∧ figureEightVolume 0 < 2.02992 := by
  rw [figureEightVolume_zero]
  exact six_mul_lobachevsky_pi_div_three_bounds

/-- The volume is an even function of `y`: the eigenvalues `exp (iy)` and `exp (-iy)` of the
meridian give the same volume. -/
theorem figureEightVolume_neg (y : ℝ) : figureEightVolume (-y) = figureEightVolume y :=
  Hyperbolic.figureEightVolume_neg y

/-- For `0 ≤ y ≤ π/2` the volume is the integral of the source, from `0` to `y`. -/
theorem figureEightVolume_of_nonneg {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ π / 2) :
    figureEightVolume y =
      6 * lobachevsky (π / 3) - 2 * ∫ t in (0 : ℝ)..y, log ‖figureEightVolume.longitude t‖ := by
  rw [figureEightVolume_of_abs_le (by rwa [abs_of_nonneg hy]), abs_of_nonneg hy]

/-- Near a number `y` with `|y| < π/2` the volume is an integral that runs to `|y|`. -/
private theorem eventuallyEq {y : ℝ} (hy : |y| < π / 2) :
    figureEightVolume =ᶠ[nhds y] fun u =>
      6 * lobachevsky (π / 3) - 2 * ∫ t in (0 : ℝ)..|u|, log ‖figureEightVolume.longitude t‖ := by
  filter_upwards [Ioo_mem_nhds (neg_lt_of_abs_lt hy) (lt_of_abs_lt hy)] with u hu
  exact figureEightVolume_of_abs_le (abs_le.2 ⟨hu.1.le, hu.2.le⟩)

/-- For `0 < y < π/2` the volume is differentiable in `y`, with derivative `-2 log |l|`. -/
theorem hasDerivAt_figureEightVolume {y : ℝ} (hy : 0 < y) (hy' : y < π / 2) :
    HasDerivAt figureEightVolume (-(2 * log ‖figureEightVolume.longitude y‖)) y :=
  (FigureEightLongitude.hasDerivAt_sub_mul_integral_abs_log_norm_of_pos (fun _ => rfl) _ 2
    hy).congr_of_eventuallyEq (eventuallyEq (by rwa [abs_of_pos hy]))

/-- For `-π/2 < y < 0` the volume is differentiable in `y`, with derivative `2 log |l|`: the
derivative is an odd function of `y`. -/
theorem hasDerivAt_figureEightVolume_of_neg {y : ℝ} (hy : y < 0) (hy' : -(π / 2) < y) :
    HasDerivAt figureEightVolume (2 * log ‖figureEightVolume.longitude y‖) y :=
  (FigureEightLongitude.hasDerivAt_sub_mul_integral_abs_log_norm_of_neg (fun _ => rfl) _ 2
    hy).congr_of_eventuallyEq (eventuallyEq (by rw [abs_of_neg hy]; linarith))

/-- At the complete structure the volume is differentiable and its derivative vanishes. -/
theorem hasDerivAt_figureEightVolume_zero : HasDerivAt figureEightVolume 0 0 :=
  (FigureEightLongitude.hasDerivAt_sub_mul_integral_abs_log_norm_zero (fun _ => rfl) _
    2).congr_of_eventuallyEq (eventuallyEq (by simpa using Real.pi_pos))

/-- At `y = π/6` the derivative of the volume is `-2 log (2 + √3)`. -/
theorem hasDerivAt_figureEightVolume_pi_div_six :
    HasDerivAt figureEightVolume (-(2 * log (2 + √3))) (π / 6) := by
  have h := hasDerivAt_figureEightVolume (y := π / 6) (by positivity) (by linarith [Real.pi_pos])
  rw [longitude_pi_div_six, Complex.norm_real, Real.norm_eq_abs] at h
  have h3 : |(-2 : ℝ) - √3| = 2 + √3 := by
    rw [abs_of_neg (by linarith [Real.sqrt_nonneg 3])]
    ring
  rwa [h3] at h

/-- At `y = -π/6` the derivative of the volume is `2 log (2 + √3)`. -/
theorem hasDerivAt_figureEightVolume_neg_pi_div_six :
    HasDerivAt figureEightVolume (2 * log (2 + √3)) (-(π / 6)) := by
  have h := hasDerivAt_figureEightVolume_of_neg (y := -(π / 6)) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  rw [FigureEightLongitude.complex_neg (Z := figureEightVolume.longitude) (fun _ => rfl),
    longitude_pi_div_six, Complex.norm_real, Real.norm_eq_abs] at h
  have h3 : |(-2 : ℝ) - √3| = 2 + √3 := by
    rw [abs_of_neg (by linarith [Real.sqrt_nonneg 3])]
    ring
  rwa [h3] at h

/-- The derivative of the volume in its classical form: for `0 < y ≤ π/3` it is
`-2 arcosh (1 + cos 2y - cos 4y)`, minus the length of the singular geodesic of the cone
structure of cone angle `2y`. -/
theorem hasDerivAt_figureEightVolume_arcosh {y : ℝ} (h0 : 0 < y) (hy : y ≤ π / 3) :
    HasDerivAt figureEightVolume (-(2 * arcosh (1 + cos (2 * y) - cos (4 * y)))) y := by
  rw [← FigureEightLongitude.log_norm_eq_arcosh (Z := figureEightVolume.longitude)
    (fun _ => rfl) (by rwa [abs_of_pos h0])]
  exact hasDerivAt_figureEightVolume h0 (by linarith [Real.pi_pos])

/-- The volume decreases strictly on `[0, π/3]`, as the cone angle `2y` grows. -/
theorem figureEightVolume_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ π / 3) :
    figureEightVolume b < figureEightVolume a := by
  have hc := FigureEightLongitude.continuous_log_norm (Z := figureEightVolume.longitude)
    fun _ => rfl
  have hpos := FigureEightLongitude.integral_log_norm_pos (Z := figureEightVolume.longitude)
    (fun _ => rfl) ha hab hb
  have hadd := integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) a b)
  have hpi := Real.pi_pos
  rw [figureEightVolume_of_nonneg ha (by linarith),
    figureEightVolume_of_nonneg (ha.trans hab.le) (by linarith)]
  linarith

/-- Every structure with `0 < |y| ≤ π/3` has less volume than the complete structure. -/
theorem figureEightVolume_lt_zero {y : ℝ} (h0 : y ≠ 0) (hy : |y| ≤ π / 3) :
    figureEightVolume y < 6 * lobachevsky (π / 3) := by
  have h : figureEightVolume |y| < figureEightVolume 0 :=
    figureEightVolume_lt le_rfl (abs_pos.2 h0) hy
  rw [figureEightVolume_zero] at h
  rcases abs_choice y with h' | h'
  · rwa [h'] at h
  · rwa [h', figureEightVolume_neg] at h

/-- The volume function is not constant. -/
theorem figureEightVolume_pi_div_six_ne : figureEightVolume (π / 6) ≠ figureEightVolume 0 := by
  have hpi := Real.pi_pos
  exact (figureEightVolume_lt le_rfl (by positivity) (by linarith)).ne

/-- The volume vanishes on `[π/3, 2π/3]`, where the longitude is a rotation. -/
theorem figureEightVolume_eq_zero_of_mem {y : ℝ} (h1 : π / 3 ≤ y) (h2 : y ≤ 2 * π / 3) :
    figureEightVolume y = 0 := by
  have hpi := Real.pi_pos
  rcases le_total y (π / 2) with h | h
  · exact figureEightVolume_eq_zero_of_le h1 h
  · rw [← figureEightVolume_neg, ← figureEightVolume_add_pi]
    exact figureEightVolume_eq_zero_of_le (by linarith) (by linarith)

/-! ### The closed form -/

/-- For `0 ≤ y ≤ π/3` the modulus of the eigenvalue of the longitude is
`sin (θ + y) / sin (θ - y)`, where `θ = arccos (cos 2y - 1/2) / 2`. -/
theorem norm_longitude_eq_sin_div_sin {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π / 3) :
    ‖figureEightVolume.longitude y‖ = sin (arccos (cos (2 * y) - 1 / 2) / 2 + y) /
      sin (arccos (cos (2 * y) - 1 / 2) / 2 - y) :=
  FigureEightLongitude.norm_eq_sin_div_sin (fun _ => rfl) h0 hy

/-- The volume in closed form: for every real `y` it is `2 (Λ(θ + y) + Λ(θ - y))`, where
`θ = arccos (cos 2y - 1/2) / 2`.  This is the function that describes the growth of the coloured
Jones polynomials of the figure-eight knot in the source. -/
theorem figureEightVolume_eq_lobachevsky (y : ℝ) :
    figureEightVolume y = 2 * (lobachevsky (arccos (cos (2 * y) - 1 / 2) / 2 + y) +
      lobachevsky (arccos (cos (2 * y) - 1 / 2) / 2 - y)) :=
  figureEightVolume_eq_two_mul_lobachevsky y

/-- At `y = π/6` the volume is `2 (Λ(5π/12) + Λ(π/12))`. -/
theorem figureEightVolume_pi_div_six :
    figureEightVolume (π / 6) = 2 * (lobachevsky (5 * π / 12) + lobachevsky (π / 12)) := by
  rw [figureEightVolume_eq_lobachevsky, show 2 * (π / 6) = π / 3 by ring, Real.cos_pi_div_three, sub_self, Real.arccos_zero,
    show π / 2 / 2 + π / 6 = 5 * π / 12 by ring, show π / 2 / 2 - π / 6 = π / 12 by ring]

/-- At `y = π/3`, the cone angle `2π/3` at which the structures degenerate to a Euclidean one,
the volume vanishes: twice the integral of `log |l|` over `[0, π/3]` is `6 Λ(π/3)`. -/
theorem figureEightVolume_pi_div_three : figureEightVolume (π / 3) = 0 :=
  figureEightVolume_eq_zero_of_mem le_rfl (by linarith [Real.pi_pos])

/-- The volume is positive for `|y| < π/3`. -/
theorem figureEightVolume_pos {y : ℝ} (hy : |y| < π / 3) : 0 < figureEightVolume y := by
  have h := figureEightVolume_lt (abs_nonneg y) hy le_rfl
  rw [figureEightVolume_pi_div_three] at h
  rcases abs_choice y with h' | h'
  · rwa [h'] at h
  · rwa [h', figureEightVolume_neg] at h

/-! ### The function of the source in the parameter `a` -/

/-- With `a = 1 + y/π`, so that `m = exp (iy) = -exp (iπa)`, and `θ(a) = arccos (cos 2πa - 1/2)`,
the volume is twice `Λ(aπ + θ(a)/2) - Λ(aπ - θ(a)/2)`, for every real `a`. -/
theorem figureEightVolume_eq_two_mul_growth (a : ℝ) :
    figureEightVolume (π * (a - 1)) =
      2 * (lobachevsky (a * π + arccos (cos (2 * π * a) - 1 / 2) / 2) -
        lobachevsky (a * π - arccos (cos (2 * π * a) - 1 / 2) / 2)) := by
  rw [figureEightVolume_eq_lobachevsky,
    show 2 * (π * (a - 1)) = 2 * π * a - 2 * π by ring, Real.cos_sub_two_pi,
    show a * π + arccos (cos (2 * π * a) - 1 / 2) / 2 =
      arccos (cos (2 * π * a) - 1 / 2) / 2 + π * (a - 1) + π by ring, lobachevsky_add_pi,
    show a * π - arccos (cos (2 * π * a) - 1 / 2) / 2 =
      -(arccos (cos (2 * π * a) - 1 / 2) / 2 - π * (a - 1)) + π by ring, lobachevsky_add_pi,
    lobachevsky_neg, sub_neg_eq_add]

/-- The derivative of the volume near the complete structure, on both sides of it:
`-2 arsinh (sin y √((6 - 8 s) (2 + s (6 - 8 s))))` with `s = sin² y`. -/
theorem hasDerivAt_figureEightVolume_arsinh {y : ℝ} (hy : |y| ≤ π / 3) :
    HasDerivAt figureEightVolume (-(2 * arsinh (sin y *
      √((6 - 8 * sin y ^ 2) * (2 + sin y ^ 2 * (6 - 8 * sin y ^ 2)))))) y := by
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ π / 3 →
      log ‖figureEightVolume.longitude x‖ = arsinh (sin x *
        √((6 - 8 * sin x ^ 2) * (2 + sin x ^ 2 * (6 - 8 * sin x ^ 2)))) := by
    intro x h0 h1
    have hpi := Real.pi_pos
    have hs : 0 ≤ sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have hs3 : sin x ≤ √3 / 2 := by
      rw [← Real.sin_pi_div_three]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
    have hsq : sin x ^ 2 ≤ 3 / 4 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    have hc : 1 + cos (2 * x) - cos (4 * x) = 1 + sin x ^ 2 * (6 - 8 * sin x ^ 2) := by
      rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul (2 * x), Real.cos_two_mul x,
        Real.cos_sq' x]
      ring
    have h1le : 1 ≤ 1 + cos (2 * x) - cos (4 * x) := by
      rw [hc]
      nlinarith [sq_nonneg (sin x)]
    rw [FigureEightLongitude.log_norm_eq_arcosh (Z := figureEightVolume.longitude)
      (fun _ => rfl) (by rwa [abs_of_nonneg h0]), ← Real.arsinh_sinh (arcosh _),
      Real.sinh_arcosh h1le]
    congr 1
    rw [hc, show (1 + sin x ^ 2 * (6 - 8 * sin x ^ 2)) ^ 2 - 1 = sin x ^ 2 *
      ((6 - 8 * sin x ^ 2) * (2 + sin x ^ 2 * (6 - 8 * sin x ^ 2))) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  rcases lt_trichotomy y 0 with hlt | heq | hgt
  · have h := hasDerivAt_figureEightVolume_of_neg hlt (by linarith [Real.pi_pos])
    have hk := key (-y) (by linarith) (by linarith)
    rw [FigureEightLongitude.complex_neg (Z := figureEightVolume.longitude) (fun _ => rfl),
      Real.sin_neg, neg_sq, neg_mul, Real.arsinh_neg] at hk
    rwa [hk, mul_neg] at h
  · subst heq
    simpa using hasDerivAt_figureEightVolume_zero
  · have h := hasDerivAt_figureEightVolume hgt (by linarith [Real.pi_pos])
    rwa [key y hgt.le hy2] at h

/-- The derivative of the volume at `y` is `-4√3 y` to first order at the complete structure: the
leading term of the source's expansion `dV/dy = -2√3 y + …` of half the volume. -/
theorem hasDerivAt_deriv_figureEightVolume_zero :
    HasDerivAt (deriv figureEightVolume) (-(4 * √3)) 0 := by
  have hpi := Real.pi_pos
  have hev : deriv figureEightVolume =ᶠ[nhds 0] fun y => -(2 * arsinh (sin y *
      √((6 - 8 * sin y ^ 2) * (2 + sin y ^ 2 * (6 - 8 * sin y ^ 2))))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < π / 3 by positivity)] with y hy
    rw [Real.ball_eq_Ioo, Set.mem_Ioo] at hy
    exact (hasDerivAt_figureEightVolume_arsinh
      (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hroot : √((6 - 8 * sin 0 ^ 2) * (2 + sin 0 ^ 2 * (6 - 8 * sin 0 ^ 2))) = 2 * √3 := by
    rw [show ((6 - 8 * sin 0 ^ 2) * (2 + sin 0 ^ 2 * (6 - 8 * sin 0 ^ 2))) = 2 ^ 2 * 3 by
      rw [Real.sin_zero]; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hd : DifferentiableAt ℝ
      (fun y => √((6 - 8 * sin y ^ 2) * (2 + sin y ^ 2 * (6 - 8 * sin y ^ 2)))) 0 :=
    DifferentiableAt.sqrt (by fun_prop) (by rw [Real.sin_zero]; norm_num)
  have h := (((Real.hasDerivAt_sin 0).mul hd.hasDerivAt).arsinh.const_mul 2).neg
  refine h.congr_deriv ?_
  rw [hroot, Pi.mul_apply, Real.sin_zero, Real.cos_zero]
  norm_num
  ring

end FigureEightVolumeSanity

end Hyperbolic
