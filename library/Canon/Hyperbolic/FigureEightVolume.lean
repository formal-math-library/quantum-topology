/-
The volume function of the figure-eight knot on its A-polynomial curve.
-/
import Canon.Hyperbolic.Lobachevsky
import Mathlib.Analysis.RCLike.Sqrt

/-!
# The volume of the deformed hyperbolic structures of the figure-eight knot

The hyperbolic structure of the complement of the figure-eight knot deforms to structures in which
the meridian has the eigenvalue `m = exp (iy)`.  The eigenvalue `l` of the longitude is then a root
of the A-polynomial `A(l, m) = -2 + m⁴ + m⁻⁴ - m² - m⁻² - l - l⁻¹` of the knot, and the volume of
the structure is obtained by integrating `-2 log |l|` along the curve `A = 0`, starting from the
complete structure at `y = 0`, whose volume is `6 Λ(π/3)`.

The volume is a function on the curve: it depends on `m`, and not on the choice of `y`.  The
eigenvalues `m`, `m⁻¹`, `-m` and `-m⁻¹` belong to the same structure, whose holonomy is a
representation in `PSL(2, ℂ)`, so the volume is an even function of `y` with period `π`.

## Main definitions

* `Hyperbolic.figureEightVolume.longitude`: the eigenvalue `l` on the geometric branch of the
  curve, a complex number.
* `Hyperbolic.figureEightVolume`: the volume as a function of `y`.
-/

namespace Hyperbolic

/-- The eigenvalue `l` of the longitude of the figure-eight knot over the eigenvalue `m = exp (iy)`
of the meridian, on the geometric branch of the A-polynomial curve: the root
`l = c - √(c² - 1)`, where `c = cos 4y - cos 2y - 1`, of the equation `l + l⁻¹ = 2c`, which is
`A(l, exp (iy)) = 0` for `A(l, m) = -2 + m⁴ + m⁻⁴ - m² - m⁻² - l - l⁻¹`.  The square root is the
principal square root of a complex number, so that `l` is a negative real number when `c ≤ -1`,
and a complex number of modulus `1` when `c² < 1`. -/
noncomputable def figureEightVolume.longitude (y : ℝ) : ℂ :=
  ((Real.cos (4 * y) - Real.cos (2 * y) - 1 : ℝ) : ℂ) -
    Complex.sqrt (((Real.cos (4 * y) - Real.cos (2 * y) - 1) ^ 2 - 1 : ℝ) : ℂ)

/-- The volume `Vol(m)` of the hyperbolic structure on the complement of the figure-eight knot
whose meridian has the eigenvalue `m = exp (iy)`, for a real number `y`: the volume `6 Λ(π/3)` of
the complete structure minus twice the integral of `log |l|` from `0` to the distance of `y` from
the nearest multiple of `π`, where `l` is the eigenvalue of the longitude on the geometric branch
of the A-polynomial curve.  For `|y| ≤ π/2` that distance is `|y|`.  The value is an even function
of `y` with period `π`, so that it depends only on the eigenvalue `m`.  Where the distance is
`π/3` or more there is no hyperbolic structure and the value is `0`.

See more: gukov-a-polynomial p.43
See more: gukov-a-polynomial p.44
See more: gukov-a-polynomial p.42
Convention: Vol(m) of (5.25) at m = exp(iy), y real, equal to 2V(1 + y/π) for V of (5.16); the integral runs to the distance d of y from πℤ, as ±m and ±1/m give one structure; Vol(4₁) is written 6Λ(π/3); l is the root c - √(c² - 1), principal complex root; for d ≥ π/3 there is no structure and the value is 0. -/
noncomputable def figureEightVolume (y : ℝ) : ℝ :=
  6 * lobachevsky (Real.pi / 3) -
    2 * ∫ t in (0 : ℝ)..|y - round (y / Real.pi) * Real.pi|,
      Real.log ‖figureEightVolume.longitude t‖

end Hyperbolic
