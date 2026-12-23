/-
Tests for the degree of a cobordism.
-/
import Canon.BarNatan.CobordismDegree
import Canon.BarNatan.Cobordism.Sanity
import Canon.Lemmas.BarNatan.DegreeEuler

/-!
# Tests for the degree of a cobordism

The degree is the sum over the components of the Euler characteristic of the component minus
half the number of its vertical lines, the number by which the composition of cobordisms is
computed.  The number of boundary points is even, so nothing is lost in the half.  The degree is
additive under composition, and a product cobordism has degree `0`.  A saddle has degree `-1`, a
disk bounded by a loop has degree `1`, a pair of pants has degree `-1`, a sphere has degree `2`
and a torus has degree `0`; a closed component of genus `g` adds `2 - 2 * g` to the degree.
The Euler characteristic of a disk is `1`, of an annulus `0`, of a pair of pants `-1`, of the
disk of a saddle `1`, of a sphere `2`, of a torus `0` and of the surface of genus one with two
boundary circles `-2`.
-/

namespace BarNatan

namespace CobordismDegreeSanity

open CobordismSanity

variable {k : ℕ} {O O' O'' : Smoothing k}

/-! ### The half of the number of boundary points -/

/-- The number of boundary points of a smoothing is even: the arcs pair them. -/
theorem even_of_smoothing (O : Smoothing k) : Even k :=
  O.even

/-- Twice the degree is twice the Euler characteristic minus the number of boundary points:
nothing is lost in the half. -/
theorem two_mul_deg (C : Cobordism O O') : 2 * C.deg = 2 * C.eulerChar - k := by
  obtain ⟨m, hm⟩ := O.even
  have h : 2 * ((k / 2 : ℕ) : ℤ) = k := by
    have h' : 2 * (k / 2) = k := by omega
    exact_mod_cast h'
  unfold Cobordism.deg
  rw [mul_sub, h]

/-! ### The link with the weights of the components -/

/-- The degree is the sum over the components that meet the boundary of the Euler
characteristic of the component minus half the number of its vertical lines, together with
`2 - 2 * g` for each closed component of genus `g`. -/
theorem deg_eq_degree (C : Cobordism O O') : C.deg = C.degree :=
  C.degree_eq_sub.symm

/-- The degree is the number of the same name of the tests of the cobordisms. -/
theorem deg_eq_sanity_degree (C : Cobordism O O') : C.deg = degree C :=
  deg_eq_degree C

/-! ### Additivity -/

/-- The degree is additive under the composition of cobordisms. -/
theorem deg_comp (C : Cobordism O O') (C' : Cobordism O' O'') :
    (C.comp C').deg = C.deg + C'.deg := by
  rw [deg_eq_degree, deg_eq_degree, deg_eq_degree]
  exact Cobordism.degree_comp C C'

/-- A product cobordism has degree `0`. -/
theorem deg_id (O : Smoothing k) : (Cobordism.id O).deg = 0 := by
  rw [deg_eq_degree]
  exact Cobordism.degree_id O

/-- The Euler characteristic of a composite: the circles along which the two surfaces are glued
have Euler characteristic zero, and the arcs of the middle smoothing, one for each two boundary
points, are counted twice. -/
theorem eulerChar_comp (C : Cobordism O O') (C' : Cobordism O' O'') :
    (C.comp C').eulerChar = C.eulerChar + C'.eulerChar - (k / 2 : ℕ) := by
  have h := deg_comp C C'
  unfold Cobordism.deg at h
  omega

/-- The Euler characteristic of a product cobordism is the number of its curtains, half the
number of the boundary points: a curtain is a disk, and a cylinder over a loop has Euler
characteristic zero. -/
theorem eulerChar_id (O : Smoothing k) : (Cobordism.id O).eulerChar = (k / 2 : ℕ) := by
  have h := deg_id O
  unfold Cobordism.deg at h
  omega

/-! ### Values -/

/-- The degrees of a saddle, of a disk, of a pair of pants, of a sphere and of a torus. -/
theorem deg_values : saddle.deg = -1 ∧ cap.deg = 1 ∧ cup.deg = 1 ∧
    (whole (loops 2) (loops 1)).deg = -1 ∧ (cup.comp cap).deg = 2 ∧
    ((whole (loops 0) (loops 2)).comp (whole (loops 2) (loops 0))).deg = 0 ∧
    handle.deg = -2 := by
  decide

/-- The Euler characteristics of the disk of a saddle, of a disk bounded by a loop, of an
annulus, of a pair of pants, of a sphere, of a torus and of the surface of genus one with two
boundary circles. -/
theorem eulerChar_values : saddle.eulerChar = 1 ∧ cap.eulerChar = 1 ∧
    (whole (loops 1) (loops 1)).eulerChar = 0 ∧ (whole (loops 2) (loops 1)).eulerChar = -1 ∧
    (cup.comp cap).eulerChar = 2 ∧
    ((whole (loops 0) (loops 2)).comp (whole (loops 2) (loops 0))).eulerChar = 0 ∧
    handle.eulerChar = -2 := by
  decide

/-- The degree of a saddle is not its Euler characteristic: half the number of boundary points
is taken off. -/
theorem saddle_deg_ne_eulerChar : saddle.deg ≠ saddle.eulerChar := by
  decide

end CobordismDegreeSanity

end BarNatan
