import Canon.Hyperbolic.Basic
import Canon.Lemmas.Hyperbolic.HalfSpaceAux

/-!
# The Poincaré extension of Möbius transformations

A matrix `!![a, b; c, d]` of `SL(2, ℂ)` acts on the plane `ℂ` with a point at infinity by the
Möbius transformation `z ↦ (a z + b) / (c z + d)`. This file defines the extension
`Hyperbolic.poincareExtension` of this transformation to the upper half-space, by its formula.
That it is an action of `SL(2, ℂ)` by isometries of the hyperbolic distance is proved in
`Canon.Hyperbolic.UpperHalfSpace`.
-/

open ComplexConjugate

noncomputable section

namespace Hyperbolic

namespace UpperHalfSpace

/-- The point `(z, t)` of the upper half-space. -/
def mk (z : ℂ) (t : ℝ) (ht : 0 < t) : UpperHalfSpace :=
  ⟨(z, t), ht⟩

/-- The height of a point is positive. -/
theorem t_pos (p : UpperHalfSpace) : 0 < p.t :=
  p.2

/-- Two points with the same coordinates are equal. -/
theorem ext {p q : UpperHalfSpace} (hz : p.z = q.z) (ht : p.t = q.t) : p = q :=
  Subtype.ext (Prod.ext hz ht)

/-- The `ℂ`-coordinate of `mk z t ht`. -/
@[simp]
theorem mk_z (z : ℂ) (t : ℝ) (ht : 0 < t) : (mk z t ht).z = z :=
  rfl

/-- The height of `mk z t ht`. -/
@[simp]
theorem mk_t (z : ℂ) (t : ℝ) (ht : 0 < t) : (mk z t ht).t = t :=
  rfl

end UpperHalfSpace

/-- The Poincaré extension to the upper half-space of the Möbius transformation
`z ↦ (a z + b) / (c z + d)` of a matrix `!![a, b; c, d]` of `SL(2, ℂ)`: the point `(z, t)` is sent
to the point `(((a z + b) conj (c z + d) + a conj c t²) / N, t / N)` of the upper half-space,
where `N = |c z + d|² + |c|² t²`. In quaternion notation this is `q ↦ (a q + b) (c q + d)⁻¹` for
`q = z + t j`.

See more: purcell-hyperbolic-knot-theory p.49
Convention: an element of `PSL(2, ℂ)` is given by a matrix of `SL(2, ℂ)`, and the matrices `A` and `-A` have the same extension; the extension, for which we read no formula in the source, is given by its explicit formula. -/
def poincareExtension (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    UpperHalfSpace :=
  UpperHalfSpace.mk
    (((g 0 0 * p.z + g 0 1) * conj (g 1 0 * p.z + g 1 1) + g 0 0 * conj (g 1 0) * (p.t : ℂ) ^ 2) /
      ((Complex.normSq (g 1 0 * p.z + g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2 : ℝ) : ℂ))
    (p.t / (Complex.normSq (g 1 0 * p.z + g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2))
    (div_pos p.t_pos (HalfSpaceAux.den_pos (HalfSpaceAux.det_entries g) p.z p.t_pos))

end Hyperbolic
