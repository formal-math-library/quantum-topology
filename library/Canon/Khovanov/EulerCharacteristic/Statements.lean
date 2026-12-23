/-
Khovanov homology categorifies the Jones polynomial: statement.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.EulerCharacteristic
import Canon.LinkPoly.Jones
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The graded Euler characteristic of Khovanov homology is the Jones polynomial

The Khovanov homology of an oriented link over a field is computed from a diagram of the link.  It
consists of finite-dimensional vector spaces `H^{i,j}`, finitely many of them nonzero, and the
alternating sum of their graded dimensions is the unnormalized Jones polynomial: `q + q⁻¹` times
the Jones polynomial of the link with `-q` put for `t ^ (1 / 2)`.  The empty link, for which the
sum is `1`, is the only one without a component.

A diagram of the oriented link `L` is an oriented code `(D, o)` with `D.IsDiagramOf o L`: the code
of a plane diagram of a link isotopic to `L`.
-/

open LaurentPolynomial

open scoped Manifold

namespace KhovanovB

/-- **Khovanov homology categorifies the Jones polynomial.**  Let `L` be an oriented link in `ℝ³`
with `n` components and let `F` be a field.  Then `L` has a diagram, and for all diagrams `(D, o)`
and `(D', o')` of `L`, with `H^{i,j}` the Khovanov homology groups of `(D, o)` over `F`, where `i`
is the homological degree and `j` the degree in `q`, and with `V` the Jones polynomial of
`(D', o')`:

1. Every `H^{i,j}` is a finite-dimensional vector space, and only finitely many of them are
   nonzero.
2. If `L` has at least one component, the graded Euler characteristic
   `∑ (-1) ^ i * q ^ j * dim H^{i,j}` equals `(q⁻¹ + q) * V` with `-q` put for `t ^ (1 / 2)` in
   `V`; and so does the Khovanov polynomial `∑ t ^ i * q ^ j * dim H^{i,j}` with `-1` put for `t`.
3. If `L` has no component, that is for the empty link, the graded Euler characteristic is `1`.

Catalogue: qt-thm-khovanov-homology-categorifies-the-jones-polynomial

First proved or stated (we believe): Khovanov (2000), A categorification of the Jones polynomial.
See more: bar-natan-khovanov-2002 p.5

Convention: links are in `ℝ³`, as in the source; the homology of `L`, over any field `F`, and its Jones polynomial are those of any of its diagrams; `eval₂` of the integer cast at the unit `-q` puts `-q` for `t ^ (1 / 2)`, and `eval₂` of the identity at `-1` puts `-1` for `t`. -/
theorem gradedEulerChar_eq_jones (F : Type*) [Field F] (n : ℕ)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L) ∧
      ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOf o L → D'.IsDiagramOf o' L →
        (∀ i j : ℤ, FiniteDimensional F (homology F D o i j)) ∧
          {p : ℤ × ℤ | Nontrivial (homology F D o p.1 p.2)}.Finite ∧
          (0 < n →
            gradedEulerChar F D o =
                (T (-1) + T 1) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit)
                  (LinkPoly.jones D' o') ∧
              eval₂ (RingHom.id ℤ[T;T⁻¹]) (-1) (khovanovPolynomial F D o) =
                (T (-1) + T 1) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit)
                  (LinkPoly.jones D' o')) ∧
          (n = 0 → gradedEulerChar F D o = 1) := sorry

end KhovanovB
