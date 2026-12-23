/-
Khovanov homology is an invariant of oriented links: statement.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.EulerCharacteristic
import Canon.LinkPoly.UnnormalizedJones

/-!
# Khovanov homology is a link invariant

The Khovanov homology groups `H^{i,j}` are computed from a diagram of an oriented link.  The
theorem of Khovanov says that two diagrams of the same oriented link give isomorphic groups in
every bidegree, so that the groups, their dimensions over a field and the Khovanov polynomial
`Kh`, which collects these dimensions, are invariants of the link; and `Kh` with `-1` put for
`t` is the unnormalized Jones polynomial of the link.

A diagram of the oriented link `L` is an oriented code `(D, o)` with `D.IsDiagramOf o L`: the code
of a plane diagram of a link isotopic to `L`.  The statement names the isotopy: the two diagrams
are diagrams of two links `L₁` and `L₂` with `L.IsotopicB L₁` and `L.IsotopicB L₂`.
-/

open LaurentPolynomial

open scoped Manifold

namespace KhovanovB

/-- **Khovanov homology is a link invariant.**  Let `L` be an oriented link in `ℝ³`, with any
number of components.  Then `L` has a diagram, and if `(D, o)` and `(D', o')` are any two diagrams
of `L`, that is, diagrams of oriented links `L₁` and `L₂` that are isotopic to `L`, then:

1. For all integers `i` and `j` the Khovanov homology groups `H^{i,j}` of the two diagrams, with
   coefficients in any commutative ring `R`, are isomorphic `R`-modules; over the integers they
   are isomorphic abelian groups.  Hence the isomorphism class of `H^{i,j}`, and over a field its
   dimension, depends only on the isotopy class of the oriented link, and is defined for every
   oriented link.
2. Over any field `F`, the Khovanov polynomials `Kh = ∑ t ^ i * q ^ j * dim H^{i,j}` of the two
   diagrams are equal: `Kh`, a polynomial in `t` and `q`, is an invariant of the link.
3. The Khovanov polynomial over `F` of the diagram `(D, o)`, with `-1` put for `t`, is the
   unnormalized Jones polynomial of the link, computed from the diagram `(D', o')`.

Catalogue: qt-thm-khovanov-homology-is-a-link-invariant

First proved or stated (we believe): Khovanov (2000), A categorification of the Jones polynomial.
See more: bar-natan-khovanov-2002 p.9

Convention: coefficients in any commutative ring (the integers: Khovanov's case; a field, for dimensions: Bar-Natan's); bidegrees are normalised as in Bar-Natan's cited paper; isotopic means joined by a smooth isotopy, for smooth links the same as ambient isotopy; `eval₂` at `-1` puts `-1` for `t`. -/
theorem nonempty_homology_linearEquiv_of_isDiagramOf (R : Type*) [CommRing R] (F : Type*)
    [Field F] (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L) ∧
      ∀ L₁ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L₁ → L.IsotopicB L₂ →
        ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
          D.IsDiagramOf o L₁ → D'.IsDiagramOf o' L₂ →
            (∀ i j : ℤ, Nonempty (homology R D o i j ≃ₗ[R] homology R D' o' i j)) ∧
              khovanovPolynomial F D o = khovanovPolynomial F D' o' ∧
              eval₂ (RingHom.id ℤ[T;T⁻¹]) (-1) (khovanovPolynomial F D o) =
                LinkPoly.unnormalizedJones D' o' :=
  sorry

end KhovanovB
