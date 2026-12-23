/-
Odd and even Khovanov homology with coefficients in the field with two elements: statement.
-/
import Canon.Khovanov.Homology
import Canon.Khovanov.Odd.SignAssignment

/-!
# Odd and even Khovanov homology agree modulo two

The odd and the even Khovanov complexes of a diagram, reduced modulo two, have isomorphic
homology in every bidegree.
-/

namespace OddKhovanov

/-- **Odd and even Khovanov homology coincide over `𝔽₂`.**  Let `(D, o)` be an oriented link
diagram and `a` arrows at its crossings.  There are signs on the edges for which every square
face anticommutes, and for any such signs the homology of the odd complex with coefficients in
`ℤ/2` and the Khovanov homology with coefficients in `ℤ/2` are isomorphic vector spaces in every
bidegree.

Catalogue: qt-thm-w-odd-and-even-khovanov-homology-coincide-over-f-2

First proved or stated (we believe): Ozsváth, Rasmussen, Szabó (2013), Odd Khovanov homology.
See more: ors-odd-khovanov-homology p.7
Convention: a diagram is a planar code, and every diagram of a link has one; a complex tensored with ℤ/2 is written as the same complex over `ZMod 2`. -/
theorem nonempty_homology_zmodTwo_linearEquiv (D : Diagram.PD) (o : D.Orientation)
    (a : Arrows D) :
    (∃ ε, IsAnticommuting a ε) ∧
      ∀ ε, IsAnticommuting a ε → ∀ i j : ℤ,
        Nonempty (homology (ZMod 2) D o a ε i j ≃ₗ[ZMod 2]
          KhovanovB.homology (ZMod 2) D o i j) :=
  sorry

end OddKhovanov
