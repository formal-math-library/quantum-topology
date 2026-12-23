import Canon.KhovanovRozansky.Complex

/-!
# The potential of an oriented tangle diagram

The complex of factorizations of an oriented tangle diagram `D` is a complex of graded
factorizations of the potential `w = ∑ ± xᵢⁿ⁺¹`, the sum over the end points of `D`, with signs
given by the orientation of `D` near its end points.

## Main definitions

* `KhovanovRozansky.potential`: the potential `w` of an oriented tangle diagram.
-/

namespace KhovanovRozansky

/-- The potential `w = ∑ s(i) xᵢⁿ⁺¹` of an oriented tangle diagram, a polynomial with rational
coefficients in the end points of the diagram: the sum runs over the end points `i`, and the sign
`s(i)` is `1` if the strand is directed outward at `i`, that is, ends there, and `-1` if it is
directed inward, that is, starts there.

See more: khovanov-rozansky-matrix-factorizations-i p.83
See more: khovanov-rozansky-matrix-factorizations-i p.48
-/
noncomputable def potential {a b : ℕ} (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) :
    MvPolynomial (Fin a ⊕ Fin b) ℚ :=
  boundaryPotential n fun p => o.out (Sum.inr p)

end KhovanovRozansky
