/-
The complex of Khovanov and Rozansky of a tangle or link.
-/
import Canon.KhovanovRozansky.Complex
import Canon.Tangle.Presents
import Canon.Tangle.Isotopy
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# The complex `C(L)` of a tangle or link

Khovanov and Rozansky attach the complex of factorizations `C(D)` to a marked oriented diagram
`D`.  Seen over the polynomial ring in the end points, it is an object of the homotopy category
`K_w` of complexes over the homotopy category of graded factorizations of the potential
`w = ∑ ± xₑⁿ⁺¹` of the end points.  For a tangle or link `L` the source writes `C(L)` for the
object `C(D)` of a diagram `D` of `L`, an object of `K_w` given up to isomorphism.

## Main definitions

* `KhovanovRozansky.IsComplexOfTangle`: the objects of `K_w` that are `C(L)`, that is, isomorphic
  to the complex of a marked oriented diagram of `L`.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

/-- The object `X` of `K_w` is the complex `C(L)` of the oriented tangle `L` (a link when `L` has
no end points): there is a marked oriented diagram `D` of `L`, that is, a diagram of a tangle
isotopic to `L` with fixed end points, with any marks, whose strands start at the end points where
`ε` is true, such that `X` is isomorphic to the complex `C(D)` of Khovanov and Rozansky.  Here
`K_w` is the homotopy category of complexes over the homotopy category of graded factorizations
of the potential `w = ∑ ± xₑⁿ⁺¹` over the polynomial ring in the end points of the diagram, the
sign of an end point being `-` where a strand starts and `+` where a strand ends; so `w` is fixed
by `n` and by the directions `ε` of `L` at its end points.

See more: standard textbooks
See more: khovanov-rozansky-matrix-factorizations-i p.83
Convention: the object `X` ranges over the homotopy category of all complexes of graded factorizations of any rank, of which the source's `K_w` (bounded complexes over `hmf_w`) is a full subcategory; `n = 0` is allowed, the source taking `n ≥ 1`; no diagram is chosen, `C(L)` being the property of `X` to be isomorphic to `C(D)` for some marked diagram `D` of `L`; `L` is a tangle in a box with its end points on the bottom and top faces, a link being a tangle without end points, and its diagrams are the oriented codes with `a` bottom and `b` top end points of the tangles isotopic to `L` with fixed end points; marks, crossing signs and tensor factors as in `KhovanovRozansky.complex`.
-/
def IsComplexOfTangle (n : ℕ) {k l a b : ℕ} (L : TangleB k l) (ε : Fin a ⊕ Fin b → Bool)
    (X : HomotopyCategory (hmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε))
      (ComplexShape.up ℤ)) : Prop :=
  ∃ (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (hε : ∀ p : Fin a ⊕ Fin b,
      o.out (Sum.inr p : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)) = ε p),
    (∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T) ∧
      Nonempty (X ≅ (HomotopyCategory.quotient _ _).obj (complex n D o m ε hε))

end KhovanovRozansky
