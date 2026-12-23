/-
The category `K_w` of complexes of graded factorizations.
-/
import Canon.KhovanovRozansky.Complex
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# The category `K_w`

The complexes of Khovanov and Rozansky of the diagrams of a tangle are objects of the homotopy
category of complexes over the homotopy category of graded factorizations, for the potential of the
end points.

## Main definitions

* `FurtherTheorems.TangleMovie.Kw`: the category `K_w`.
* `FurtherTheorems.TangleMovie.Kw.ofComplex`: a complex as an object of `K_w`.
-/

noncomputable section

open CategoryTheory MatrixFactorization KhovanovRozansky

namespace FurtherTheorems.TangleMovie

variable {a b : ℕ}

/-- The category `K_w` for the potential `w` of the oriented end points `ε`: the homotopy category
of complexes over the homotopy category of graded factorizations of `w`.

See more: khovanov-rozansky-matrix-factorizations-i p.81
See more: khovanov-rozansky-matrix-factorizations-i p.83
Convention: factorizations have any rank and complexes need not be bounded, as for `hmfAll`. -/
def Kw (n : ℕ) (ε : Fin a ⊕ Fin b → Bool) : Type 1 :=
  _root_.HomotopyCategory (hmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε)) (ComplexShape.up ℤ)
deriving Category, Preadditive

/-- A complex of factorizations as an object of `K_w`; a chain map gives its homotopy class. -/
def Kw.ofComplex (n : ℕ) (ε : Fin a ⊕ Fin b → Bool) :
    CochainComplex (hmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε)) ℤ ⥤ Kw n ε :=
  HomotopyCategory.quotient _ _

end FurtherTheorems.TangleMovie
