import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.NegatedSheaves
import Canon.LanglandsStatement.SquareRootGerbe

/-!
# Half-twisted D-modules

For a line on a prestack in groupoids the gerbe of its square roots has the automorphism `-1`,
which is the identity on the prestack.  It acts on every D-module on the gerbe.  The half-twisted
D-modules are those on which it acts by `-1`.

## Main definitions

* `LanglandsStatement.negLoops L`: the loops of dg points of the de Rham prestack of the gerbe
  given by `-1`.
* `LanglandsStatement.halfTwisted L`: the infinity-category of half-twisted D-modules, a full
  sub-infinity-category of the D-modules on the gerbe.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : ClassicalPrestack k} (L : StackLine X)

/-- The loops given by `-1`: over a point of the gerbe the edge of `-1`, constant on the animated
algebra and on the dg algebra that presents it. -/
def negLoops :
    Set ((Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋1⦌) :=
  {e | ∃ (P : (squareRootGerbe L).obj) (a : (animatedAlgebras k) _⦋0⦌) (R : (DGAlgebra k) _⦋0⦌),
    e.1.1.1 = (ComposableArrows.mk₁ ((gerbeNeg L).hom.app P), (animatedAlgebras k).σ 0 a) ∧
    e.1.2 = (DGAlgebra k).σ 0 R}

/-- The infinity-category of D-modules on a prestack in groupoids half-twisted by a line: the
twisted D-modules for the gerbe of square roots of the line, that is, the D-modules on this gerbe on
which its automorphism `-1` acts by `-1`.  For the determinant line on the stack of bundles it is
the automorphic category.

See more: glc-i-construction-functor p.9
Convention: for a line on any prestack, where 1.1.4 takes the determinant line on Bun_G; D-modules are quasi-coherent sheaves on the de Rham prestack, for k containing ℚ; that the involution -1 acts by -1 is asked at every dg point, as a homotopy to negation of modules over the algebra of the point. -/
def halfTwisted : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}).Subcomplex :=
  Prestack.negatedSheaves (squareRootGerbe L).deRham (negLoops L)

end LanglandsStatement

end
