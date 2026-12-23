import Canon.DerivedGeometry.PolynomialTheory
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.ModuleComplexes

/-!
# The variables of a polynomial algebra, in connective complexes

The module on the variables of a polynomial algebra maps to the algebra, and so its complex to
the underlying complex of the algebra object of that algebra.

## Main definitions

* `DerivedGeometry.polynomialObject R`: a polynomial algebra as a commutative algebra object;
* `DerivedGeometry.variablesMap R`: the inclusion of the variables;
* `DerivedGeometry.variablesEdge R`: its edge of connective complexes.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] (R : PolynomialAlgebraCat k)

/-- A polynomial algebra, as a commutative algebra object of connective complexes. -/
noncomputable def polynomialObject :
    (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌ :=
  (toAlgebraObjects k).app (op ⦋0⦌) (nerveEquiv.symm (CommAlgCat.of k R.Ring))

/-- The free module on the variables. -/
noncomputable def variablesModule : ModuleCat.{u} k :=
  ModuleCat.of k (Fin R.arity → k)

/-- The linear map from the module on the variables to the algebra. -/
noncomputable def variablesMap :
    variablesModule R ⟶ ModuleCat.of k R.Ring :=
  ModuleCat.ofHom ((Pi.basisFun k (Fin R.arity)).constr k
    fun i => (MvPolynomial.X i : R.Ring))

/-- The inclusion of the variables takes a unit vector to its variable. -/
theorem variablesMap_basisFun (i : Fin R.arity) :
    (variablesMap R).hom (Pi.basisFun k (Fin R.arity) i) = (MvPolynomial.X i : R.Ring) :=
  (Pi.basisFun k (Fin R.arity)).constr_basis k _ i

/-- The underlying complex of a polynomial algebra is the complex of its module. -/
theorem forget_polynomialObject :
    (commutativeAlgebraForget (connectiveVectProj k)).app (op ⦋0⦌) (polynomialObject R) =
      (moduleComplexes k).app (op ⦋0⦌)
        (nerveEquiv.symm (ModuleCat.of k R.Ring)) := by
  refine Eq.trans ?_ (congrArg ((moduleComplexes k).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl : (nerveMap (algebraToModule k)).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k R.Ring)) = _))
  exact congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (CommAlgCat.of k R.Ring)))
    (toAlgebraObjects_forget k)

/-- The inclusion of the variables, as an edge to the underlying complex of the algebra. -/
noncomputable def variablesEdge :
    SSet.Edge ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm (variablesModule R)))
      ((commutativeAlgebraForget (connectiveVectProj k)).app (op ⦋0⦌) (polynomialObject R)) :=
  ((nerve.edgeMk (variablesMap R)).map (moduleComplexes k)).ofEq rfl
    (forget_polynomialObject R).symm

end DerivedGeometry
