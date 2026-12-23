import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.VariablesEdge
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Maps out of polynomial algebras

A map `Y` from commutative algebra objects of connective complexes to presheaves of spaces on them
restricts to polynomial algebras: it gives a map to the functors from the opposite of polynomial
algebras to spaces, whose value at an object and a polynomial algebra `R` is the value of `Y` at
the object and the algebra object of `R`.  For a Yoneda embedding `Y` these are the spaces of maps
out of the polynomial algebra objects.

See more: Lurie, *Spectral algebraic geometry*, Proposition 25.1.2.2.

## Main definitions and results

* `DerivedGeometry.polynomialSources k`: polynomial algebras as opposite algebra objects;
* `DerivedGeometry.polynomialMaps Y`: the restriction of `Y` to polynomial algebras;
* `DerivedGeometry.polynomialMaps_evalAt`: its values.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed InfinityCat

namespace SSet

/-- The functor named by a value of a restricted map is the restriction of the functor named by
the value. -/
theorem homOfVertex_app_comp_pre {A B C X : SSet.{u}} (Y : C ⟶ (ihom B).obj X) (φ : A ⟶ B)
    (x : C _⦋0⦌) :
    homOfVertex ((Y ≫ (pre φ).app X).app (op ⦋0⦌) x) = φ ≫ homOfVertex (Y.app (op ⦋0⦌) x) :=
  homOfVertex_pre_app_vertex φ _

end SSet

namespace DerivedGeometry

variable (k : Type u) [Field k] [CharZero k]

/-- The algebra objects of polynomial algebras, in the opposite of the algebra objects. -/
noncomputable def polynomialSources : opIndex (PolynomialAlgebraCat k) ⟶
    (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}).op :=
  SSet.nerveReverseAlong
      (AsSmall.down ⋙ (AsSmall.up (C := PolynomialAlgebraCat k)).op) ≫
    SSet.opFunctor.map (polynomialIncl k ≫ toAlgebraObjects k)

variable {k}

/-- The source at a polynomial algebra is its algebra object. -/
theorem polynomialSources_opVertex (R : PolynomialAlgebraCat k) :
    SSet.opObjEquiv ((polynomialSources k).app (op ⦋0⦌) (opVertex R)) = polynomialObject R :=
  congrArg ((toAlgebraObjects k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- A map to presheaves on the algebra objects, restricted to polynomial algebras. -/
noncomputable def polynomialMaps
    (Y : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶
      SSet.presheaves.{u} (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})) :
    (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶
      (ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u} :=
  Y ≫ (pre (polynomialSources k)).app SSet.kanComplexNerve.{u}

/-- The value at a polynomial algebra is the value at its algebra object. -/
theorem polynomialMaps_evalAt
    (Y : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶
      SSet.presheaves.{u} (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}))
    (R : PolynomialAlgebraCat k) :
    polynomialMaps Y ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex R) =
      Y ≫ SSet.evalAt SSet.kanComplexNerve.{u}
        (SSet.opObjEquiv.symm (polynomialObject R)) :=
  ((Category.assoc Y _ _).trans
    (congrArg (Y ≫ ·) (SSet.pre_app_comp_evalAt (polynomialSources k)
      SSet.kanComplexNerve.{u} (opVertex R)))).trans
    (congrArg (fun a => Y ≫ SSet.evalAt SSet.kanComplexNerve.{u} a)
      ((SSet.opObjEquiv.symm_apply_apply _).symm.trans
        (congrArg SSet.opObjEquiv.symm (polynomialSources_opVertex R))))

/-- The functor of maps from the polynomial algebras to an object is the restricted presheaf. -/
theorem homOfVertex_polynomialMaps
    (Y : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶
      SSet.presheaves.{u} (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}))
    (x : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌) :
    SSet.homOfVertex ((polynomialMaps Y).app (op ⦋0⦌) x) =
      polynomialSources k ≫ SSet.homOfVertex (Y.app (op ⦋0⦌) x) :=
  SSet.homOfVertex_app_comp_pre Y (polynomialSources k) x

end DerivedGeometry
