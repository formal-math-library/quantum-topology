import Canon.Lemmas.ComplementaryLemmas.FactorizationSheaf.PointShift
import Canon.Lemmas.ComplementaryLemmas.FactorizationSheaf.Unit
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.InfinityCat.CoCartesianSectionsQuasicategory

/-!
# Tests of factorization algebras

* The unit is a connective factorization algebra, with the structure sheaf as its D-module on the
  Ran space.
* On the point, modules with one generator of degree `m` form a factorization algebra, which is
  connective exactly for `m ≥ 0`.
* At a union of disjoint sets of points the module is the tensor product of those at the sets.
* A factorization algebra gives a tuple of disjoint sets as many modules as there are sets.
-/

namespace ComplementaryLemmas.factorizationAlgebras

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- Factorization algebras form an infinity-category. -/
theorem quasicategory_factorizationAlgebras :
    Quasicategory (factorizationAlgebras X : SSet.{u + 1}) :=
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  quasicategory_coCartesianSections_point _ _

/-- There is a connective factorization algebra whose D-module on the Ran space is the structure
sheaf. -/
theorem exists_unit : ∃ A ∈ connectiveFactorizationAlgebras X,
    (toRan X).app _ A = Prestack.structureSheaf (Prestack.ranSpace X) :=
  ⟨unit X, unit_mem_connective X, toRan_unit X⟩

variable {X} (A : (factorizationAlgebras X : SSet.{u + 1}) _⦋0⦌)

/-- The module at the union of disjoint finite sets `T i` of points over `R` is the tensor product
over `R` of the modules at the `T i`. -/
theorem isTensorOf_union (R : (DGAlgebra k) _⦋0⦌) {n : ℕ}
    (T : Fin n → (finiteSubsets (Prestack.algebraPoints X)).obj (reducedAlgebra R))
    (hT : ∀ i j, i ≠ j → ∀ a ∈ (T i).1, ∀ b ∈ (T j).1,
      ClassicalLanglands.LiesOffGraphs (fun _ : PUnit.{1} => a.left) (𝟙 _) b.left)
    (U : (finiteSubsets (Prestack.algebraPoints X)).obj (reducedAlgebra R))
    (hU : U.1 = ⋃ i, (T i).1) :
    IsTensorOf (modProj R) (fun i => value A R (T i)) (value A R U) :=
  isTensorOf_value A R T hT U hU

end ComplementaryLemmas.factorizationAlgebras

namespace ComplementaryLemmas

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry InfinityCat

/-- On the point, the free modules on one generator of degree `m` form a factorization algebra, which
is connective exactly for `m ≥ 0`. -/
theorem exists_mem_connective_iff (m : ℤ) :
    ∃ A : (factorizationAlgebras (selfSpec ℚ) : SSet.{1}) _⦋0⦌,
      (∀ y, Prestack.valueTuple _ ((factorizationAlgebras.toCurve (selfSpec ℚ)).app _ A) y =
        Shifted.tuple m (algebraOf ((Prestack.dgPoints.algebra _).app _ y)) 1) ∧
      (A ∈ connectiveFactorizationAlgebras (selfSpec ℚ) ↔ 0 ≤ m) :=
  ⟨pointShift ℚ m, valueTuple_pointShift m, pointShift_mem_connective_iff⟩

/-- A factorization algebra gives a tuple of disjoint sets as many modules as there are sets. -/
theorem number_of_modules (X : Over (AlgebraicGeometry.Spec (CommRingCat.of ℚ)))
    (A : (factorizationAlgebras X : SSet.{1}) _⦋0⦌) :
    (homVertexEquiv _ _).symm A.1.1 ≫ moduleFamilyToNFin ℚ =
      (disjointPoints X).ι ≫ fst _ _ ≫ DisjointSubsets.toNFin X :=
  factorizationAlgebras.family_toNFin A

end ComplementaryLemmas
