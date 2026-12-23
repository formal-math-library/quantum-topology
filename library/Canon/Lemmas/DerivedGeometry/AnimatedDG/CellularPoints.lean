import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointsFamily
import Canon.Lemmas.DerivedGeometry.AnimatedDG.RelativeForms
import Canon.DerivedGeometry.DG.Comparison

/-!
# Cellular families of points

A family of points of a diagram in a semifree algebra is cellular when the algebra is free on the
nondegenerate simplices with a variable of their algebra, in the dimension of the simplex, and the
value at a simplex and a variable is, up to elements of the earlier generators, minus that
generator times the class of the simplex relative to its boundary.

* `DerivedGeometry.FreeGenerators.below`: the subalgebra of the generators of lower degree.
* `DerivedGeometry.CellularPoints`: cellular structures on a family.
-/

universe u

open CategoryTheory Opposite Simplicial MvPolynomial
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- The subalgebra of the generators of degree less than a given one. -/
def FreeGenerators.below (G : FreeGenerators R) (N : ℕ) : Subalgebra k R.obj.carrier :=
  Algebra.adjoin k (G.gen '' {i | G.degree i < N})

theorem FreeGenerators.below_mono (G : FreeGenerators R) {M N : ℕ} (h : M ≤ N) :
    G.below M ≤ G.below N :=
  Algebra.adjoin_mono (Set.image_mono fun _ (hi : G.degree _ < M) => lt_of_lt_of_le hi h)

variable {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}

/-- A cellular structure on a family of points in the cycles of forms with coefficients in `R`. -/
structure CellularPoints (c : PointsFamily p (cycleAlgebra R)) where
  /-- The generators of the algebra. -/
  gens : FreeGenerators R
  /-- The generators are the variables at nondegenerate simplices. -/
  cell : gens.Index ≃ Σ n : ℕ, Σ τ : K.nonDegenerate n, Fin (diagramSource p τ.1).arity
  /-- A generator has the dimension of its simplex as degree. -/
  degree_eq : ∀ i, gens.degree i = (cell i).1
  /-- The value at a variable is minus the generator times the class, plus earlier terms. -/
  point_X_add_gen : ∀ (n : ℕ) (τ : K.nonDegenerate n) (i : Fin (diagramSource p τ.1).arity),
    formsCoefficients R n (c.point τ.1 (X i)).1 +
        gens.gen (cell.symm ⟨n, τ, i⟩) ⊗ₜ[k] PolynomialForm.relativeClass k n ∈
      LinearMap.range
        (LinearMap.rTensor (PolynomialForm k n) (gens.below n).toSubmodule.subtype)

end DerivedGeometry
