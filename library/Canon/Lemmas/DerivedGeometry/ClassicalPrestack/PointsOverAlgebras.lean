import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.DerivedGeometry.IndProper.ReducedComponents
import Canon.Lemmas.DerivedGeometry.SmoothDescent.NerveModules

/-!
# Dg points of a de Rham prestack over ordinary algebras

A point of a prestack in groupoids over an algebra, restricted to the reduced quotient, is a dg
point of the de Rham prestack over the resolution of the algebra.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_dgPoint_deRham`
* `DerivedGeometry.ClassicalPrestack.exists_nontrivial_dgPoint`
-/

universe u

open CategoryTheory Simplicial Opposite SSet Limits

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The functions of a semifree algebra map to its reduced components. -/
def zeroHomologyToReducedComponents (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    R.1.zeroHomology →ₐ[k] reducedComponents R :=
  Ideal.Quotient.liftₐ (CommDGAlgCat.zeroBoundaries R.1) (toReducedComponents R) fun x ⟨y, hy, e⟩ =>
    (toReducedComponents_eq_zero_iff R x).2 ⟨1, y, hy, by rw [pow_one]; exact e⟩

namespace ClassicalPrestack

variable {X : ClassicalPrestack k}

/-- **Every point lies under a dg point of the de Rham prestack** over the resolution of its
algebra. -/
theorem exists_dgPoint_deRham (P : X.obj) :
    ∃ y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌,
      (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex (resolvedObj k (X.p.obj P)) ∧
        Nonempty (P ⟶ classicalPointAt y) := by
  let R := resolvedObj k (X.p.obj P)
  let g : X.p.obj P ⟶ reducedComponents R :=
    (Prestack.resolvedRing k (X.p.obj P)).hom ≫
      CommAlgCat.ofHom (zeroHomologyToReducedComponents R)
  obtain ⟨Q, f, hf⟩ := X.exists_lift P g
  have hQ : X.p.obj Q = reducedComponents R := IsHomLift.codomain_eq X.p g f
  obtain ⟨y, hy₁, hy₂⟩ := Types.exists_of_isPullback
    ((isPullback_classicalPoints X).map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
    (nerveEquiv.symm Q) (algebraVertex R) (ComposableArrows.ext₀ hQ)
  exact ⟨y, hy₂, ⟨f ≫ eqToHom (congrArg nerveEquiv hy₁).symm⟩⟩

/-- A prestack with a point over a non-zero algebra has a dg point over an algebra with non-zero
functions in its de Rham prestack. -/
theorem exists_nontrivial_dgPoint (P : X.obj) [Nontrivial (X.p.obj P)] :
    ∃ y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌,
      Nontrivial (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1.zeroHomology := by
  obtain ⟨y, hy, -⟩ := exists_dgPoint_deRham P
  refine ⟨y, ?_⟩
  rw [hy]
  exact (CommAlgCat.algEquivOfIso (Prestack.resolvedRing k (X.p.obj P))).symm.toEquiv.nontrivial

end ClassicalPrestack

end DerivedGeometry

end
