/-
The two-dimensional topological quantum field theory of a graded commutative Frobenius algebra.
-/
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Frobenius.Hom
import Canon.GradedModule.HomogeneousModuleCat
import Canon.Lemmas.Bordism.GradedStateSum

/-!
# The two-dimensional theory of a graded Frobenius algebra

Let `R` be a commutative ring, placed in degree `0`, and `A` a commutative Frobenius algebra
over `R` with a grading for which product, unit, coproduct and counit are homogeneous, each of
some degree.  There is then a symmetric monoidal functor from the two-dimensional bordisms to
the graded modules with homogeneous maps of all degrees whose value on the circle is the graded
module `A` and which sends the elementary surfaces to the four maps.  Khovanov's theory is the
case `A = R[X]/(X²)`, where the four degrees are `-1`, `1`, `-1` and `1`.

## Main definitions

* `BordismB.TQFT.forgetGrading Z`: the theory in modules underlying a theory in graded modules.
* `BordismB.TQFT.IsGradedTheoryOf Z 𝒜`: the theory `Z` is associated to the graded
  algebra `A`.
* `BordismB.TQFT.gradedFrobeniusTheory R A 𝒜 h𝒜 h`: the theory associated to `A`.
-/

open scoped TensorProduct Manifold ContDiff
open CategoryTheory MonoidalCategory Functor.LaxMonoidal HomogeneousModuleCat

noncomputable section

universe u

namespace BordismB

namespace TQFT

variable {R : Type u} [CommRing R]

/-- The theory in `R`-modules obtained from a theory in graded modules by forgetting the
gradings. -/
def forgetGrading (Z : TQFT 1 (HomogeneousModuleCat R)) : TQFT 1 (ModuleCat.{u} R) :=
  .ofBraided (Z.toFunctor ⋙ HomogeneousModuleCat.forget R) inferInstance

/-- `Z.IsGradedTheoryOf 𝒜` says that the theory `Z` in graded modules and homogeneous
maps is associated to the Frobenius algebra `A` graded by `𝒜`:

* the comparisons `R ⟶ Z ∅` and `Z M ⊗ Z N ⟶ Z (M ⊔ N)` and the maps of the orientation
  preserving diffeomorphisms have degree `0`, so that `Z` of `n` circles is the graded module
  `A^⊗n`;
* there is an isomorphism `φ : Z S¹ ≃ A`, of degree `0` with its inverse, which carries the maps
  of the pair of pants, the disc, the reversed pair of pants and the reversed disc to the
  product, the unit, the coproduct and the counit of `A`. -/
def IsGradedTheoryOf (Z : TQFT 1 (HomogeneousModuleCat R)) {A : Type u} [CommRing A]
    [Algebra R A] [Coalgebra R A] (𝒜 : ℤ → Submodule R A) : Prop :=
  (ε Z.toFunctor).hom.IsHomogeneousOfDegree (unitPart R)
      (Z.obj (ClosedOrientedManifold.empty 1)).part 0 ∧
    (∀ M N : ClosedOrientedManifold 1, (μ Z.toFunctor M N).hom.IsHomogeneousOfDegree
      (tensorPart (Z.obj M).part (Z.obj N).part) (Z.obj (M.sum N)).part 0) ∧
    (∀ (M N : ClosedOrientedManifold 1) (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
      (hf : M.orientation.Preserves N.orientation f),
      (Z.map (Hom.mk (ofDiffeo f hf))).hom.IsHomogeneousOfDegree (Z.obj M).part
        (Z.obj N).part 0) ∧
    ∃ φ : (Z.obj circle).carrier ≃ₗ[R] A,
      φ.toLinearMap.IsHomogeneousOfDegree (Z.obj circle).part 𝒜 0 ∧
      φ.symm.toLinearMap.IsHomogeneousOfDegree 𝒜 (Z.obj circle).part 0 ∧
      FrobeniusAlgebra.IsHom Z.forgetGrading.circleMul Z.forgetGrading.circleUnit
        Z.forgetGrading.circleComul Z.forgetGrading.circleCounit (LinearMap.mul' R A)
        (Algebra.linearMap R A) Coalgebra.comul Coalgebra.counit φ.toLinearMap

/-- A commutative Frobenius algebra with a grading for which the four structure maps are
homogeneous has an associated theory in graded modules and homogeneous maps: the state sum
theory. -/
theorem exists_isGradedTheoryOf (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] [Coalgebra R A] [FrobeniusAlgebra R A] (𝒜 : ℤ → Submodule R A)
    (h𝒜 : DirectSum.IsInternal 𝒜) (h : IsHomogeneousStructure 𝒜) :
    ∃ Z : TQFT 1 (HomogeneousModuleCat R), Z.IsGradedTheoryOf 𝒜 := by
  refine ⟨gradedStateSumTQFT h𝒜 h, isHomogeneousOfDegree_stateSumUnitEquiv,
    isHomogeneousOfDegree_stateSumTensorEquiv, fun M N f hf => ?_, stateSumCircleEquiv R A,
    isHomogeneousOfDegree_stateSumCircleEquiv, isHomogeneousOfDegree_stateSumCircleEquiv_symm,
    ?_⟩
  · change (((stateSumFunctor genusData R A).map (Hom.mk (ofDiffeo f hf))).hom
      ).IsHomogeneousOfDegree _ _ 0
    rw [stateSumFunctor_map_mk, stateSumMap_ofDiffeo]
    exact isHomogeneousOfDegree_reindex _
  · refine ⟨isStructure_circle _, FrobeniusAlgebra.isStructure R A,
      stateSumCircleEquiv_comp_stateSumMap_pants genusData R A,
      stateSumCircleEquiv_comp_stateSumMap_disc genusData R A, ?_, ?_⟩
    · unfold TQFT.circleComul forgetGrading
      rw [δ_ofBraided, δ_gradedStateSumTQFT_forget]
      exact comul_comp_stateSumCircleEquiv genusData R A
    · unfold TQFT.circleCounit forgetGrading
      rw [η_ofBraided, η_gradedStateSumTQFT_forget]
      exact counit_comp_stateSumCircleEquiv genusData R A

/-- The **two-dimensional theory associated to a graded Frobenius algebra** `A` over the
commutative ring `R`, which is placed in degree `0`.  Here `A` is a commutative algebra and a
coalgebra satisfying the Frobenius law (the coproduct is then cocommutative), the submodules
`𝒜 i` make it a graded module, and product, unit, coproduct and counit are each homogeneous of
some degree, which is the hypothesis `h`.

It is a symmetric monoidal functor from the closed oriented one-manifolds and the bordisms
between them to the category `HomogeneousModuleCat R` of graded `R`-modules and homogeneous maps
of any degree.  It sends `n` circles to the graded module `A^⊗n`, the empty manifold to `R`, the
pair of pants, the disc and their reverses to the product, the unit, the coproduct and the
counit, the exchange of two circles to the exchange of the factors without sign and the cylinder
to the identity; every other bordism is composed of these.

See more: sawin-direct-sum-indecomposable-tqft p.7
See more: bar-natan-tangles-cobordisms p.28
See more: bar-natan-tangles-cobordisms p.28
See more: sawin-direct-sum-indecomposable-tqft p.7
Convention: the objects are all closed oriented one-manifolds rather than one for each number of circles; the theory is one chosen among those with `BordismB.TQFT.IsGradedTheoryOf`, and any two of these are isomorphic. -/
def gradedFrobeniusTheory (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    [Coalgebra R A] [FrobeniusAlgebra R A] (𝒜 : ℤ → Submodule R A)
    (h𝒜 : DirectSum.IsInternal 𝒜) (h : IsHomogeneousStructure 𝒜) :
    TQFT 1 (HomogeneousModuleCat R) :=
  Classical.choose (exists_isGradedTheoryOf R A 𝒜 h𝒜 h)

end TQFT

end BordismB

end
