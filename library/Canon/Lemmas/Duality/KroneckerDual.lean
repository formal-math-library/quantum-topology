/-
Universal coefficients over the rationals, for Mathlib's singular homology.
-/
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rational cohomology is the dual of rational homology

For a space `X` in `Type`, the singular cohomology `singularCohomologyB ℚ X ℚ k`, cocycles
modulo coboundaries of rational functions on singular simplices, is the dual of Mathlib's
singular homology of `X` with coefficients in `ℚ`,
`((singularHomologyFunctor (ModuleCat ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)`.

* `AlgebraicTopology.singularCohomologyRatEquivDual X k`: the isomorphism, the Kronecker
  pairing, which is bijective over a field.
* `AlgebraicTopology.singularCohomologyRatEquivDual_map`, `..._comp_map`: it is natural; the
  pull-back of cohomology classes along a continuous map `f` is the transpose of the
  push-forward of homology classes along `f`.  In particular a homeomorphism of `X` acts on
  cohomology by the transpose of its action on homology.
-/

open CategoryTheory

noncomputable section

namespace AlgebraicTopology

variable (X : Type) [TopologicalSpace X] {Y : Type} [TopologicalSpace Y] (k : ℕ)

/-- The rational singular homology of `X` with Mathlib's coefficient module `ℚ` is that with the
coefficient module `ULift ℚ`, by which the Kronecker pairing is stated. -/
def singularHomologyRatULiftEquiv :
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))
      ≃ₗ[ℚ] (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of X)) :=
  singularHomologyLinearEquivOfCoefficients
    (A := ModuleCat.of ℚ ℚ) (B := ModuleCat.of ℚ (ULift.{0} ℚ)) ULift.moduleEquiv.symm k X

/-- **Universal coefficients over `ℚ`.**  The rational singular cohomology of `X` in degree `k`
is the dual of the rational singular homology of `X` in degree `k`: the class of a cocycle goes
to its evaluation on cycles. -/
def singularCohomologyRatEquivDual :
    singularCohomologyB ℚ X ℚ k ≃ₗ[ℚ] Module.Dual ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) :=
  (LinearEquiv.ofBijective (singularCohomologyB.kronecker ℚ X ℚ k)
    (singularCohomologyB.kronecker_bijective_of_field ℚ X ℚ k)).trans
    ((singularHomologyRatULiftEquiv X k).symm.arrowCongr (LinearEquiv.refl ℚ ℚ))

variable {X}

/-- The universal coefficient isomorphism is the Kronecker pairing, after the identification of
the coefficient modules `ℚ` and `ULift ℚ` of homology. -/
theorem singularCohomologyRatEquivDual_apply (a : singularCohomologyB ℚ X ℚ k)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) :
    singularCohomologyRatEquivDual X k a h =
      singularCohomologyB.kronecker ℚ X ℚ k a (singularHomologyRatULiftEquiv X k h) :=
  rfl

/-- The universal coefficient isomorphism is natural: the pull-back of cohomology classes along
a continuous map is the transpose of the push-forward of homology classes. -/
theorem singularCohomologyRatEquivDual_map (f : C(X, Y)) (a : singularCohomologyB ℚ Y ℚ k)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) :
    singularCohomologyRatEquivDual X k (singularCohomologyB.map ℚ ℚ k f a) h =
      singularCohomologyRatEquivDual Y k a
        ((((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map
          (TopCat.ofHom f)).hom h) := by
  rw [singularCohomologyRatEquivDual_apply, singularCohomologyRatEquivDual_apply,
    singularCohomologyB.kronecker_map]
  congr 1
  have hnat := ((singularHomologyFunctor (ModuleCat.{0} ℚ) k).map
    (ULift.moduleEquiv (R := ℚ) (M := ℚ)).symm.toModuleIso.hom).naturality (TopCat.ofHom f)
  exact (congrArg (fun g => g.hom h) hnat).symm

/-- Naturality of the universal coefficient isomorphism, as an equality of linear maps: pull-back
in cohomology corresponds to the transpose of push-forward in homology. -/
theorem singularCohomologyRatEquivDual_comp_map (f : C(X, Y)) :
    (singularCohomologyRatEquivDual X k).toLinearMap ∘ₗ singularCohomologyB.map ℚ ℚ k f =
      ((((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom f)).hom).dualMap ∘ₗ (singularCohomologyRatEquivDual Y k).toLinearMap :=
  LinearMap.ext fun a => LinearMap.ext fun h => singularCohomologyRatEquivDual_map k f a h

end AlgebraicTopology
