/-
First integral cohomology in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.SingularCohomology.One
import Canon.Other.Proofs.Manifold.FirstCohomology

/-!
# First cohomology in the two parts of the library

For a path-connected space both `AlgebraicTopology.singularCohomologyB ℤ _ ℤ 1` and
`Canon.FirstCohomology` are the homomorphisms from the fundamental group to the integers.  The
second is defined for spaces in `Type` only, so the comparison runs along a homeomorphism.

## Main results

* `AlgebraicTopology.otherFirstCohomologyEquiv`: the bijection of the two groups.
* `AlgebraicTopology.nontrivial_singularCohomologyB_one_iff_other`: one is nontrivial exactly
  when the other is.
-/

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
  {Y : Type} [TopologicalSpace Y]

/-- First integral cohomology of a path-connected space is `Canon.FirstCohomology` of a
homeomorphic space in `Type`, through the homomorphisms on fundamental groups. -/
def otherFirstCohomologyEquiv (e : X ≃ₜ Y) (x : X) :
    singularCohomologyB ℤ X ℤ 1 ≃ Canon.FirstCohomology Y :=
  have : PathConnectedSpace Y := e.surjective.pathConnectedSpace e.continuous
  (singularCohomologyOneEquivHom ℤ X ℤ x).toEquiv.trans <|
    (MulEquiv.toAdditive (MulEquiv.ofBijective _
      (FundamentalGroup.map_homeomorph_bijective e x))).addMonoidHomCongrLeftEquiv.trans <|
    MonoidHom.toAdditiveLeft.symm.trans <| Abelianization.lift.trans <|
    MonoidHom.toAdditiveLeft.trans
      (AddEquiv.ofBijective _ (Canon.hurewiczHom_bijective (e x))).addMonoidHomCongrLeftEquiv

/-- First integral cohomology is nontrivial exactly when that of the other part of the library is, for a
homeomorphic space in `Type`. -/
theorem nontrivial_singularCohomologyB_one_iff_other (e : X ≃ₜ Y) :
    Nontrivial (singularCohomologyB ℤ X ℤ 1) ↔ Nontrivial (Canon.FirstCohomology Y) :=
  (inferInstance : Nonempty X).elim fun x => (otherFirstCohomologyEquiv e x).nontrivial_congr

end AlgebraicTopology
