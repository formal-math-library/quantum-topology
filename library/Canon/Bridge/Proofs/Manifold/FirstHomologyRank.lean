/-
Ranks attached to first homology in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularHomology.Betti
import Mathlib.Algebra.Module.ZMod

/-!
# Ranks of first homology and of cohomology of degree one

For a path-connected space the first Betti number is the rank of the abelianised fundamental
group, and `H¹(X; A)` is the module of homomorphisms from that group to `A`.

## Main results

* `Canon.toNat_bettiNumber_one_eq_finrank_abelianized`.
* `Canon.finrank_singularCohomologyB_one_eq`.
-/

noncomputable section

open AlgebraicTopology

namespace Canon

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]

/-- The first Betti number is the rank of the abelianised fundamental group. -/
theorem toNat_bettiNumber_one_eq_finrank_abelianized (x : X) :
    (AlgebraicTopology.bettiNumber 1 X).toNat =
      Module.finrank ℤ (AbelianizedFundamentalGroup X x) :=
  AlgebraicTopology.toNat_bettiNumber_eq_finrank_of_linearEquiv
    (abelianizedHomologyEquiv x).symm.toIntLinearEquiv

/-- Additive maps to a commutative group from a group and from its abelianisation. -/
def addMonoidHomAbelianizationEquiv (R : Type*) [CommRing R] (G : Type*) [Group G] (A : Type*)
    [AddCommGroup A] [Module R A] :
    (Additive (Abelianization G) →+ A) ≃ₗ[R] (Additive G →+ A) where
  toFun f := f.comp (MonoidHom.toAdditive (Abelianization.of (G := G)))
  invFun g := MonoidHom.toAdditiveLeft (Abelianization.lift (AddMonoidHom.toMultiplicativeRight g))
  left_inv f := by
    refine AddMonoidHom.ext fun y => ?_
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
    obtain rfl : Additive.ofMul (Abelianization.of g) = y := congrArg Additive.ofMul hg
    rfl
  right_inv g := by
    ext y
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Cohomology of degree one has the rank of the module of homomorphisms of the abelianised
fundamental group. -/
theorem finrank_singularCohomologyB_one_eq (R : Type) [CommRing R] (A : Type) [AddCommGroup A]
    [Module R A] (x : X) :
    Module.finrank R (singularCohomologyB R X A 1) =
      Module.finrank R (AbelianizedFundamentalGroup X x →+ A) :=
  ((singularCohomologyOneEquivHom R X A x).trans
    (addMonoidHomAbelianizationEquiv R (FundamentalGroup X x) A).symm).finrank_eq

end Canon

end
