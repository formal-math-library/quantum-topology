import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Cohomology modules given by exterior powers

For a graded module whose part of degree `i` is the `i`-th exterior power of a module `N`, the part
of degree one is isomorphic to `N`, not equal to it.

## Main definitions

* `ComplementaryLemmas.DeRham.exteriorPowerEquiv`: isomorphic modules have isomorphic exterior powers.
-/

noncomputable section

namespace ComplementaryLemmas.DeRham

variable {R P M N Q : Type*} [CommRing R] [AddCommGroup P] [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup Q] [Module R P] [Module R M] [Module R N] [Module R Q] (e : P ≃ₗ[R] N)

/-- The cokernel of a map is projective if it is so after an isomorphism. -/
theorem projective_quotient [Module.Projective R Q] {f : M →ₗ[R] N} {g : N →ₗ[R] Q}
    (h : Function.Exact f g) (hg : Function.Surjective g) :
    Module.Projective R (P ⧸ LinearMap.range (e.symm.toLinearMap ∘ₗ f)) := by
  have h' : LinearMap.range (e.symm.toLinearMap ∘ₗ f) = LinearMap.ker (g ∘ₗ e.toLinearMap) := by
    ext x
    exact .trans (exists_congr fun w => e.symm_apply_eq) (h (e x)).symm
  exact .of_equiv ((Submodule.quotEquivOfEq _ _ h').trans
    (LinearMap.quotKerEquivOfSurjective _ (hg.comp e.surjective))).symm

/-- Isomorphic modules have isomorphic exterior powers. -/
def exteriorPowerEquiv (i : ℕ) : ⋀[R]^i N ≃ₗ[R] ⋀[R]^i P :=
  .ofLinearMap (exteriorPower.map i e.symm.toLinearMap) (exteriorPower.map i e.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])

end ComplementaryLemmas.DeRham
