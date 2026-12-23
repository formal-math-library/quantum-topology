/-
The degree of an operator on formal functionals.
-/
import Canon.FieldTheory.BVBFV.FormalFunctional

/-!
# The degree of an operator on functionals

The boundary operator of a gauge theory acts on the functionals of the boundary fields and raises
their degree by one.

## Main definitions

* `FurtherTheorems.BVBFVGluing.IsOfDegree`: an operator of a given degree.
-/

namespace FurtherTheorems.BVBFVGluing

open BVBFV

variable {W : GradedSpace} {R : Type} [CommRing R] [Algebra ℝ R]

/-- The operator `T` on the formal functionals of a graded space is **of degree `m`**: it sends
homogeneous functionals of degree `k` to homogeneous functionals of degree `k + m`.  The degree of a
functional is its ghost number.

See more: cmr-perturbative-quantum-gauge p.22
See more: standard textbooks
Convention: `GradedSpace.degree` is the degree (ghost number) of the linear coordinate on a part, not of the vectors in it, so a functional of degree `k` is one that is zero where the degrees of the coordinates do not add up to `k`; a coordinate of ghost number 1 has degree 1. -/
def IsOfDegree (m : ℤ) (T : (List W.Point → R) → List W.Point → R) : Prop :=
  ∀ (k : ℤ), ∀ f ∈ formalFunctions W R, HasDegree k f → HasDegree (k + m) (T f)

end FurtherTheorems.BVBFVGluing
