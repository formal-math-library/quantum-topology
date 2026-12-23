import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# g-vectors for principal coefficients

The rational functions in cluster variables `x i` and principal coefficients `t j` are graded by
`ℤ ^ κ`, with `x i` in the degree of the unit vector and `t j` in minus the degree of the `j`-th
row of `ε`.  The g-vector of a homogeneous element, such as a cluster variable, is its degree.

## Main definition

* `Cluster.IsGVector`: a non-zero rational function is homogeneous, with a given degree.
-/

open MvPolynomial

namespace Cluster

/-- The degrees of the variables: the variable `x i` has the degree of the basis vector `f i` of
`M°`, and the coefficient `t j` has the degree `-p*(e j) = -∑ i, ε j i • f i`. -/
def principalWeight {κ : Type*} [DecidableEq κ] (ε : Matrix κ κ ℤ) : κ ⊕ κ → κ → ℤ :=
  Sum.elim (fun i => Pi.single i 1) fun j => -ε j

/-- The element `z` of the field of rational functions in the cluster variables `x i` and the
principal coefficients `t j` of the seed with the matrix `ε` is non-zero and homogeneous with the
**g-vector** `g`: it is a quotient of two homogeneous polynomials whose degrees differ by `g`,
for the grading by `M° = ℤ ^ κ` in which `x i` has the degree `f i` and `t j` the degree
`-p*(e j)`. For a cluster monomial this is the weight of the torus of `N°` on its lift to
principal coefficients, its g-vector with respect to the seed.

See more: ghkk-canonical-bases-cluster p.54
See more: ghkk-canonical-bases-cluster p.69
See more: Fomin, Zelevinsky, Cluster algebras IV: Coefficients (2007), (6.4)
Convention: `M°` has the coordinates of the basis `f i`, and `ε j i = {e j, e i} * d i`; defined for every non-zero homogeneous element, over any domain of coefficients. -/
def IsGVector {κ : Type*} [DecidableEq κ] {k : Type*} [CommRing k] [IsDomain k]
    (ε : Matrix κ κ ℤ) (z : FractionRing (MvPolynomial (κ ⊕ κ) k)) (g : κ → ℤ) : Prop :=
  z ≠ 0 ∧ ∃ (P Q : MvPolynomial (κ ⊕ κ) k) (a b : κ → ℤ), Q ≠ 0 ∧
    P.IsWeightedHomogeneous (principalWeight ε) a ∧
    Q.IsWeightedHomogeneous (principalWeight ε) b ∧
    z * algebraMap _ _ Q = algebraMap _ _ P ∧ g = a - b

end Cluster
