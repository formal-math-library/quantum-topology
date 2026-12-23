/-
The relative cup product for an excisive pair of subspaces.
-/
import Canon.Lemmas.RelativeCohomology.ExcisiveCouple

/-!
# The relative cup product for an excisive pair

Let `S` and `T` be subsets of a topological space `X`.  The cup product of a singular cochain
vanishing on `S` and a singular cochain vanishing on `T` vanishes on `S` and on `T`, that is, on the
sums of a chain of `S` and a chain of `T`.  When `{S, T}` is an excisive pair, the inclusion of
these sums into the chains of `S ∪ T` is a quasi-isomorphism, and the cohomology of the cochains
that vanish on `S` and on `T` is `H^*(X, S ∪ T)`.  This gives the relative cup product
`H^p(X, S) × H^q(X, T) → H^(p+q)(X, S ∪ T)`.

`AlgebraicTopology.triadCupProduct` is the case in which `S` and `T` are open in `S ∪ T`; closed
subsets, such as two subcomplexes of a CW complex, need the general one.

## Main definitions

* `AlgebraicTopology.excisiveCupProduct`: the relative cup product for an excisive pair.
-/

universe u v w

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A B C : Type v}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- The **relative cup product** `H^p(X, S; A) × H^q(X, T; B) → H^(p+q)(X, S ∪ T; C)` in singular
cohomology for an excisive pair `{S, T}` of subsets of a topological space `X`, with respect to a
bilinear pairing `m : A →ₗ[R] B →ₗ[R] C` of the coefficient modules.  The cup product of a cocycle
`φ` vanishing on `S` and a cocycle `ψ` vanishing on `T`, whose value on a singular `(p + q)`-simplex
is `m` of the value of `φ` on the front `p`-face and the value of `ψ` on the back `q`-face, is a
cocycle vanishing on `S` and on `T`; the relative cup product is its class, carried to
`H^(p+q)(X, S ∪ T; C)` by the inverse of the isomorphism that the inclusion of the cochains
vanishing on `S ∪ T` induces.  Its cocycles are the relative cocycles of `(X, S ∪ T)` that differ
from the cup product of `φ` and `ψ` by the coboundary of a cochain vanishing on `S` and on `T`, and
no others: `AlgebraicTopology.excisiveCupProduct_eq_mk_iff`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.82; Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.81.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §82.1, Lemmas 82.1–82.2
Convention: cochain cup product = front face times back face, no sign.  Coefficients: three modules over a commutative ring with a bilinear pairing; the source's ring `R` is the pairing `LinearMap.mul R R`. -/
noncomputable def excisiveCupProduct (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X}
    (h : TopCat.IsExcisiveCouple S T) {p q : ℕ} :
    relativeCohomology R X A S p →ₗ[R] relativeCohomology R X B T q →ₗ[R]
      relativeCohomology R X C (S ∪ T) (p + q) :=
  (triadCohomology.cup m S T p q).compr₂
    (LinearEquiv.ofBijective (triadCohomology.ofUnion R X C S T (p + q))
      (triadCohomology.bijective_ofUnion_of_isExcisiveCouple h (p + q))).symm.toLinearMap

end AlgebraicTopology
