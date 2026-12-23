import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.RelativeCohomology.ComplRestrict
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Cohomology with compact supports

For a topological space `X`, a commutative ring `R` and an `R`-module `A`, the compact subsets
`K` of `X` form a directed set under inclusion, and for `K ⊆ L` the inclusion of the pair
`(X, X − L)` into the pair `(X, X − K)` induces a homomorphism
`H^q(X, X − K; A) → H^q(X, X − L; A)` of relative singular cohomology.  The cohomology of `X`
with compact supports is the direct limit of this directed system of `R`-modules.

## Main definitions

* `AlgebraicTopology.compactSupportCohomology R X A q`: the `R`-module `H_c^q(X; A)`.
* `AlgebraicTopology.compactSupportCohomology.ι R A q K`: the canonical homomorphism
  `H^q(X, X − K; A) → H_c^q(X; A)` for a compact subset `K`.
-/

universe u v w

open TopologicalSpace

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

variable (X) in
open Classical in
/-- The **cohomology with compact supports** `H_c^q(X; A)` of a topological space `X` with
coefficients in a module `A` over a commutative ring `R`, in degree `q`: the direct limit
(colimit) of the `R`-modules `H^q(X, X − K; A)`, the relative singular cohomology of `X` modulo
the complement of `K`, over the family of all compact subsets `K` of `X`, partially ordered by
inclusion.  This family is a directed set, and whenever `K ⊆ L` the homomorphism
`H^q(X, X − K; A) → H^q(X, X − L; A)` of the system is the one induced by the inclusion of the
pair `(X, X − L)` into the pair `(X, X − K)`.

The definition is that of a manifold, which need not be compact; it uses neither the charts nor
an orientation and is made here for every topological space.

See more: standard textbooks
Convention: an object of Mathlib's `ModuleCat R` with carrier `Module.DirectLimit` over `TopologicalSpace.Compacts X`; the degree `q` is a natural number (groups of negative degree are zero and left out); the transition maps are `relativeCohomology.complRestrict`, along the identity of pairs. -/
noncomputable def compactSupportCohomology (q : ℕ) : ModuleCat.{max u v} R :=
  ModuleCat.of R (Module.DirectLimit (fun K : Compacts X => relativeCohomology R X A (↑K)ᶜ q)
    fun _ _ h => relativeCohomology.complRestrict R A q (SetLike.coe_subset_coe.2 h))

open Classical in
/-- The canonical homomorphism `H^q(X, X − K; A) → H_c^q(X; A)` for a compact subset `K` of
`X`. -/
noncomputable def compactSupportCohomology.ι (q : ℕ) (K : Compacts X) :
    relativeCohomology R X A (↑K)ᶜ q →ₗ[R] compactSupportCohomology R X A q :=
  Module.DirectLimit.of R (Compacts X) (fun K : Compacts X => relativeCohomology R X A (↑K)ᶜ q)
    (fun _ _ h => relativeCohomology.complRestrict R A q (SetLike.coe_subset_coe.2 h)) K

end AlgebraicTopology
