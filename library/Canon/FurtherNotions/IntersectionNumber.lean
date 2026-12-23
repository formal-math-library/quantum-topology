/-
Intersection numbers of middle homology classes of an oriented topological manifold, with values in
the integers and in the group ring of a regular covering.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Manifold.HomologyIntersectionForm
import Canon.TopManifold.Orientation
import Canon.TopManifold.OrientationPreserving
import Canon.Topology.Covering.Deck
import Canon.Topology.InfiniteCyclicCovering
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Intersection numbers

Let `X` be an oriented topological manifold of dimension `2k`, possibly with boundary and possibly
not compact.  By Poincaré duality a class `x` in `H_k(X; ℤ)` is dual to a cocycle with compact
support in the interior of `X`.  The intersection number `x · y` is the value of this cocycle on
the class `y`.  If `X` is smooth and the two classes are those of transverse maps of closed oriented
manifolds, it is the number of their common points, counted with the signs of
`Manifold.intersectionNumber`.

Let `N` be a normal subgroup of `π₁(X)`.  The group `π₁(X)/N` acts on the regular covering of `X`
with the group `N` by covering transformations.  For two classes `x` and `y` of this covering the
numbers `x · gy` are the coefficients of an element of the group ring of `π₁(X)/N`.  If this group
is infinite cyclic, the element is a Laurent polynomial.

## Main definitions

* `MixedLemmas.IsIntersectionNumber o x y m`: the integer `m` is the intersection number `x · y`.
* `FurtherNotions.Wall.IsIntersectionNumber o p N x y f`: the element `f` of the group ring is the Wall
  intersection number of the classes `x` and `y` of the regular covering `p` with the group `N`.
* `MixedLemmas.IsEquivariantIntersectionNumber o p t x y f`: the Laurent polynomial `f` is the
  intersection number of the classes `x` and `y` of the infinite cyclic covering `p`.
-/

open AlgebraicTopology CategoryTheory TopManifold
open scoped LaurentPolynomial Topology

noncomputable section

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {k : ℕ}

/-- The integer `m` is the **intersection number** `x · y` of the classes `x` and `y` in
`H_k(X; ℤ)`, for a manifold `X` of dimension `2k` with the orientation `o`.  For two transverse
closed surfaces in a smooth 4-manifold it is the number of their common points, counted with signs:
`MixedLemmas.isIntersectionNumber_of_transverse`.  Any two classes have exactly one
(`MixedLemmas.exists_isIntersectionNumber`, `MixedLemmas.IsIntersectionNumber.eq`).  In detail, there
are classes `x'` and `y'` of the interior of `X` which the inclusion sends to `x` and `y`, a compact
subset `K` of the interior and a cocycle `α` of the interior that vanishes off `K`, such that

* `α` is Poincaré dual to `x'`: the class `x'` is the cap product of `α` with a chain `μ` that is
  a cycle modulo the complement of `K` and represents the orientation at every point of `K`;
* the value of `α` on `y'` is `m`.

See more: standard textbooks
Convention: the manifold may have a boundary and need not be compact; the class `x` is the one that is turned into a cocycle. -/
def MixedLemmas.IsIntersectionNumber (o : Orientation (k + k) X)
    (x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) (m : ℤ) : Prop :=
  ∃ (x' y' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(manifoldInterior (k + k) X)))
    (K : Set ↥(manifoldInterior (k + k) X))
    (μ : singularChain ↥(manifoldInterior (k + k) X) (k + k))
    (α : relativeCocycles ℤ ↥(manifoldInterior (k + k) X) ℤ Kᶜ k),
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom x' = x ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom y' = y ∧
      IsCompact K ∧
      singularChainBoundary _ (k + k) μ ∈ singularChainsIn _ Kᶜ (k + k - 1) ∧
      (∀ p ∈ K, relChainClass {p}ᶜ (k + k) μ = (o.toFun p).val) ∧
      Manifold.IsHomologyIntersectionForm.IsCapClass μ α.1 x' ∧
      singularCocycleEval ℤ k ⟨α.1, α.2.2⟩ y' = m

/-- Let `p : E → X` be a regular covering of connected oriented manifolds of dimension `2k` with a
base point `e₀` of `E`, and let `N` be the normal subgroup of `π₁(X, p(e₀))` that is the image of
`π₁(E, e₀)`.  The covering transformations of `p` form the group `π₁(X)/N`: the transformation `τ`
is the class of the loop `p ∘ γ` for any path `γ` from `e₀` to `τ(e₀)`.  The element `f` of the
group ring `ℤ[π₁(X)/N]` is the **Wall intersection number** `∑ (x · gy) g` of the classes `x` and
`y` in `H_k(E; ℤ)`: its coefficient at the class of `τ` is the intersection number of `x` with
`τ(y)`.  For the lifts of two surfaces of a smooth 4-manifold that meet transversely it is the sum
of the loops of their common points, with the signs of these points:
`FurtherNotions.Wall.isIntersectionNumber_sum_single`.  These numbers are the values of exactly one
form, sesquilinear and hermitian up to a sign (`FurtherNotions.Wall.existsUnique_form`).

Convention: `E` is the cover `X_N`, with the group `π₁/N`; the classes are those of the lifted surfaces, on which alone the number depends; wider: any even dimension, and a boundary; the group elements move the second class: the loop of a common point runs out along the first surface and back along the second, so that the number is linear in the first class and conjugate linear in the second; a product in `π₁(X)` is the first loop followed by the second.

See more: cot-knot-concordance-whitney p.51
See more: cot-knot-concordance-whitney p.49
See more: cot-knot-concordance-whitney p.50 -/
def FurtherNotions.Wall.IsIntersectionNumber (o : Orientation (k + k) E) (p : C(E, X)) {e₀ : E}
    (N : Subgroup (FundamentalGroup.Concat X (p e₀))) [N.Normal]
    (x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of E))
    (f : MonoidAlgebra ℤ (FundamentalGroup.Concat X (p e₀) ⧸ N)) : Prop :=
  IsNormalCovering p ∧ Function.Surjective p ∧ PathConnectedSpace E ∧
    (∃ o' : Orientation (k + k) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) ∧
    (FundamentalGroup.Concat.map p rfl).range = N ∧
    ∀ (τ : deckTransformations p) (γ : Path e₀ (τ.1 e₀)), MixedLemmas.IsIntersectionNumber o x
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (τ.1 : C(E, E)))).hom y)
      (f.coeff (FundamentalGroup.Concat.mk
        ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm)))

/-- Let `p : E → X` be an infinite cyclic covering of an oriented manifold of dimension `2k`, with
the generating covering transformation `t`.  The Laurent polynomial `f` is the **equivariant
intersection number** `∑ (x · tⁿy) tⁿ` of the classes `x` and `y` in `H_k(E; ℤ)`.  This is the Wall
intersection number for the group of the integers
(`MixedLemmas.exists_isEquivariantIntersectionNumber_iff_wall`).  For the lifts of two surfaces of a
smooth 4-manifold that meet transversely it is the sum of the `± tⁿ` of their common points:
`MixedLemmas.isEquivariantIntersectionNumber_sum_single`.  Together these numbers are one
sesquilinear form, hermitian up to the sign `(-1)^k` (`MixedLemmas.existsUnique_equivariantForm`).

See more: cot-knot-concordance-whitney p.51
See more: cot-knot-concordance-whitney p.49
See more: moussard-alexander-modules-blanchfield p.12
See more: cot-knot-concordance-whitney p.6
See more: fnop-foundations-four-manifolds p.101
Convention: `E` is the infinite cyclic cover, `H_k(E; ℤ)` the homology with coefficients in `ℤ[ℤ]`, the ring of Laurent polynomials; the power `tⁿ` moves the second class, so that the number is linear in the first class and conjugate linear in the second; wider: any even dimension, a boundary, and any infinite cyclic covering. -/
def MixedLemmas.IsEquivariantIntersectionNumber (o : Orientation (k + k) E) (p : C(E, X))
    (t : E ≃ₜ E) (x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of E)) (f : ℤ[T;T⁻¹]) : Prop :=
  IsInfiniteCyclicCovering p t ∧
    (∃ o' : Orientation (k + k) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) ∧
    ∀ n : ℤ, MixedLemmas.IsIntersectionNumber o x
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ((t ^ n : E ≃ₜ E) : C(E, E)))).hom y) (f.coeff n)
