/-
Bordisms over the first homology and their Lagrangians with duals, after Cochran, Orr and Teichner.
-/
import Canon.FurtherNotions.IntersectionNumber
import Canon.TopManifold.Boundary
import Canon.TopManifold.Spin
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Lagrangians with duals in 4-manifolds

Let `W` be a compact spin 4-manifold with the first homology of its boundary.  For every `n` there
is the regular covering `W⁽ⁿ⁾` of `W` that belongs to the `n`-th derived subgroup of `π₁(W)`, and on
`H₂(W⁽ⁿ⁾; ℤ)` there is an intersection form with values in the group ring of the quotient by this
subgroup.  The solvability of knots is defined by classes of these coverings on which the forms
vanish and which have duals.

## Main definitions

* `Supplements.IsDerivedCovering n p e o oW`: the map `p : E → W` is the covering `W⁽ⁿ⁾`.
* `TopManifold.IsH1Bordism i`: the map `i : M → W` is the inclusion of the boundary of an
  `H₁`-bordism.
* `TopManifold.HasLagrangianWithDuals a b h`: the `H₁`-bordism `W`, which `h` shows to be one,
  contains an `(a)`-Lagrangian with `(b)`-duals.
-/

open AlgebraicTopology CategoryTheory
open scoped Topology

noncomputable section

namespace Supplements

open TopManifold

/-- The map `p : E → W` exhibits the space `E`, with the base point `e` and the orientation `o`, as
the covering `W⁽ⁿ⁾` of the 4-manifold `W` with the orientation `oW`: the regular covering with the
fundamental group `π₁(W)⁽ⁿ⁾`, the `n`-th term of the derived series, with the lifted orientation. -/
def IsDerivedCovering (n : ℕ) {E W : Type} [TopologicalSpace E] [TopologicalSpace W] (p : C(E, W))
    (e : E) (o : Orientation (2 + 2) E) (oW : Orientation (2 + 2) W) : Prop :=
  IsNormalCovering p ∧ PathConnectedSpace E ∧
    (FundamentalGroup.Concat.map p (rfl : p e = p e)).range = derivedSeries _ n ∧
    ∀ x, ∃ U ∈ 𝓝 x, o.PreservesOn oW p U

end Supplements

namespace TopManifold

/-- The map `i : M → W` exhibits the space `W` as an **`H₁`-bordism** with boundary `M`: it is a
compact connected spin 4-manifold whose boundary is a copy of `M` by `i`, and `i` induces an
isomorphism `H₁(M; ℤ) → H₁(W; ℤ)`. For a non-empty connected `M`, it is the same to ask for a
compact 4-manifold `W` with `w₁ = 0`, `w₂ = 0`, boundary `M` and this isomorphism that has no closed
components (`TopManifold.isH1Bordism_iff_stiefelWhitney`).

See more: cot-knot-concordance-whitney p.54
Convention: `W` is compact and connected; that `M` is a non-empty connected closed 3-manifold is a property of `M`, not asked again. -/
def IsH1Bordism {M W : Type} [TopologicalSpace M] [TopologicalSpace W] (i : C(M, W)) : Prop :=
  IsSpinFourManifold W ∧ ConnectedSpace W ∧
    Topology.IsEmbedding i ∧ Set.range i = boundary 4 W ∧
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i))

/-- The `H₁`-bordism `W` contains an **`(a)`-Lagrangian with `(b)`-duals**, for `b ≤ a`.  Let `W⁽ⁿ⁾`
be the regular covering of `W` with the fundamental group `π₁(W)⁽ⁿ⁾`, the `n`-th term of the derived
series (`Supplements.IsDerivedCovering`).  Let `λₙ` be the intersection form on `H₂(W⁽ⁿ⁾; ℤ)` with
values in the group ring of `π₁(W) / π₁(W)⁽ⁿ⁾` (`FurtherNotions.Wall.IsIntersectionNumber`), and `conj`
the involution of this ring that inverts the elements of the group.  The self-intersection number
`μₙ(x)` is the class of an element `f` with `λₙ(x, x) = f + conj f`, modulo the elements
`c - conj c`; for a framed immersed surface this is the signed count of its double points, each
with the class of its loop, by `Supplements.isIntersectionNumber_add_antipode_iff`.  In particular
`λ₀` is the intersection form on `H₂(W; ℤ)`.

Convention: as `W` is spin, `μₙ(x)` is the class of `f` with `λₙ(x,x) = f + conj f`, zero if `λₙ(x,x)` is; the duals are those of p.55, and then there are also isotropic ones that complete a basis, as on p.7; outside the source, for `a < b`, the coverings agree; either orientation serves. In full: on p.7 the duals are isotropic and complete a basis; p.55 asks less, as here, but then gives such duals; `λ₀` is hyperbolic.

In detail:

* the form `λ₀` is hyperbolic: `H₂(W; ℤ)` has a basis `e₁, …, e_n, f₁, …, f_n` with
  `λ₀(e_i, e_j) = 0`, `λ₀(f_i, f_j) = 0` and `λ₀(e_i, f_j) = δ_ij`;
* there are classes `ℓ₁, …, ℓ_g` in `H₂(W⁽ᵃ⁾; ℤ)`, the generators of the `(a)`-Lagrangian, with
  `λ_a(ℓ_i, ℓ_j) = 0` and `μ_a(ℓ_i) = 0` for all `i` and `j`;
* their images in `H₂(W; ℤ)` generate a Lagrangian `L` of `λ₀`: a direct summand of half the rank on
  which `λ₀` vanishes;
* there are classes `d₁, …, d_g` in `H₂(W⁽ᵇ⁾; ℤ)`, the `(b)`-duals, with `λ_b(ℓ_i, d_j) = δ_ij`,
  where `ℓ_i` stands for its image under the covering `W⁽ᵃ⁾ → W⁽ᵇ⁾`, and the rank of `H₂(W; ℤ)` is
  `2g`.

For `b ≤ a` it is the same to ask for duals that are isotropic too and, with the Lagrangian, have a
basis of `H₂(W; ℤ)` as images (`TopManifold.hasLagrangianWithDuals_iff_dualLagrangians`), as on p.
7.

See more: cot-knot-concordance-whitney p.55
See more: cot-knot-concordance-whitney p.7 -/
def HasLagrangianWithDuals (a b : ℕ) {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    {i : C(M, W)} (_ : IsH1Bordism i) : Prop :=
  ∃ (E' E : Type) (_ : TopologicalSpace E') (_ : TopologicalSpace E) (r : C(E', E)) (q : C(E, W))
    (e : E') (o' : Orientation (2 + 2) E') (o : Orientation (2 + 2) E)
    (oW : Orientation (2 + 2) W),
    Supplements.IsDerivedCovering a (q.comp r) e o' oW ∧
    Supplements.IsDerivedCovering b q (r e) o oW ∧
    (∃ (n : ℕ) (B : Module.Basis (Fin n ⊕ Fin n) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))),
      (∀ i j, MixedLemmas.IsIntersectionNumber oW (B (.inl i)) (B (.inl j)) 0) ∧
      (∀ i j, MixedLemmas.IsIntersectionNumber oW (B (.inr i)) (B (.inr j)) 0) ∧
      ∀ i j, MixedLemmas.IsIntersectionNumber oW (B (.inl i)) (B (.inr j))
        (if i = j then 1 else 0)) ∧
    ∃ (g : ℕ)
      (l : Fin g → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of E'))
      (d : Fin g → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of E))
      (L : Submodule ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))),
      (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r) (e₀ := e) (derivedSeries _ a)
        (l i) (l j) 0) ∧
      (∀ i, ∃ f c, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r) (e₀ := e) (derivedSeries _ a)
        (l i) (l i) (f + HopfAlgebra.antipode ℤ f) ∧ f = c - HopfAlgebra.antipode ℤ c) ∧
      L = Submodule.span ℤ (Set.range fun i =>
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom (q.comp r))).hom (l i)) ∧
      IsComplemented L ∧ Module.rank ℤ L = g ∧
      (∀ x ∈ L, ∀ y ∈ L, MixedLemmas.IsIntersectionNumber oW x y 0) ∧
      (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q (e₀ := r e) (derivedSeries _ b)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom r)).hom (l i)) (d j) (if i = j then 1 else 0)) ∧
      Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * g

end TopManifold
