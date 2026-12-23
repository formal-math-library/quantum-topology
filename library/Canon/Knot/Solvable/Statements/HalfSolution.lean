/-
Half-solvable knots, defined by intersection forms on homology.
-/
import Canon.DehnSurgery.Knot
import Canon.Knot.Framing
import Canon.Knot.Solvable.Statements.IntersectionNumber
import Canon.Manifold3.DehnSurgery
import Canon.TopManifold.Spin
import Canon.Topology.InfiniteCyclicCovering
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Half-solvable knots

Let `M` be the zero surgery on a knot, so that `H₁(M; ℤ)` is infinite cyclic.  A `(0.5)`-solution
is a compact connected spin 4-manifold `W` with boundary `M` and with the first homology of `M`,
for which half of the second homology comes from classes of the infinite cyclic cover of `W` on
which the equivariant intersection form vanishes.

## Main definitions

* `MixedLemmas.IsHalfSolution i`: the map `i : M → W` exhibits `W` as a `(0.5)`-solution for `M`.
* `MixedLemmas.IsHalfSolvable K`: the knot `K` is `(0.5)`-solvable.
-/

open AlgebraicTopology CategoryTheory Metric TopManifold
open scoped Manifold

noncomputable section

namespace MixedLemmas

/-- The map `i : M → W` exhibits the space `W` as a **`(0.5)`-solution** for the zero surgery `M`
on a knot:

* `W` is a compact connected oriented spin 4-manifold whose boundary is a copy of `M` by `i`, and
  `i` induces an isomorphism `H₁(M; ℤ) → H₁(W; ℤ)` of infinite cyclic groups;
* with `p : E → W` the infinite cyclic cover, so that `H₂(E; ℤ)` is `H₂(W; Λ)`, and `t` a
  generating covering transformation, there are classes `ℓ₁, …, ℓ_m` in `H₂(E; ℤ)` with
  equivariant intersection numbers `λ₁(ℓ_i, ℓ_j) = 0` for all `i` and `j`;
* there are classes `d₁, …, d_m` in `H₂(W; ℤ)`, the duals, with `p(ℓ_i) · d_j = δ_ij`;
* the rank of `H₂(W; ℤ)` is `2m`.

See more: cot-knot-concordance-whitney p.55
See more: cot-knot-concordance-whitney p.54
Convention: `H₁(W; ℤ)` is `ℤ`, as for zero surgeries; `μ₁` is not asked to vanish, as `λ₁(x, x) = μ₁(x) + conj μ₁(x)` is zero only if `μ₁(x)` is; the form of `W`, unimodular, even and zero on a summand of half rank, is then hyperbolic; either orientation of the cover is allowed: `λ₁` changes at most its sign. -/
def IsHalfSolution {M W : Type} [TopologicalSpace M] [TopologicalSpace W] (i : C(M, W)) : Prop :=
  IsSpinFourManifold W ∧ ConnectedSpace W ∧
    Topology.IsEmbedding i ∧ Set.range i = boundary 4 W ∧
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)) ∧
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃+ ℤ) ∧
    ∃ (o : Orientation (2 + 2) W) (E : Type) (_ : TopologicalSpace E) (p : C(E, W)) (t : E ≃ₜ E)
      (o' : Orientation (2 + 2) E) (m : ℕ)
      (l : Fin m → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of E))
      (d : Fin m → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)),
      IsInfiniteCyclicCovering p t ∧
      (∀ i j, IsEquivariantIntersectionNumber o' p t (l i) (l j) 0) ∧
      (∀ i j, IsIntersectionNumber o
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom p)).hom (l i)) (d j) (if i = j then 1 else 0)) ∧
      Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * m

/-- The knot `K` of the 3-sphere is **`(0.5)`-solvable**: the zero surgery on `K`, the Dehn surgery
with coefficient `0/1` along a zero-framed tube of `K`, has a `(0.5)`-solution.

See more: cot-knot-concordance-whitney p.55
Convention: the zero surgery is a space, fixed up to homeomorphism. -/
def IsHalfSolvable (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (T : Knot.Tube K) (M : Type) (_ : TopologicalSpace M) (W : Type) (_ : TopologicalSpace W)
    (i : C(M, W)),
    T.IsZeroFramed ∧ Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M ∧ IsHalfSolution i

end MixedLemmas
