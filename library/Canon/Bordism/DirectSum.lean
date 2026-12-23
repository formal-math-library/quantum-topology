/-
The direct sum of two topological quantum field theories.
-/
import Canon.Bordism.TQFT
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Direct sums of topological quantum field theories

Two theories `Z₁` and `Z₂` of the same dimension over the same field have a direct sum.  Its
space on a connected manifold is the direct sum of the two spaces, and its map on a connected
bordism is the sum of the two maps, each read between the tensor products of the summands of its
own theory over the components of the two ends.  On manifolds and bordisms which are not connected
the sum is the tensor product over the components, as for every theory.

## Main definitions

* `BordismB.ClosedOrientedManifold.sumList L`: the disjoint union of a list of closed manifolds.
* `BordismB.TQFT.tensorList Z Z' t L`: the tensor product over the list `L` of the maps of a
  family `t` between the spaces of two theories.
* `BordismB.TQFT.IsDirectSum Z Z₁ Z₂`: the theory `Z` is a direct sum of `Z₁` and `Z₂`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

noncomputable section

namespace BordismB

variable {m : ℕ}

namespace ClosedOrientedManifold

/-- The disjoint union of a list of closed oriented manifolds: the empty manifold for the empty
list, the manifold `M` for the list with the one member `M`, and otherwise the disjoint union of
the first member with the union of the rest. -/
def sumList : List (ClosedOrientedManifold m) → ClosedOrientedManifold m
  | [] => empty m
  | [M] => M
  | M :: N :: L => M.sum (sumList (N :: L))

end ClosedOrientedManifold

namespace TQFT

open ClosedOrientedManifold

variable {k : Type u} [Field k]

/-- The tensor product over a list of closed manifolds of the maps of a family `t M : Z(M) → Z'(M)`
between the spaces of two theories, as a map `Z(M₁ ⊔ ⋯ ⊔ Mᵣ) → Z'(M₁ ⊔ ⋯ ⊔ Mᵣ)` between the spaces
of the disjoint union.  For the empty list it is the identity of the scalars, read through the
unit isomorphisms of the two theories; for one manifold `M` it is `t M`; and for a longer list it
is the tensor product of the map of the first member with the map of the rest, read through the
isomorphisms `Z(M ⊔ N) ≅ Z(M) ⊗ Z(N)` and `Z'(M) ⊗ Z'(N) ≅ Z'(M ⊔ N)` of the two theories. -/
def tensorList (Z Z' : TQFT m (ModuleCat.{u} k)) (t : ∀ M, Z.obj M ⟶ Z'.obj M) :
    ∀ L : List (ClosedOrientedManifold m), Z.obj (sumList L) ⟶ Z'.obj (sumList L)
  | [] => η Z.toFunctor ≫ ε Z'.toFunctor
  | [M] => t M
  | M :: N :: L =>
    δ Z.toFunctor M (sumList (N :: L)) ≫ (t M ⊗ₘ tensorList Z Z' t (N :: L)) ≫
      μ Z'.toFunctor M (sumList (N :: L))

/-- The theory `Z` is a **direct sum** of the theories `Z₁` and `Z₂`, all three of the same
dimension over the same field `k`.

There are linear maps `p₁ M : Z(M) → Z₁(M)`, `p₂ M : Z(M) → Z₂(M)`, `i₁ M : Z₁(M) → Z(M)` and
`i₂ M : Z₂(M) → Z(M)` such that

* for a connected closed manifold `M` they are the projections and the inclusions of a direct sum
  `Z(M) = Z₁(M) ⊕ Z₂(M)`: `p₁ ∘ i₁` and `p₂ ∘ i₂` are identities, and `i₁ ∘ p₁ + i₂ ∘ p₂` is the
  identity of `Z(M)`;
* for a connected bordism `W` from `M₁ ⊔ ⋯ ⊔ Mᵣ` to `N₁ ⊔ ⋯ ⊔ Nₛ`, where all `Mᵢ` and `Nⱼ` are
  connected, the map `Z(W)` is `ι₁ ∘ Z₁(W) ∘ π₁ + ι₂ ∘ Z₂(W) ∘ π₂`, where `πₐ` is the tensor
  product of the projections `pₐ Mᵢ` and `ιₐ` is the tensor product of the inclusions `iₐ Nⱼ`
  (`tensorList`); the tensor product over no manifolds is the identity of `k`.

The spaces and maps of `Z` for manifolds and bordisms which are not connected are tensor products
over the components, because `Z` is a theory.

See more: sawin-direct-sum-indecomposable-tqft p.3
See more: juhasz-tqft-via-surgery p.52
Convention: theories are symmetric monoidal functors on the oriented bordism category (`BordismB.TQFT`), indexed by the dimension `m` of the objects, the source's `d` being `m + 1`; the empty manifold is not connected; the components of the two ends of a bordism are given as two lists. -/
def IsDirectSum (Z Z₁ Z₂ : TQFT m (ModuleCat.{u} k)) : Prop :=
  ∃ (p₁ : ∀ M, Z.obj M ⟶ Z₁.obj M) (i₁ : ∀ M, Z₁.obj M ⟶ Z.obj M)
    (p₂ : ∀ M, Z.obj M ⟶ Z₂.obj M) (i₂ : ∀ M, Z₂.obj M ⟶ Z.obj M),
    (∀ M : ClosedOrientedManifold m, ConnectedSpace M.carrier →
      i₁ M ≫ p₁ M = 𝟙 _ ∧ i₂ M ≫ p₂ M = 𝟙 _ ∧ p₁ M ≫ i₁ M + p₂ M ≫ i₂ M = 𝟙 _) ∧
    ∀ L L' : List (ClosedOrientedManifold m),
      (∀ M ∈ L, ConnectedSpace M.carrier) → (∀ M ∈ L', ConnectedSpace M.carrier) →
      ∀ W : BordismB (sumList L) (sumList L'), ConnectedSpace W.carrier →
        Z.map (Hom.mk W) =
          tensorList Z Z₁ p₁ L ≫ Z₁.map (Hom.mk W) ≫ tensorList Z₁ Z i₁ L' +
            tensorList Z Z₂ p₂ L ≫ Z₂.map (Hom.mk W) ≫ tensorList Z₂ Z i₂ L'

end TQFT

end BordismB
