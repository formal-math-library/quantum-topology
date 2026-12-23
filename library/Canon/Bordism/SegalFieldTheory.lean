/-
Segal's axioms for a functorial quantum field theory.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Cylinder
import Canon.Bordism.Monoidal
import Canon.Bordism.TQFT
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Segal's axioms for a functorial quantum field theory

A quantum field theory of dimension `m + 1` in the sense of Segal is a functor from the category
of closed oriented `m`-manifolds and classes of oriented bordisms to vector spaces which is
multiplicative for disjoint unions, identifies the space of the manifold with the opposite
orientation with the dual space, by the bent cylinder, and sends a bordism glued to itself along a
common part of its two ends to a partial trace.

## Main definitions

* `BordismB.SegalFieldTheory.selfGluing W`: the bordism class from `M` to `N` obtained from a
  class `W` from `M ⊔ S` to `N ⊔ S` by joining the outgoing copy of `S` to the incoming copy.
* `BordismB.SegalFieldTheory m k`: the field theories of dimension `m + 1` over the field `k`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

universe u

noncomputable section

namespace BordismB

variable {m : ℕ}

/-- The **self-gluing** of a class `W` of bordisms from `M ⊔ S` to `N ⊔ S`: the class of
bordisms from `M` to `N` obtained by identifying the outgoing copy of `S` with the incoming
copy.  The two copies are joined by a cylinder over `S`: the cylinder bent into a bordism from
the empty manifold to `S ⊔ S̄` is set beside the cylinder over `M`, then `W` beside the cylinder
over `S̄`, then, beside the cylinder over `N`, the cylinder over `S` bent into a bordism from
`S̄ ⊔ S` to the empty manifold, after the exchange of `S` and `S̄`; the three are composed, by
gluing, through the associativity and unit isomorphisms of the disjoint union. -/
def SegalFieldTheory.selfGluing {M N S : ClosedOrientedManifold m} (W : M ⊗ S ⟶ N ⊗ S) :
    M ⟶ N :=
  (ρ_ M).inv ≫ M ◁ (Hom.mk (cylinder S).bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ S ⊗ S.reverse) ≫
    (α_ M S S.reverse).inv ≫ W ▷ S.reverse ≫ (α_ N S S.reverse).hom ≫
      N ◁ ((β_ S S.reverse).hom ≫
        (Hom.mk (cylinder S).bendOut : S.reverse ⊗ S ⟶ 𝟙_ (ClosedOrientedManifold m))) ≫
        (ρ_ N).hom

/-- A **quantum field theory** of dimension `m + 1` over the field `k` in the sense of
**Segal's axioms**.  The cobordism category has the closed oriented `m`-manifolds as objects;
an arrow from `M` to `N` is a class of oriented bordisms of dimension `m + 1` from `M` to `N`,
two bordisms being in one class when an orientation-preserving diffeomorphism between them
respects the two ends, and arrows compose by gluing.  A theory consists of the following.

* Naturality and functoriality: a functor `Φ` from the cobordism category to the vector spaces
  over `k`, so a space `Φ(M)` of states for every closed manifold and a linear map `Φ(W)` for
  every bordism, which depends on the class of `W` only, with `Φ(W ∘ W') = Φ(W) ∘ Φ(W')` for
  gluings and the identity for the cylinder.  An orientation-preserving diffeomorphism of closed
  manifolds is an invertible arrow, the class of its mapping cylinder, so it acts on the spaces
  of states by an isomorphism, and the linear maps of diffeomorphic bordisms correspond.
* Multiplicativity: a symmetric monoidal structure of `Φ`, that is isomorphisms of the scalars
  `k` with `Φ(∅)` and of `Φ(M) ⊗ Φ(N)` with `Φ(M ⊔ N)`, natural and compatible with the
  associativity, unit and symmetry isomorphisms of the disjoint union and of the tensor product,
  under which `Φ(W ⊔ W')` corresponds to `Φ(W) ⊗ Φ(W')`.
* Reversal: for every closed manifold `M`, an isomorphism `reversal M` of the space `Φ(M̄)` of
  the manifold with the opposite orientation with the dual space of `Φ(M)`.  It is the isomorphism
  for which the linear map of the cylinder over `M`, bent into a bordism from `M̄ ⊔ M` to the empty
  manifold, is the evaluation of a linear form at a state.  So there is only one, and it is natural:
  the actions of an orientation-preserving diffeomorphism on the two spaces correspond.
* Self-gluing: for a class `W` of bordisms from `M ⊔ S` to `N ⊔ S`, the linear map of the
  self-gluing `BordismB.SegalFieldTheory.selfGluing W` from `M` to `N` is the partial trace of
  the linear map of `W` over `Φ(S)`: for every basis `e` of `Φ(S)` and every `v` in `Φ(M)`,
  `Φ(selfGluing W) v = ∑ i, (id ⊗ eᵢ*) (Φ(W) (v ⊗ eᵢ))`, where `eᵢ*` is the `i`-th coordinate
  form, `v ⊗ eᵢ` is read in `Φ(M ⊔ S)` and `Φ(W) (v ⊗ eᵢ)` in `Φ(N) ⊗ Φ(S)` through the
  isomorphisms of multiplicativity, and `Φ(N) ⊗ k` is identified with `Φ(N)`.

The first two items are the topological quantum field theory `toTQFT`.

The source allows any fixed type of structure on the manifolds and names orientations as its
example.  Here the structure is an orientation, and the manifolds are smooth; theories for other
types, such as spin structures, are not covered.  The scalars are any field `k`, the source's case
being the complex numbers.  The source does not say by which isomorphism the space of the reversed
manifold is identified with the dual.

See more: standard textbooks
Convention: the structure on the manifolds is an orientation, while the source allows any fixed type, such as spin structures; the manifolds are smooth; `k` is any field; the dual is identified through the bent cylinder; the self-gluing law is for finite bases, and every space of states has one. -/
structure SegalFieldTheory (m : ℕ) (k : Type u) [Field k] extends TQFT m (ModuleCat.{u} k) where
  /-- Reversal: the space of the manifold with the opposite orientation is identified with the
  dual of the space of the manifold. -/
  reversal (M : ClosedOrientedManifold m) :
    toTQFT.obj M.reverse ≅ ModuleCat.of k (Module.Dual k (toTQFT.obj M))
  /-- The identification is the one that the cylinder gives: the cylinder over `M`, bent into a
  bordism from `M̄ ⊔ M` to the empty manifold, pairs a state of `M̄`, which is a linear form, with a
  state of `M` by evaluation. -/
  map_bendOut_cylinder (M : ClosedOrientedManifold m) (x : toTQFT.obj M.reverse)
    (v : toTQFT.obj M) :
    (toTQFT.map (Hom.mk (cylinder M).bendOut :
        M.reverse ⊗ M ⟶ 𝟙_ (ClosedOrientedManifold m))).hom
      ((μ toTQFT.toFunctor M.reverse M).hom (x ⊗ₜ[k] v)) =
    (ε toTQFT.toFunctor).hom ((reversal M).hom.hom x v)
  /-- Self-gluing: the linear map of a self-gluing is the partial trace. -/
  map_selfGluing {M N S : ClosedOrientedManifold m} (W : M ⊗ S ⟶ N ⊗ S) {n : ℕ}
    (e : Module.Basis (Fin n) k (toTQFT.obj S)) (v : toTQFT.obj M) :
    (toTQFT.map (SegalFieldTheory.selfGluing W)).hom v =
      ∑ i, TensorProduct.rid k (toTQFT.obj N)
        (LinearMap.lTensor (toTQFT.obj N) (e.coord i)
          ((inv (μ toTQFT.toFunctor N S)).hom
            ((toTQFT.map W).hom ((μ toTQFT.toFunctor M S).hom (v ⊗ₜ[k] e i)))))

end BordismB
