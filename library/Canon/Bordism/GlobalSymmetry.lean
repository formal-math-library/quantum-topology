/-
Global symmetry groups of topological field theories.
-/
import Canon.Bordism.TQFT
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.RepresentationTheory.Basic

/-!
# Global symmetry groups of a topological field theory

A topological field theory `Z` gives a module `Z(Σ)` to every closed oriented manifold `Σ` and a
linear map `Z(M) : Z(Σ) → Z(Σ')` to every bordism `M` from `Σ` to `Σ'`.  A group `G` is a global
symmetry group of `Z` when it acts linearly on every module `Z(Σ)`, the map of every bordism
commutes with these actions, and on the module of a disjoint union, which the theory identifies
with a tensor product, `G` acts as on the tensor product.

## Main definition

* `BordismB.TQFT.GlobalSymmetry G Z`: the actions which make `G` a global symmetry group of `Z`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

universe u

noncomputable section

namespace BordismB

namespace TQFT

variable {k : Type u} [CommRing k] {m : ℕ}

/-- A **global symmetry** of the topological field theory `Z` by the group `G`, the structure
with which `Z` has `G` as a global symmetry group: a linear action of `G` on the module `Z(Σ)`
of every closed oriented manifold `Σ`, such that

* the linear map `Z(M)` of every bordism `M` from `Σ` to `Σ'` commutes with the actions,
  `Z(M) (g · v) = g · Z(M) v`;
* on the module of a disjoint union `Σ ⊔ Σ'`, which the theory identifies with the tensor product
  of `Z(Σ)` and `Z(Σ')`, the group acts as on the tensor product, `g · (v ⊗ w) = g · v ⊗ g · w`.

The source asks in words only for the first.  Without the second, one scalar acting on all spaces
would be a symmetry of every theory.  It follows that `G` fixes the vacuum vector in the module of
the empty manifold, the image of the scalar `1`.  The global symmetries of `Z` by `G` are the
homomorphisms from `G` to the group of automorphisms of `Z` in the category of topological field
theories.

See more: standard textbooks
See more: moore-segal-dbranes-ktheory-2d-tft p.46
Convention: the law for disjoint unions is added to the source's words; the index `m` is the dimension of the objects, so the source's `d` is `m + 1`; a theory is a symmetric monoidal functor with values in the modules over a commutative ring `k`, the source's case being a field. -/
structure GlobalSymmetry (G : Type*) [Group G] (Z : TQFT m (ModuleCat.{u} k)) where
  /-- The linear action of the group on the module of a closed manifold. -/
  action (S : ClosedOrientedManifold m) : Representation k G (Z.obj S)
  /-- The map of a bordism commutes with the actions. -/
  map_action : ∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T) (g : G) (v : Z.obj S),
    (Z.map W).hom (action S g v) = action T g ((Z.map W).hom v)
  /-- On the module of a disjoint union the group acts as on the tensor product. -/
  action_tensor : ∀ (S T : ClosedOrientedManifold m) (g : G) (v : Z.obj S) (w : Z.obj T),
    action (S ⊗ T) g ((μ Z.toFunctor S T).hom (v ⊗ₜ[k] w)) =
      (μ Z.toFunctor S T).hom (action S g v ⊗ₜ[k] action T g w)

end TQFT

end BordismB
