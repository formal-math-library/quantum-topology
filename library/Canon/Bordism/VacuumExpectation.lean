/-
The vacuum expectation value of a closed manifold in a quantum field theory.
-/
import Canon.Bordism.Category
import Canon.Bordism.Empty
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The vacuum expectation value of a closed manifold

A quantum field theory in the sense of Segal and Atiyah is a functor `Φ` from a category of
closed manifolds and bordisms to the modules over `k` whose value on the empty manifold is
identified with the scalars.  A closed manifold of one dimension more is a bordism from the
empty manifold to itself, so `Φ` sends it to a linear map of the scalars to themselves, the
multiplication by one scalar.  That scalar is the vacuum expectation value of the closed
manifold, also called its partition function.

## Main definition

* `BordismB.vacuumExpectation Φ e W`: the scalar by which the theory `Φ`, whose value on the
  empty manifold is identified with the scalars by `e`, makes the closed manifold `W` act.
-/

open CategoryTheory

universe u

noncomputable section

namespace BordismB

variable {m : ℕ} {k : Type u} [CommRing k]

/-- The **vacuum expectation value**, or partition function, of a closed manifold in a quantum
field theory.  A field theory of dimension `m + 1` is a functor `Φ` from the category of closed
oriented `m`-manifolds and classes of oriented bordisms to the category of modules over `k`,
together with an identification `e` of the scalars with its value `Φ(∅)` on the empty manifold.
Let `W` be a closed oriented manifold of dimension `m + 1`, regarded as a bordism from the empty
manifold to itself.  Read through `e`, the linear map `Φ(W)` from `Φ(∅)` to itself is a linear
map from `k` to `k`, the multiplication by its value at `1`; this scalar `c` is the vacuum
expectation value of `W`, and `Φ(W) v = c • v` for every `v` in `Φ(∅)`.

See more: atiyah-tqft-1988 p.9
See more: atiyah-tqft-1988 p.9
Convention: a field theory is any functor on the oriented bordism category with an isomorphism `e` of the scalars with its value on the empty manifold; no monoidal structure is asked, and the scalar does not depend on `e`; the scalars are any commutative ring `k`, the source's case being the complex numbers. -/
def vacuumExpectation (Φ : ClosedOrientedManifold m ⥤ ModuleCat.{u} k)
    (e : ModuleCat.of k k ≅ Φ.obj (ClosedOrientedManifold.empty m))
    (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)) : k :=
  (e.hom ≫
      Φ.map (Hom.mk W : ClosedOrientedManifold.empty m ⟶ ClosedOrientedManifold.empty m) ≫
        e.inv).hom (1 : k)

end BordismB
