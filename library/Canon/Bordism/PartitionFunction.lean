/-
The partition function of a closed manifold in a topological quantum field theory.
-/
import Canon.Bordism.TQFT
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The partition function of a closed manifold

A topological quantum field theory `Z` with values in the modules over `k` sends the empty
manifold to a module that its unit isomorphism identifies with `k`.  A closed oriented manifold
of one dimension more is a bordism from the empty manifold to itself, so `Z` sends it to a
linear map from `k` to `k`, the multiplication by a scalar: the partition function of the closed
manifold.

## Main definition

* `BordismB.TQFT.partitionFunction Z W`: the partition function of the closed manifold `W` in the
  theory `Z`.
-/

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace BordismB

namespace TQFT

variable {m : ℕ} {k : Type u} [CommRing k]

/-- The **partition function** of a closed manifold in a topological quantum field theory.
Let `Z` be a theory of dimension `m + 1` with values in the modules over `k`: a symmetric
monoidal functor from the category of closed oriented `m`-manifolds and classes of oriented
bordisms to the category of modules over `k`.  Its unit isomorphism identifies `k` with the
value `Z(∅)` on the empty manifold.  Let `W` be a closed oriented manifold of dimension `m + 1`,
regarded as a bordism from the empty manifold to itself.  Then `Z` sends the class of `W` to an
endomorphism of `Z(∅)`, which through the identification is a linear map from `k` to `k`, and
the partition function of `W` is the value of this map at `1`: the scalar by which `Z(W)`
multiplies.

See more: durhuus-jonsson-unitary-2d-tft p.3
See more: durhuus-jonsson-unitary-2d-tft p.3
Convention: a theory is a symmetric monoidal functor on the oriented bordism category (`BordismB.TQFT`) and the identification of its value on the empty manifold with the scalars is its unit isomorphism; the scalars are any commutative ring `k`, the source's case being the complex numbers. -/
def partitionFunction (Z : TQFT m (ModuleCat.{u} k))
    (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)) : k :=
  (Functor.LaxMonoidal.ε Z.toFunctor ≫
      Z.map (Hom.mk W : ClosedOrientedManifold.empty m ⟶ ClosedOrientedManifold.empty m) ≫
        Functor.OplaxMonoidal.η Z.toFunctor).hom (1 : k)

end TQFT

end BordismB
