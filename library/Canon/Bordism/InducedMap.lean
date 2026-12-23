/-
The linear map that a topological quantum field theory attaches to a diffeomorphism.
-/
import Canon.Bordism.OfDiffeo
import Canon.Bordism.TQFT
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The map induced by a diffeomorphism under a field theory

An orientation-preserving diffeomorphism `h : M → M'` of closed oriented `n`-manifolds has a
mapping cylinder `c_h`, a morphism from `M` to `M'` of the bordism category: the class of the
cylinder `M × [0, 1]` whose incoming end is `M` and whose outgoing end is read through `h`.  A
topological quantum field theory `F` with values in vector spaces sends it to a linear map
`h_* = F(c_h)` from `F(M)` to `F(M')`.

## Main definition

* `BordismB.TQFT.inducedMap F h hh`: the linear map `h_* : F(M) → F(M')`.
-/

open scoped Manifold ContDiff

open CategoryTheory

noncomputable section

universe u

namespace BordismB

namespace TQFT

/-- The linear map `h_* : F(M) → F(M')` **induced by a diffeomorphism** under a topological
quantum field theory.  Here `F` is a theory of dimension `n + 1` with values in the vector
spaces over a field `k`, and `h : M → M'` is an orientation-preserving diffeomorphism between
closed oriented `n`-manifolds.  The map `h_*` is the image `F(c_h)` under `F` of the mapping
cylinder `c_h` of `h`, the morphism from `M` to `M'` of the bordism category which is the class
of the cylinder `M × [0, 1]` with incoming end `M × {0} = M` and with outgoing end `M × {1}`
identified with `M'` by `h`.

See more: juhasz-tqft-via-surgery p.10
See more: juhasz-tqft-via-surgery p.10
Convention: the index `n` of the theory is the dimension of the objects, so that its bordisms have dimension `n + 1`; the mapping cylinder is `BordismB.Hom.ofDiffeo h hh`, the identity morphism of `M` with its outgoing end relabelled along `h`. -/
def inducedMap {n : ℕ} {k : Type u} [Field k] (F : TQFT n (ModuleCat.{u} k))
    {M M' : ClosedOrientedManifold n} (h : M.carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M'.carrier)
    (hh : M.orientation.Preserves M'.orientation h) : F.obj M →ₗ[k] F.obj M' :=
  (F.map (Hom.ofDiffeo h hh)).hom

end TQFT

end BordismB
