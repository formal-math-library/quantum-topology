/-
The subspaces spanned by the decorated cobordisms on a fixed 3-manifold.
-/
import Canon.CGP.DecoratedCobordism

/-!
# The subspaces `V(M, Σ)` and `V'(M', Σ)`

The universal construction of Blanchet, Costantino, Geer and Patureau-Mirand starts from the
complex vector space `𝒱(Σ)` spanned by the decorated cobordisms from the empty surface to a
decorated surface `Σ`, taken up to diffeomorphism, and from the space `𝒱'(Σ)` spanned likewise
by the decorated cobordisms from `Σ` to the empty surface.  For an oriented 3-manifold `M` with boundary `Σ`, the decorated
cobordisms whose underlying manifold is `M`, up to diffeomorphisms relative to the boundary,
span a subspace `V(M, Σ)` of `𝒱(Σ)`; likewise, for
a 3-manifold `M'` whose boundary is `Σ` with the opposite orientation, the decorated cobordisms
on `M'` span a subspace `V'(M', Σ)` of `𝒱'(Σ)`.  The skein modules of the theory are quotients
of such subspaces.

## Main definitions

* `CGP.manifoldSubspace W`: the subspace spanned by the decorated cobordisms whose underlying
  3-manifold is diffeomorphic to the bordism `W` relative to the boundary.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The subspace `V(W)` of the complex vector space spanned by the diffeomorphism classes of the
decorated cobordisms from the decorated surface `S` to the decorated surface `S'` which is
spanned by the classes of the decorated cobordisms whose underlying 3-manifold is `W`.

Here `W` is an oriented 3-manifold without decoration whose boundary is identified with `S`,
with the opposite orientation, and `S'`, by collars.  A decorated cobordism has the underlying
3-manifold `W` when an orientation-preserving diffeomorphism from `W` to its manifold respects
the identifications of the boundary near the boundary (`BordismB.Equiv`); this depends on its
diffeomorphism class only.  So the graph, the class and the weight are arbitrary.

For `S` empty this is the subspace `V(M, Σ)` of `𝒱(Σ)`, the span of the decorated cobordisms
from `∅` to `Σ = S'`, given by a 3-manifold `M = W` with boundary `Σ`; for `S'` empty it is the
subspace `V'(M', Σ)` of `𝒱'(Σ)`, the span of the decorated cobordisms from `Σ = S` to `∅`,
given by a 3-manifold `M' = W` with boundary `Σ` with the opposite orientation.

See more: bcgp-non-semisimple-tqft p.17
Convention: one subspace for any two surfaces (`S = ∅` gives `V(M, Σ)`, `S' = ∅` gives `V'(M', Σ)`); cobordisms count up to diffeomorphism (Definition 3.3), spanning formal combinations of classes; `∂M = Σ` is by collars; "underlying manifold `M`": diffeomorphic rel boundary (`g ∘ f = f'`). -/
def manifoldSubspace {S S' : DecoratedSurface r} (W : BordismB S.surface S'.surface) :
    Submodule ℂ (Quot (DecoratedCobordism.IsDiffeomorphic (S := S) (S' := S')) →₀ ℂ) :=
  Submodule.span ℂ
    ((fun M : DecoratedCobordism S S' => Finsupp.single (Quot.mk _ M) (1 : ℂ)) ''
      {M | W.Equiv M.toBordismB})

end CGP
