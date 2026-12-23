/-
The vector spaces of decorated surfaces of Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.CGP.CobordismGluing
import Canon.CGP.ZInvariant

/-!
# The vector spaces of decorated surfaces

The universal construction, applied to the invariant `Z` of closed decorated cobordisms, gives a
vector space `V(Σ)` for every decorated surface `Σ`: the space spanned by the decorated
cobordisms from the empty surface to `Σ`, divided by the combinations that `Z` cannot tell from
zero after gluing a decorated cobordism from `Σ` to the empty surface.  A decorated cobordism
from `Σ` to `Σ'` induces a linear map from `V(Σ)` to `V(Σ')`.

## Main definitions

* `CGP.StateSpace r S`: the vector space `V(S)` of the decorated surface `S`.
* `CGP.StateSpace.mk x`: the class `[x]` in `V(S)` of a formal combination `x` of decorated
  cobordisms from the empty surface to `S`, linear in `x`; `CGP.StateSpace.of M` is the class of
  the single decorated cobordism `M`.
* `CGP.IsStateMap M f`: the linear map `f` is the map `V(M)` induced by the decorated cobordism
  `M`.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The decorated cobordisms to the decorated surface `S` from decorated surfaces without
points. -/
def Filling (S : DecoratedSurface r) : Type 1 :=
  Σ E : {E : DecoratedSurface r // IsEmpty E.surface.carrier}, DecoratedCobordism E.1 S

/-- The values of the pairing of the decorated cobordism `N` from `S` to a surface without points
with the diffeomorphism class of the decorated cobordism `M` from a surface without points to
`S`: the values of `Z` on the gluings `N ∘ M'`, for `M'` diffeomorphic to `M`.  The source's
`⟨N, M⟩ = Z(N ∘ M)` is one of them. -/
def pairingValues {S E' : DecoratedSurface r} (N : DecoratedCobordism S E') (M : Filling S) :
    Set ℂ :=
  {v | ∃ (M' : DecoratedCobordism M.1.1 S) (X : DecoratedCobordism M.1.1 E'),
    M.2.IsDiffeomorphic M' ∧ M'.IsGluing N X ∧ X.IsValue v}

/-- The function `z` is a pairing with `N`: it is a function of the diffeomorphism class of a
decorated cobordism `M` to `S`, its number at `M` is a value of the pairing of `N` with `M`, and
it is `0` where there is no value. -/
def IsPairing {S E' : DecoratedSurface r} (N : DecoratedCobordism S E') (z : Filling S → ℂ) :
    Prop :=
  ∀ M : Filling S,
    (z M ∈ pairingValues N M ∨ pairingValues N M = ∅ ∧ z M = 0) ∧
      ∀ M' : DecoratedCobordism M.1.1 S, M.2.IsDiffeomorphic M' → z ⟨M.1, M'⟩ = z M

/-- The right kernel: the formal combinations `∑ a_k M_k` of decorated cobordisms from the empty
surface to `S` with `∑ a_k z(M_k) = 0` for every decorated cobordism `N` from `S` to a surface
without points and every pairing `z` with `N`. -/
def stateKernel (S : DecoratedSurface r) : Submodule ℂ (Filling S →₀ ℂ) :=
  ⨅ (E' : {E' : DecoratedSurface r // IsEmpty E'.surface.carrier})
    (N : DecoratedCobordism S E'.1) (z : {z : Filling S → ℂ // IsPairing N z}),
    LinearMap.ker (Finsupp.linearCombination ℂ z.1)

variable (r) in
/-- The vector space `V(S)` of the decorated surface `S` at level `r`, given by the universal
construction applied to the invariant `Z` of closed decorated cobordisms: the complex vector
space with one generator for every decorated cobordism `M` from the empty surface to `S`,
divided by the right kernel of the pairing `⟨N, M⟩ = Z(N ∘ M)` with the decorated cobordisms
`N` from `S` to the empty surface.  The decorated cobordisms count up to diffeomorphism:
diffeomorphic ones have the same vector.

The source takes `r ≥ 2` not divisible by `4`.  At the other levels `Z` has no value, every
pairing is `0`, and `V(S)` is the zero space.  The definition does not presuppose that a closed
decorated cobordism has a single value of `Z`: a pairing may take any of the values.

See more: bcgp-non-semisimple-tqft p.14
Convention: the empty surface is any surface without points; a pairing with `N` is a function on diffeomorphism classes whose number is a value of `CGP.DecoratedCobordism.IsValue` on a gluing, and `0` where there is none; so `V(S) = 0` at the levels `r < 2` or `4 ∣ r`, outside the source's range. -/
def StateSpace (S : DecoratedSurface r) : Type 1 :=
  (Filling S →₀ ℂ) ⧸ stateKernel S
deriving AddCommGroup, Module ℂ

namespace StateSpace

/-- The class `[M]` of a single decorated cobordism `M` to `S` from a decorated surface `E`
without points: the class of the generator of `M`. -/
def of {S E : DecoratedSurface r} [IsEmpty E.surface.carrier] (M : DecoratedCobordism E S) :
    StateSpace r S :=
  Submodule.Quotient.mk (Finsupp.single (⟨⟨E, inferInstance⟩, M⟩ : Filling S) 1)

/-- The class map `W ↦ [W]`: the quotient map from the span of the decorated cobordisms to `S`
from surfaces without points onto `V(S)`, sending `∑ a_k M_k` to `∑ a_k [M_k]`.

See more: bcgp-non-semisimple-tqft p.14 -/
def mk {S : DecoratedSurface r} : (Filling S →₀ ℂ) →ₗ[ℂ] StateSpace r S :=
  Finsupp.linearCombination ℂ fun M => @of r _ S M.1.1 M.1.2 M.2

end StateSpace

/-- The linear map `f` from `V(S)` to `V(S')` is the map `V(M)` **induced by the decorated
cobordism** `M` from `S` to `S'`: it sends the vector `[W]` of every decorated cobordism `W`
from the empty surface to `S` to the vector `[M ∘ W]`, for every gluing `M ∘ W` of `W` and `M`
along `S`.

See more: bcgp-non-semisimple-tqft p.14
Convention: a relation, the composition being the relation `CGP.DecoratedCobordism.IsGluing` between representatives; the classes of the cobordisms `W` span `V(S)`, so there is at most one such map when every `W` has a gluing with `M`. -/
def IsStateMap {S S' : DecoratedSurface r} (M : DecoratedCobordism S S')
    (f : StateSpace r S →ₗ[ℂ] StateSpace r S') : Prop :=
  ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (W : DecoratedCobordism E S)
    (X : DecoratedCobordism E S'), W.IsGluing M X → f (StateSpace.of W) = StateSpace.of X

end CGP
