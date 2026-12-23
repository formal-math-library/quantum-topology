/-
Invariants of closed extended 3-manifolds with framed links and their universal construction.
-/
import Canon.WRT.TQFT
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The universal construction of a closed invariant

An invariant of closed extended 3-manifolds with framed links gives, for every extended surface,
the free space on the 3-manifolds that it bounds, divided by what the invariant cannot see after
gluing.

## Main definitions

* `Export.LinkedClosedManifold`: a closed extended 3-manifold with a framed link.
* `Export.IsAdmissibleInvariant p hp A hA θ`: `θ` is an invariant of diffeomorphism and takes only
  values of `θ_p`.
* `Export.invariantSpace θ S`: the universal construction of `θ` at the surface `S`.
* `Export.invariantVector θ M L`: the vector of a bounding 3-manifold with a link.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace Export

/-- A **closed extended 3-manifold with a framed link**: an extended bordism between two extended
surfaces without points, so a closed oriented 3-manifold with an integer weight, and a framed link
in it.  These are the arguments of the invariants of closed manifolds.

See more: standard textbooks
Convention: manifolds are Walker's extended ones, the integer weight standing for a p₁-structure; a closed one is a bordism between surfaces without points; manifolds are not taken up to diffeomorphism. -/
def LinkedClosedManifold : Type 1 :=
  Σ (E E' : {E : ExtendedSurface // IsEmpty E.surface.carrier})
    (X : ExtendedBordismB E.1 E'.1), Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier

/-- The closed extended 3-manifold `X`, whose two ends are surfaces without points, **with the
framed link** `L` in it.

See more: standard textbooks -/
def LinkedClosedManifold.of {E E' : ExtendedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (X : ExtendedBordismB E E')
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) : LinkedClosedManifold :=
  ⟨⟨E, inferInstance⟩, ⟨E', inferInstance⟩, X, L⟩

/-- The closed extended 3-manifolds with framed links `W` and `W'` are **diffeomorphic**: they have
the same weight, and an orientation-preserving diffeomorphism carries the one framed link onto the
other. -/
def LinkedClosedManifold.IsDiffeomorphic (W W' : LinkedClosedManifold) : Prop :=
  W.2.2.1.weight = W'.2.2.1.weight ∧
    ∃ ψ : W.2.2.1.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.2.2.1.toBordismB.carrier,
      W.2.2.1.toBordismB.orientation.Preserves W'.2.2.1.toBordismB.orientation ψ ∧
        (W'.2.2.2 : Set W'.2.2.1.toBordismB.carrier) =
          ψ '' (W.2.2.2 : Set W.2.2.1.toBordismB.carrier)

/-- For an index `p ≥ 3` and a primitive root of unity `A` of order `2 p`, a complex valued
function `θ` of closed extended 3-manifolds with framed links is an **admissible invariant** when
it is an invariant, that is, takes the same value on diffeomorphic ones, and its number on each of
them is a value there of the invariant `θ_p` of Blanchet, Habegger, Masbaum and Vogel, which is
given by surgery and the Kauffman bracket.  As `θ_p` has one value at each of its arguments, which
is a theorem, the one admissible invariant is `θ_p`.

See more: standard textbooks
Convention: admissible means choosing values of θ_p, a relation (`WRT.IsExtendedValue`) until proved single valued. Diffeomorphisms preserve the orientation, the weight and the framed link. The level and the root are those of θ_p: p ≥ 3, A primitive of order 2p. Weights stand for p₁-structures. -/
def IsAdmissibleInvariant (p : ℕ) (_hp : 3 ≤ p) (A : ℂˣ) (_hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (θ : LinkedClosedManifold → ℂ) : Prop :=
  (∀ W W' : LinkedClosedManifold, W.IsDiffeomorphic W' → θ W = θ W') ∧
    ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      WRT.IsExtendedValue p A X L (θ (.of X L))

/-- The number `z` is what `θ` gives to some gluing along `S` of the filling `M` and the bordism
`N` to a surface without points, with the union of their framed links. -/
def IsInvariantGluedValue (θ : LinkedClosedManifold → ℂ) {S : ExtendedSurface}
    (M : WRT.Filling S) {E' : {E : ExtendedSurface // IsEmpty E.surface.carrier}}
    (N : ExtendedBordismB S E'.1) (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
    (z : ℂ) : Prop :=
  ∃ (X : ExtendedBordismB M.1.1 E'.1) (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (j₁ : M.2.1.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : N.toBordismB.carrier → X.toBordismB.carrier),
    M.2.1.IsGluing N X j₁ j₂ ∧
    (LX : Set X.toBordismB.carrier) =
      j₁ '' (M.2.2 : Set M.2.1.toBordismB.carrier) ∪ j₂ '' (K : Set N.toBordismB.carrier) ∧
    θ ⟨M.1, E', X, LX⟩ = z

/-- The combinations of fillings of `S` that `θ` sends to zero after gluing with every bordism
from `S` to a surface without points with a framed link, for every choice of the gluings. -/
def invariantKernel (θ : LinkedClosedManifold → ℂ) (S : ExtendedSurface) :
    Submodule ℂ (WRT.Filling S →₀ ℂ) :=
  ⨅ (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier}) (N : ExtendedBordismB S E'.1)
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
    (z : {z : WRT.Filling S → ℂ //
      ∀ M : WRT.Filling S, IsInvariantGluedValue θ M N K (z M) ∨
        ((¬ ∃ v, IsInvariantGluedValue θ M N K v) ∧ z M = 0)}),
    LinearMap.ker (Finsupp.linearCombination ℂ z.1)

/-- The **universal construction of the closed invariant** `θ` at the extended surface `S`: the
space spanned by the 3-manifolds with boundary `S` and framed links, divided by the right kernel
of the pairing `⟨N, M⟩ = θ (M ∪ N)` with the 3-manifolds with the opposite boundary.

See more: bcgp-non-semisimple-tqft p.2
Convention: manifolds are Walker's extended ones with framed links; any function `θ` is allowed, multiplicative or not; the pairing is read through every gluing, so combinations in the kernel vanish for all choices of the glued manifold, and the default `0` where nothing glues is harmless. -/
def invariantSpace (θ : LinkedClosedManifold → ℂ) (S : ExtendedSurface) : Type 1 :=
  (WRT.Filling S →₀ ℂ) ⧸ invariantKernel θ S
deriving AddCommGroup, Module ℂ

/-- The vector of the universal construction of `θ` given by a 3-manifold `M` with boundary `S`
and a framed link `L` in it: the class of its generator.

See more: bcgp-non-semisimple-tqft p.2
Convention: `M` is an extended bordism to `S` from a surface without points. -/
def invariantVector (θ : LinkedClosedManifold → ℂ) {S E : ExtendedSurface}
    [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) : invariantSpace θ S :=
  Submodule.Quotient.mk (Finsupp.single (⟨⟨E, inferInstance⟩, M, L⟩ : WRT.Filling S) 1)

end Export
