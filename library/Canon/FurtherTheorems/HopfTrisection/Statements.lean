/-
Invariance of the trisection invariant of a Hopf triplet: statement.
-/
import Canon.Hopf.Integral
import Canon.Trisection.Invariant
import Canon.Trisection.Manifold

/-!
# The trisection invariant with a chosen cube root

* `FurtherTheorems.HopfTrisection.exists_trisectionInvariant`: for a Hopf triplet over a field of
  characteristic zero and a unit `ξ` whose cube is the bracket of the stabilising diagram, `ξ^(-g)`
  times the trisection bracket of a diagram of genus `g` is unchanged by isotopies and trisection
  moves, and is an invariant of oriented 4-manifolds.
-/

open Trisection
open scoped Manifold ContDiff

namespace FurtherTheorems.HopfTrisection

universe u

/-- **Invariance of the trisection invariant** (Chaidez–Cotler–Cui).  Let `H` be a Hopf triplet
over a field `k` of characteristic zero and `ξ` a unit of `k` whose cube is the bracket `⟨T_st⟩` of
the standard stabilising diagram, so that `H` is trisection admissible.  Then:

* every balanced trisection diagram `T` has exactly one value `τ(T) = ξ^(-g(T)) ⟨T⟩`;
* this value is the same for two diagrams that are related by an orientation preserving
  diffeomorphism, an isotopy, a handle slide, a stabilisation or a destabilisation;
* there is a function `τ` of oriented 4-manifolds such that every closed connected oriented smooth
  4-manifold `X` has a trisection diagram with the value `τ(X)`, every trisection diagram of `X`
  has this value, and `τ(X) = τ(X')` when an orientation preserving diffeomorphism leads from `X` to
  `X'`.

Catalogue: qt-thm-w-part-chaidez-cotler-cui-hopf-trisection-1

Convention: the field has characteristic zero, as p.31 and p.50 have it for the bracket and for admissible triplets, and the algebras are involutory, as p.17 fixes; diagrams of a manifold have one number of summands for the three pairs of colours (p.27); manifolds are connected, as the surface is. -/
theorem exists_trisectionInvariant {k : Type u} [Field k] [CharZero k] (H : Hopf.Triplet k)
    (hA : Hopf.IsInvolutory k H.algA) (hB : Hopf.IsInvolutory k H.algB)
    (hC : Hopf.IsInvolutory k H.algC) (ξ : kˣ)
    (hξ : (ξ : k) ^ 3 = Code.stabilising.bracket H.pairAB H.pairBC H.pairCA) :
    (∀ T : Diagram, T.k 0 = T.k 1 → T.k 1 = T.k 2 →
      ∃! z : k, IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T z) ∧
    (∀ T T' : Diagram, IsDiffeomorphic T T' ∨ IsIsotopic T T' ∨ IsMove T T' →
      ∀ z z' : k, IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T z →
        IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T' z' → z = z') ∧
    ∃ τ : Manifold.OrientedManifold.{0} (𝓡 4) → k,
      (∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
        ConnectedSpace X.carrier →
          (∃ T : Diagram, T.k 0 = T.k 1 ∧ T.k 1 = T.k 2 ∧ IsDiagramOf T X ∧
            IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T (τ X)) ∧
          ∀ T : Diagram, T.k 0 = T.k 1 → T.k 1 = T.k 2 → IsDiagramOf T X →
            ∀ z : k, IsInvariantValueAt H.pairAB H.pairBC H.pairCA ξ T z → z = τ X) ∧
      ∀ X X' : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
        ConnectedSpace X.carrier →
        (∃ ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier, X.orientation.Preserves X'.orientation ψ) →
          τ X = τ X' :=
  sorry

end FurtherTheorems.HopfTrisection
