/-
Hopf chains: the links that are iterated connected sums of Hopf links.
-/
import Canon.Knot.PrimeLink
import Canon.Knot.Standard

/-!
# Hopf chains

A Hopf chain is a link built from copies of the Hopf link by connected sums, each sum taken along
any of the components.  With `k` summands it has `k + 1` components, all of them unknotted, each
linked with some other one.

## Main definitions

* `Knot.Link.IsHopfChain L`: the link `L` of `ℝ³` is a Hopf chain.
-/

open scoped Manifold

namespace Knot

namespace Link

/-- The link `L` of `ℝ³` is a *Hopf chain*: up to isotopy, and regardless of the numbering and of
the orientations of its components, it is an iterated connected sum `H # H # ⋯ # H` of `k ≥ 1`
copies of the Hopf link `H`, every sum being taken along any choice of components.  So the Hopf
chains are the smallest class of links that contains every link equivalent to the Hopf link and
every link equivalent to a connected sum of two of its members.

See more: shumakovitch-torsion-khovanov-homology p.5
Convention: of the page's exceptions only the Hopf link and its connected sums; the trivial knot and disjoint unions are no Hopf chains, as a theorem excepts them by asking for a non-split link of two or more components. Links are smooth in `ℝ³`; numbering and orientations are forgotten. -/
inductive IsHopfChain : ∀ {n : ℕ}, Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n → Prop
  | hopf {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} :
      L.UnorientedEquivalent hopfLink → IsHopfChain L
  | connectedSum {n₁ n₂ n : ℕ} {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
      {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
      {L' L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
      IsHopfChain L₁ → IsHopfChain L₂ → L₁.IsConnectedSum L₂ L' → L'.UnorientedEquivalent L →
        IsHopfChain L

end Link

end Knot
