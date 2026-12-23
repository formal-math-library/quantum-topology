import Canon.FiniteGauge.Pullback
import Canon.Topology.CWComplex.Classical.Basic
import Canon.Topology.EilenbergMacLane
import Canon.Topology.Homotopy.HomotopyCardinality
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Topology.CompactOpen

/-!
# Maps into a classifying space of a finite group

Statement: with target `BG`, Quinn's homotopy cardinalities and state spaces are those of
untwisted Dijkgraaf–Witten theory with gauge group `G`.
-/

open CategoryTheory Topology FiniteGauge

namespace Topology

universe u v w

/-- Let `G` be a finite group and `X` a classifying space of it, a connected CW complex with
fundamental group `G` and no higher homotopy.  For a connected closed manifold `M` of positive
dimension the space `C(M, X)` has finitely many components, finite fundamental groups, no higher
homotopy and homotopy cardinality `|Hom(π₁(M, m), G)| / |G|`.  For closed manifolds `S` the
components of `C(S, X)` correspond naturally to the isomorphism classes of principal `G`-bundles,
so their complex functions to those on these classes; for connected `S` they correspond to the
homomorphisms `π₁(S, s) → G` up to conjugation, a component inducing `γ` having weight
`1/|C_G(γ)|`.

Catalogue: qt-thm-w-quinn-s-homotopy-tqft-with-target-bg-is-untwiste
First proved or stated (we believe): Dijkgraaf, Witten (1990), Topological gauge theories and group cohomology [homomorphism count, state spaces, dimension three]; Freed, Quinn (1993), Chern-Simons theory with finite gauge group [every dimension, centraliser weights]. -/
theorem classifyingSpace_isUntwistedDijkgraafWitten (G : Type w) [Group G] [Finite G] (X : Type v)
    [TopologicalSpace X] [CWSpace X] (hX : IsEilenbergMacLaneOneB G X) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] (m : M),
      Finite (ZerothHomotopy C(M, X)) ∧
        (∀ f : C(M, X), Finite (FundamentalGroup C(M, X) f) ∧
          ∀ i ≥ 2, Subsingleton (π_ i C(M, X) f)) ∧
        Finite (FundamentalGroup M m →* G) ∧
        homotopyCardinality C(M, X) =
          (Nat.card (FundamentalGroup M m →* G) : ℚ) / Nat.card G) ∧
    (∃ Φ : ∀ (d : ℕ) (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) S],
        ZerothHomotopy C(S, X) ≃ Quotient (isIsomorphicSetoid (PrincipalBundleB G S)),
      (∀ (d e : ℕ) (S T : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
          [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [TopologicalSpace T] [T2Space T]
          [CompactSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin e)) T] (g : C(S, T))
          (f : C(T, X)) (P : PrincipalBundleB G T),
        Φ e T (ZerothHomotopy.mk f) = Quotient.mk _ P →
          Φ d S (ZerothHomotopy.mk (f.comp g)) = Quotient.mk _ (P.pullback g)) ∧
      ∀ (d : ℕ) (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
          [ChartedSpace (EuclideanSpace ℝ (Fin d)) S],
        ∃ L : (ZerothHomotopy C(S, X) → ℂ) ≃ₗ[ℂ]
            (Quotient (isIsomorphicSetoid (PrincipalBundleB G S)) → ℂ),
          ∀ F c, L F (Φ d S c) = F c) ∧
    ∀ (b : X) (θ : FundamentalGroup X b ≃* G) (d : ℕ) (S : Type u) [TopologicalSpace S]
        [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
        [ConnectedSpace S] (s : S),
      ∃ Ψ : ZerothHomotopy C(S, X) ≃ Quot fun γ γ' : FundamentalGroup S s →* G =>
          ∃ h : G, γ' = (MulAut.conj h).toMonoidHom.comp γ,
        ∀ (f : C(S, X)) (p : Path (f s) b) (γ : FundamentalGroup S s →* G),
          γ = θ.toMonoidHom.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
              (FundamentalGroup.map f s)) →
            Ψ (ZerothHomotopy.mk f) = Quot.mk _ γ ∧
              homotopyWeight C(S, X) f = 1 / Nat.card (Subgroup.centralizer (Set.range γ)) :=
  sorry

end Topology
