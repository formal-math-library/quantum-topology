/-
A surgery of degree n as surgery on n claspers with one node.
-/
import Canon.Bridge.Proofs.Clasper.CarriedLink
import Canon.Bridge.Proofs.Clasper.Surgery
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Clasper.YSurgery
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgerySplit
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# A surgery of degree `n` as surgery on `n` claspers with one node

The split of the other part of the library is read over star charts, given for each clasper of the other
part of the library a clasper of this one inside a given neighbourhood whose framed link is carried onto the
hairpins by a diffeomorphism supported there.

## Main results

* `Clasper.exists_nodeSplit`: `n` claspers with one node in disjoint neighbourhoods whose whole
  family gives the result of the surgery and whose proper subfamilies give the manifold back.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Clasper

/-- Surgery on a connected allowable clasper with `n` nodes of the other part of the library is surgery on
`n` claspers over star charts with one node each, every proper subfamily of which gives the
manifold back. -/
theorem exists_nodeSplit
    (hback : ∀ (N : BordismB.ClosedOrientedManifold 3)
      (P : Canon.GraphClasper N.toOther.orientation) (V : Set N.carrier), IsOpen V →
      P.region ⊆ V → P.IsConnected → P.IsAllowable →
      ∃ (G : GraphClasper N.orientation (∅ : Set N.carrier)) (U : Set N.carrier)
        (τ : Fin G.numEdges × Bool → Circle × ℂ → N.carrier)
        (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier)
        (e : Fin G.numEdges × Bool ≃ Fin P.numEdges × Bool),
        IsConnected G.carrier ∧ G.IsAllowable ∧ G.numNodes = P.numNodes ∧ U ⊆ V ∧
          G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧
          (∀ i, range (τ i) ⊆ V) ∧ (∀ x ∉ V, Φ x = x) ∧
          Canon.IsOrientationPreserving N.toOther.orientation N.toOther.orientation Φ ∧
          P.IsCarriedLink Φ e τ)
    {n : ℕ} {N N' : BordismB.ClosedOrientedManifold 3}
    (h : Canon.IsYSurgery n N.toOther N'.toOther) :
    ∃ (S : Fin n → GraphClasper N.orientation (∅ : Set N.carrier)) (U : Fin n → Set N.carrier)
      (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → N.carrier),
      (∀ i, IsConnected (S i).carrier ∧ (S i).IsAllowable ∧ (S i).numNodes = 1 ∧
        (S i).IsSurgeryTube (U i) (κ i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      IsTubeSurgery N.orientation (fun p : (Σ i : (Finset.univ : Finset (Fin n)),
        Fin (S i).numEdges × Bool) => κ p.1 p.2) N'.orientation ∧
      ∀ s : Finset (Fin n), s ≠ Finset.univ → IsTubeSurgery N.orientation
        (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) N.orientation := by
  obtain ⟨P, ρ, hP, hd, hfull, hself⟩ := h.exists_split
  obtain ⟨W, hW, hWd⟩ := Canon.exists_pairwise_disjoint_open
    (fun i => (P i).isCompact_region) hd
  choose S U τ Φ e hc ha hnum hU hUτ hτW hΦ hor hcar using fun i =>
    hback N (P i) (W i) (hW i).1 (hW i).2 (hP i).1 (hP i).2.1
  have key : ∀ (s : Finset (Fin n)) (L : BordismB.ClosedOrientedManifold 3),
      Canon.IsFramedSurgery N.toOther.orientation L.toOther.orientation
        (fun c : (Σ i : s, Fin (P i).numEdges × Bool) => ρ c.1 c.2) →
      IsTubeSurgery N.orientation (fun p : (Σ i : s, Fin (S i).numEdges × Bool) =>
        Canon.solidTorusCover (τ p.1 p.2)) L.orientation := fun s L hs =>
    isTubeSurgery_of_isFramedSurgery ((Canon.GraphClasper.isFramedSurgery_iff_carried
      (P := fun i : s => P i) (W := fun i : s => W i) (fun i j hij => hWd (fun he => hij
        (Subtype.ext he))) (fun i => (hW i).2) (fun i => hτW i) (fun i => hΦ i) (fun i => hor i)
      (fun i => hcar i) fun i => (hP i).2.2.2).2 hs)
  refine ⟨S, U, fun i x => Canon.solidTorusCover (τ i x),
    fun i => ⟨hc i, ha i, (hnum i).trans (hP i).2.2.1, hUτ i⟩,
    fun i j hij => (hWd hij).mono (hU i) (hU j), key _ N' ?_, fun s hs => key s N (hself s hs)⟩
  have := hfull.reindex (Equiv.sigmaCongrLeft (β := fun i => Fin (P i).numEdges × Bool)
    (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i))
  exact this

end Clasper
