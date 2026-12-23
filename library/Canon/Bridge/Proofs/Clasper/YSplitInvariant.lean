/-
Finite type invariants and Y_n-equivalence, over the split of a surgery of degree n.
-/
import Canon.Bridge.Proofs.Clasper.YSplit
import Canon.Lemmas.Clasper.NodeSplitFiltration

/-!
# Finite type invariants do not separate `Y_n`-equivalent manifolds

## Main results

* `Clasper.yEquivalent_invariant_eq_of_models`: given the translation of claspers between star
  charts and the charts of the other part of the library, `Y_n`-equivalent manifolds are `Y_1`-equivalent and
  have equal invariants of degree less than `n`.
-/

open Set
open scoped Manifold ContDiff

universe u

namespace Clasper

/-- Given the translations between the two models of claspers, manifolds which are
`Y_n`-equivalent are `Y_1`-equivalent and are not separated by invariants of degree less than
`n`. -/
theorem yEquivalent_invariant_eq_of_models
    (hforth : ∀ (k : ℕ) (N N' : BordismB.ClosedOrientedManifold 3),
      IsYSurgery k N N' → Canon.IsYSurgery k N.toOther N'.toOther)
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
    {A : Type u} [AddCommGroup A] (n : ℕ) (hn : 1 ≤ n)
    (M M' : BordismB.ClosedOrientedManifold 3) (h : YEquivalent n M M') :
    ∃ h₁ : YEquivalent 1 M M',
      ∀ (d : ℕ) (v : FreeAbelianGroup (YClass M) →+ A), d < n → IsYInvariantOfDegree M d v →
        v (FreeAbelianGroup.of (YClass.mk M M (Relation.EqvGen.refl M))) =
          v (FreeAbelianGroup.of (YClass.mk M M' h₁)) := by
  have key : ∀ N N', YEquivalent n N N' → YEquivalent 1 N N' ∧
      ∀ (hN : YEquivalent 1 M N) (hN' : YEquivalent 1 M N') (m : ℕ), m ≤ n →
        FreeAbelianGroup.of (YClass.mk M N hN) - FreeAbelianGroup.of (YClass.mk M N' hN') ∈
          yFiltration M m := by
    intro N N' hNN'
    induction hNN' with
    | rel N N' hr =>
      rcases hr with hs | hd
      · obtain ⟨S, U, κ, hS, hU, hfull, hself⟩ := exists_nodeSplit hback (hforth n N N' hs)
        exact ⟨yEquivalent_one_of_nodeSplit hn hS hU hfull hself,
          fun hN hN' m hm => sub_mem_yFiltration_of_nodeSplit hS hU hfull hself hN hN' hm⟩
      · refine ⟨.of_diffeomorphic 1 hd, fun hN hN' m _ => ?_⟩
        rw [(YClass.mk_eq_mk_iff (h := hN) (h' := hN')).2 hd, sub_self]
        exact zero_mem _
    | refl N =>
      exact ⟨.refl 1 N, fun hN hN' m _ => by
        rw [show YClass.mk M N hN = YClass.mk M N hN' from rfl, sub_self]; exact zero_mem _⟩
    | symm N N' _ ih =>
      exact ⟨ih.1.symm, fun hN hN' m hm => by simpa using neg_mem (ih.2 hN' hN m hm)⟩
    | trans N N' N'' _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun hN hN'' m hm => ?_⟩
      have hN' : YEquivalent 1 M N' := hN.trans ih.1
      simpa using add_mem (ih.2 hN hN' m hm) (ih'.2 hN' hN'' m hm)
  obtain ⟨h₁, hmem⟩ := key M M' h
  refine ⟨h₁, fun d v hd hv => ?_⟩
  exact sub_eq_zero.1 ((map_sub v _ _).symm.trans (hv _ (hmem (.refl 1 M) h₁ (d + 1) hd)))

end Clasper
