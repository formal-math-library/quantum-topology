/-
Placed diagrams reach the side of every node.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Joined
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.Down
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.FreeStabilised

/-!
# Placed diagrams along flows and bends

The low sides of any two nodes are joined by flows and bends.  A free stabilisation gives a placed
diagram two pairs, and then steps follow every flow and every bend in both directions, so a placed
diagram leads to one placed at the low side of any node for an isotopic link.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_leadsTo_lowSide`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV Bridge.Stable

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- Joined nodes are reached together. -/
theorem reaches_iff_of_eqvGen [ConnectedSpace M.carrier] {st : OnComponents r}
    (hcomp : Surjective st.2.2)
    {N N' : SplittingNode M} (h : Relation.EqvGen IsBendEdge N N') :
    Reaches st L N.middle.lowSide ↔ Reaches st L N'.middle.lowSide := by
  induction h with
  | rel N N' hs =>
    rcases hs with hflow | ⟨V, hb, hflow⟩
    · exact ⟨fun h => h.of_isFlowMovable hflow, fun h => h.of_isFlowMovable hflow.symm⟩
    · exact ⟨fun h => (h.of_isBend hb).of_isFlowMovable hflow,
        fun h => (h.of_isFlowMovable hflow.symm).of_isBend_symm hcomp hb⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A free stabilisation gives a placed diagram two pairs. -/
theorem LinkPointed.IsPlacedFor.reaches_self (h : P.IsPlacedFor L comp U e) :
    Reaches ⟨k, P, comp⟩ L U := by
  obtain ⟨hk, hz⟩ := h.pos_and_notMem
  set i : Fin k := ⟨0, hk⟩
  obtain ⟨W, hW, hfree⟩ := h.exists_freeStabilised i
  obtain ⟨ψ, O, hψ, hψW⟩ := BP.IsFreeDisc.exists_within P.D (finite_range P.z) (hz i)
    (fun hm => by
      obtain ⟨j, hj⟩ := P.range_w.ge hm
      exact h.w_ne_z j i hj) hW
  obtain ⟨L', hL, hP⟩ := hfree ψ O hψ hψW
  exact ⟨k + 1, _, _, L', e, by omega,
    .single (.free (P.isFreeStep_freeStabilised i hψ)), hL, hP⟩

/-- **Placed diagrams reach every node.**  Steps lead from a placed diagram to one placed at the
low side of any node for an isotopic link. -/
theorem LinkPointed.IsPlacedFor.exists_leadsTo_lowSide [ConnectedSpace M.carrier]
    (h : P.IsPlacedFor L comp U e) (hcomp : Surjective comp) (N : SplittingNode M) :
    ∃ (k' : ℕ) (Q : LinkPointed k') (comp' : Fin k' → Fin r) (L' : Knot.Link (𝓡 3) M.carrier r)
      (e' : Q.D.Surface → M.carrier),
      LeadsTo ⟨k, P, comp⟩ ⟨k', Q, comp'⟩ ∧ L.IsotopicB L' ∧
        Q.IsPlacedFor L' comp' N.middle.lowSide e' := by
  obtain ⟨A, hA⟩ := h.isSide
  obtain ⟨k', Q, comp', L', e', -, hst, hL, hQ⟩ :=
    (reaches_iff_of_eqvGen hcomp (eqvGen_isBendEdge A N)).1
      (h.reaches_self.of_isFlowMovable hA.symm)
  exact ⟨k', Q, comp', L', e', hst, hL, hQ⟩

end FloerAnalysis.Link

end
