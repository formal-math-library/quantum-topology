/-
Isolated flows climb the hierarchy of a taut piece of a closed three-manifold.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.Descent
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Extend
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Step.Parent
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Step.SaddleFlow
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Step.Slab

/-!
# Isolated flows of taut pieces from those without stages

A piece in a closed manifold has an isolated flow as soon as the children of a sheet with reaching
rim have one.  So along the descent by good sheets, a taut piece in which chains of stages have
bounded length has one if the pieces without stages have.

## Main results

* `FarFloer.Sutured.TautFlow.hasIsolatedFlow_of_children_width`
* `FarFloer.Sutured.TautFlow.hasIsolatedFlow_of_children`
* `FarFloer.Sutured.TautFlow.hasIsolatedFlow_of_base`
-/

noncomputable section

open Set Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {P : Piece N}

/-- If the children of one admissible width of a sheet with reaching rim have isolated flows, so
does the parent. -/
theorem hasIsolatedFlow_of_children_width {φ : N → ℂ} {ε : ℝ} (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hr : P.HasReachingRim φ) (hf : P.filled = ∅)
    (hε : P.IsAdmissibleWidth φ ε)
    (H : ∀ Q, P.IsChildOfWidth φ ε Q → HasIsolatedFlow o Q.height Q.sign) :
    HasIsolatedFlow o P.height P.sign :=
  Piece.hasIsolatedFlow_of_slabPiece (R := Piece.HasSlabFlow o)
    (fun hψ hm hr _ => hψ.exists_vanishingPattern o hm hr)
    (fun hψ hm hf hv hvS hvR G hG => Piece.exists_hasSlabFlow
      (fun T hψ _ _ hS hinv G hexact hG => Piece.exists_slabExtension T hψ hS hinv G hexact hG)
      hψ hm hf hv hvS hvR G hG)
    (fun _ _ h => h.hasIsolatedFlow) hφ hm hr hf hε H

/-- If the children of a sheet with reaching rim have isolated flows, so does the parent. -/
theorem hasIsolatedFlow_of_children {φ : N → ℂ} (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hr : P.HasReachingRim φ) (hf : P.filled = ∅)
    (H : ∀ Q, P.IsChild φ Q → HasIsolatedFlow o Q.height Q.sign) :
    HasIsolatedFlow o P.height P.sign := by
  obtain ⟨ε, -, hε⟩ := hφ.exists_isAdmissibleWidth one_pos
  exact hasIsolatedFlow_of_children_width hφ hm hr hf hε fun Q hQ => H Q ⟨ε, hQ⟩

/-- A taut piece with bounded chains of stages has an isolated flow if those without stages
have. -/
theorem hasIsolatedFlow_of_base (hP : P.IsTaut) (hE : P.HasEdgeSutures) (hf : P.filled = ∅)
    (hne : P.side ≠ univ) (hr : Canon.Chartwise.DiscsRetreat univ P.side)
    (hL : ∃ L, ∀ n, P.HasChain n → n ≤ L)
    (base : ∀ Q : Piece N, Q.IsTaut → Q.HasEdgeSutures → Q.filled = ∅ → Q.side ≠ univ →
      Canon.Chartwise.DiscsRetreat univ Q.side → (∀ n, ¬ Q.HasChain n) →
        HasIsolatedFlow o Q.height Q.sign) :
    HasIsolatedFlow o P.height P.sign := by
  obtain ⟨L, hL⟩ := hL
  suffices H : ∀ (m : ℕ) (P : Piece N), P.IsTaut → P.HasEdgeSutures → P.filled = ∅ →
      P.side ≠ univ → Canon.Chartwise.DiscsRetreat univ P.side →
      (∀ n, P.HasChain n → n < m) → HasIsolatedFlow o P.height P.sign from
    H (L + 1) P hP hE hf hne hr fun n hn => Nat.lt_succ_of_le (hL n hn)
  intro m
  induction m with
  | zero =>
    exact fun P hP hE hf hne hr hm =>
      base P hP hE hf hne hr fun n hn => (Nat.not_lt_zero n) (hm n hn)
  | succ m ih =>
    intro P hP hE hf hne hr hm
    by_cases hch : ∃ n, P.HasChain n
    · obtain ⟨n, hn⟩ := hch
      obtain ⟨φ, hgood, -, -, hreach, hchild⟩ :=
        Piece.exists_descending_sheet o.toOther hP hE hf hr hne hn
      refine hasIsolatedFlow_of_children hgood.1 hgood.2.1 hreach hf fun Q hQ => ?_
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hchild Q hQ
      exact ih Q h1 h2 h3 h5 h4 fun k hk => Nat.lt_of_succ_lt_succ (hm _ (h6 k hk))
    · exact base P hP hE hf hne hr (not_exists.1 hch)

end FarFloer.Sutured.TautFlow

end
