/-
The induction from no two odd parts down the hierarchy of a taut piece.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Ball
import Canon.KnotFloer.Proofs.Fibred.OppositeClasses
import Canon.KnotFloer.Proofs.Fibred.TwoPartsDescent

/-!
# Induction for pieces without two odd parts

Isolated flows pass back along every good sheet with reaching rim, and two odd parts of a child
give two of its piece.  So a property of the pieces without two odd parts holds of a taut piece
without two if it holds of balls and passes back along product sheets and pairs of sheets of
opposite classes, where all children may be assumed to have isolated flows and the property.

## Main results

* `FarFloer.FibredDetection.property_of_not_hasTwoParts`
-/

noncomputable section

open Set Metric Function Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {o : Manifold.Orientation (𝓡 3) SphereThree}

/-- The children of a sheet with reaching rim give the piece an isolated flow. -/
theorem hasIsolatedFlow_of_children {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε : ℝ}
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hr : P.HasReachingRim φ)
    (hε : P.IsAdmissibleWidth φ ε)
    (H : ∀ P', P.IsChildOfWidth φ ε P' → HasIsolatedFlow o P'.height P'.sign) :
    HasIsolatedFlow o P.height P.sign :=
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  (transfers_cut_parent hφ hm hr hε).hasIsolatedFlow (.cut hφ hε H)

/-- **Induction without two parts.** Let `P₀` be a taut piece in the three-sphere with connected
edge, a suture, nothing to fill and no two odd parts.  A property holds of `P₀` if it holds of the
balls with one suture among its stages and passes to a stage without two odd parts from all
children of a product sheet, and from all children of two good sheets of opposite classes, both
with reaching rims. -/
theorem property_of_not_hasTwoParts {P₀ : Piece SphereThree} {C : Piece SphereThree → Prop}
    (h₀ : P₀.IsTaut) (hE₀ : IsConnected P₀.edge) (hs₀ : P₀.sutures.Nonempty)
    (hf₀ : P₀.filled = ∅)
    (hproduct : ∀ P φ ε, IsStage P₀ P → P.IsTaut → P.filled = ∅ →
      ¬ HasTwoParts o P.height P.sign → IsGoodSheet P φ → IsProductSheet P φ →
      P.HasReachingRim φ → P.IsAdmissibleWidth φ ε →
      (∀ P', P.IsChildOfWidth φ ε P' → HasIsolatedFlow o P'.height P'.sign ∧ C P') → C P)
    (hpair : ∀ P φ ψ ε η, IsStage P₀ P → P.IsTaut → P.filled = ∅ →
      ¬ HasTwoParts o P.height P.sign → IsGoodSheet P φ → IsGoodSheet P ψ →
      P.HasReachingRim φ → P.HasReachingRim ψ → ¬ IsNullSheet P φ → ¬ IsNullSheet P ψ →
      IsNullSheet P (φ * ψ) → P.IsAdmissibleWidth φ ε → P.IsAdmissibleWidth ψ η →
      (∀ P', P.IsChildOfWidth φ ε P' → HasIsolatedFlow o P'.height P'.sign ∧ C P') →
      (∀ P', P.IsChildOfWidth ψ η P' → HasIsolatedFlow o P'.height P'.sign ∧ C P') → C P)
    (hball : ∀ P, IsStage P₀ P → P.IsTaut →
      Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → IsConnected P.sutures →
        C P)
    (h : ¬ HasTwoParts o P₀.height P₀.sign) :
    HasIsolatedFlow o P₀.height P₀.sign ∧ C P₀ := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  let D : Piece SphereThree → Prop := fun P =>
    HasIsolatedFlow o P.height P.sign ∧ (¬ HasTwoParts o P.height P.sign → C P)
  suffices hD : D P₀ from ⟨hD.1, hD.2 h⟩
  refine property_of_hierarchy_oppositeClasses (C := D) h₀ hE₀ hs₀ hf₀ ?_ ?_ ?_
  · intro P φ ε hP ht hg hp hr hε H
    refine ⟨hasIsolatedFlow_of_children hg.1 hg.2.1 hr hε fun P' hP' => (H P' hP').1, fun hno => ?_⟩
    exact hproduct P φ ε hP ht (hP.filled_eq_empty hf₀) hno hg hp hr hε fun P' hP' =>
      ⟨(H P' hP').1, (H P' hP').2 fun h2 => hno
        (hasTwoParts_of_child hg.1 hg.2.1 hr hP' (fun P'' h'' => (H P'' h'').1) h2)⟩
  · intro P φ ψ ε η hP ht hg hg' hr hr' hne hne' hnull hε hη H H'
    refine ⟨hasIsolatedFlow_of_children hg.1 hg.2.1 hr hε fun P' hP' => (H P' hP').1, fun hno => ?_⟩
    exact hpair P φ ψ ε η hP ht (hP.filled_eq_empty hf₀) hno hg hg' hr hr' hne hne' hnull hε hη
      (fun P' hP' => ⟨(H P' hP').1, (H P' hP').2 fun h2 => hno
        (hasTwoParts_of_child hg.1 hg.2.1 hr hP' (fun P'' h'' => (H P'' h'').1) h2)⟩)
      (fun P' hP' => ⟨(H' P' hP').1, (H' P' hP').2 fun h2 => hno
        (hasTwoParts_of_child hg'.1 hg'.2.1 hr' hP' (fun P'' h'' => (H' P'' h'').1) h2)⟩)
  · intro P hP ht he hc
    exact ⟨P.hasIsolatedFlow_of_ball ht he hc, fun _ => hball P hP ht he hc⟩

end FarFloer.FibredDetection
