/-
Linking numbers of the components of a code that draws a link.
-/
import Canon.Bridge.Proofs.Surgery.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ComponentVisits

/-!
# Linking numbers of a marked code

## Main results

* `Diagram.PD.IsMarking.linking_eq_linkingNumber`: the linking numbers of the components of a code
  that draws a link are those of the link.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Diagram.PD

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ}

/-- The linking numbers of the components of a code that draws a link are the linking numbers of
the link. -/
theorem IsMarking.linking_eq_linkingNumber (hm : P.IsMarking o D comp par) (hD : D.IsProjectionOf K)
    (e : P.Component ≃ Fin n) (he : ∀ d, e (P.componentOf d) = comp d) {a b : P.Component}
    (hab : a ≠ b) :
    P.linking o a b = K.toPeriodOne.linkingNumber (i := e a) (j := e b) (e.injective.ne hab) := by
  obtain ⟨V, hcomp⟩ := hm.exists_visits_toLinkDiagram hD
  let strand : Fin P.numCrossings × Bool → Fin n × ℝ := V.strand
  refine Eq.trans ?_ (V.linkingNumber_eq_sum_sign (e.injective.ne hab)).symm
  rw [linking, Finset.sum_filter]
  refine Finset.sum_congr rfl fun (c : P.Crossing) _ => ?_
  have ho : ∀ s : Bool, (strand (c, s)).1 =
      e (P.componentOf (c, if (s == P.oddOver c) then 1 else 0)) := fun s => by
    rw [he, ← hcomp]
    congr 3
    show s = P.isOver (c, _)
    rw [P.isOver_eq]
    cases s <;> cases P.oddOver c <;> decide
  have hiff : (strand (c, true)).1 = e a ∧ (strand (c, false)).1 = e b ↔
      P.overComponent c = a ∧ P.underComponent c = b := by
    rw [ho, ho, e.apply_eq_iff_eq, e.apply_eq_iff_eq, overComponent, underComponent]
    cases P.oddOver c <;> rfl
  by_cases hc : P.overComponent c = a ∧ P.underComponent c = b
  · rw [if_pos hc]
    exact (if_pos (hiff.2 hc)).symm
  · rw [if_neg hc]
    exact (if_neg (mt hiff.1 hc)).symm

end Diagram.PD
