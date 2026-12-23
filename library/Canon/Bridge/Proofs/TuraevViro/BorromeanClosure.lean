/-
The closure diagram of `(σ₁⁻¹ σ₂)³` is a zero-framed diagram of the Borromean rings.
-/
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.TuraevViro.BorromeanBracket
import Canon.Lemmas.Braid.ClosedBraid.BorromeanRings
import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram

/-!
# A diagram of the Borromean rings

The closure of the pure word `(σ₁⁻¹ σ₂)³` draws the three graphs `Knot.borromeanGraph`, which
form the Borromean rings. At each of its crossings two different strands meet, so the blackboard
framing numbers vanish.

## Main results

* `Canon.Borromean.not_componentSetoid_word`: no crossing of the closure is a self-crossing.
* `Canon.Borromean.exists_representsFramed_borromeanGraph`: the zero-framed diagram.
-/

noncomputable section

open scoped Manifold

namespace Canon.Borromean

open BraidWord BraidGroup RankOneBridge

/-- No crossing of the closure is a crossing of a component with itself. -/
theorem not_componentSetoid_word (c : Fin word.closureDiagram.numCrossings) :
    ¬ word.closureDiagram.componentSetoid (c, 0) (c, 1) := by
  intro h
  have e01 : word.closureDiagram.componentOf (c, 0) = word.closureDiagram.componentOf (c, 1) :=
    UnorientedDiagram.componentOf_eq_iff _ |>.2 h
  have e03 : word.closureDiagram.componentOf (c, 3) = word.closureDiagram.componentOf (c, 1) := by
    rw [← word.closureDiagram.componentOf_opposite (c, 1)]
    rfl
  have hv : word.closureDiagram.componentAt (c, false) =
      word.closureDiagram.componentAt (c, true) := by
    show word.closureDiagram.componentOf (c, 0) = word.closureDiagram.componentOf
      (c, if word.closureDiagram.isPositive c then 3 else 1)
    cases word.closureDiagram.isPositive c
    · exact e01
    · exact e01.trans e03.symm
  change Fin word.length at c
  have ht : visitTop word (c, false) = visitTop word (c, true) :=
    axisEquiv.injective ((componentAt_eq_axisComponent isTouched_word (c, false)).symm.trans
      (hv.trans (componentAt_eq_axisComponent isTouched_word (c, true))))
  revert ht
  fin_cases c <;> decide

/-- **The closure of `(σ₁⁻¹ σ₂)³` is a zero-framed diagram of the Borromean rings**
`Knot.borromeanGraph` (see `Knot.isBorromeanRings_borromeanGraph`). -/
theorem exists_representsFramed_borromeanGraph :
    ∃ F : SpatialFramedLink, F.toLink = Knot.borromeanGraph.toPeriodOne ∧
      (∀ i, F.framingNumber i = 0) ∧ word.closureDiagram.RepresentsFramed F := by
  obtain ⟨L', hiso, hproj⟩ :=
    Braid.ClosedBraid.isClosure_borromeanGraph.closureDiagram_represents
  obtain ⟨G, hG, hFG⟩ :=
    (L'.blackboard hproj.1.immersed).exists_isIsotopic_toLink_eq hiso.symm
  refine ⟨G, hG, fun i => ?_, L', hproj, hFG⟩
  obtain ⟨e, he⟩ := hFG.exists_framingNumber_eq
  obtain ⟨comp, hmix, hfr⟩ := hproj.exists_framingNumber_blackboard
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [he]
  refine (hfr j).trans (Finset.sum_eq_zero fun c _ => if_neg fun h =>
    not_componentSetoid_word c ((hmix c).2 (h.2.trans h.1.symm)))

end Canon.Borromean

end
