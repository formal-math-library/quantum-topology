import Canon.Diagram.Circle
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.CircleQuotient

/-!
# The type of circles of a state has `numCircles` elements

`Canon.Diagram.Basic` counts the circles of a state through the cycles of a permutation, and
`Canon.Diagram.Circle` provides them as a finite type.  The two agree.

* `Diagram.PD.card_circle`: the number of elements of `D.Circle s` is `D.numCircles s`.
* `Diagram.PD.one_le_numCircles`: a diagram with at least one component has at least one circle
  in every state.
* `Diagram.PD.numComponents_eq_zero_iff`: a diagram has no component exactly when it has neither
  crossings nor loops.
-/

namespace Diagram

namespace PD

/-- The circles of a state, as a finite type, are as many as `numCircles` counts. -/
theorem card_circle (D : PD) (s : D.State) : Fintype.card (D.Circle s) = D.numCircles s := by
  have hsetoid : D.circleSetoid s = StateCircles.circleSetoid D.edge (D.smooth s) := by
    ext x y
    exact InvolutionPair.circleRel_iff_eqvGen (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
      (fun d => D.smooth_involutive s d) x y
  have h1 : Fintype.card (D.Circle s) =
      Fintype.card (Quotient (D.circleSetoid s)) + D.loops := by
    have h : Fintype.card (D.Circle s) =
        Fintype.card (Quotient (D.circleSetoid s) ⊕ Fin D.loops) :=
      Fintype.card_congr (D.circleEquivQuotient s)
    rw [h, Fintype.card_sum, Fintype.card_fin]
  rw [h1, numCircles_eq, StateCircles.numCircles, ← hsetoid, Nat.card_eq_fintype_card]

/-- A diagram with a crossing has at least one circle in every state. -/
theorem one_le_numCircles_of_crossing (D : PD) (s : D.State) (c : D.Crossing) :
    1 ≤ D.numCircles s := by
  rw [← card_circle]
  exact Fintype.card_pos_iff.mpr ⟨D.dartCircle s (c, 0)⟩

/-- A diagram without crossings has as many components as loops. -/
theorem numComponents_of_numCrossings_eq_zero (D : PD) (h : D.numCrossings = 0) :
    D.numComponentsB = D.loops := by
  have hempty : IsEmpty D.Dart := by
    have : IsEmpty D.Crossing := by
      unfold Crossing
      rw [h]
      infer_instance
    infer_instance
  rw [numComponents_eq, StateCircles.numCircles]
  have : IsEmpty (Quotient (StateCircles.circleSetoid D.edge D.opp)) :=
    ⟨fun q => Quotient.inductionOn q fun d => hempty.false d⟩
  simp

/-- A diagram with at least one component has at least one circle in every state. -/
theorem one_le_numCircles (D : PD) (h : 0 < D.numComponentsB) (s : D.State) :
    1 ≤ D.numCircles s := by
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | hpos
  · rw [numComponents_of_numCrossings_eq_zero D h0] at h
    unfold numCircles
    omega
  · exact D.one_le_numCircles_of_crossing s ⟨0, hpos⟩

/-- A diagram has no component exactly when it has neither crossings nor loops. -/
theorem numComponents_eq_zero_iff (D : PD) :
    D.numComponentsB = 0 ↔ D.numCrossings = 0 ∧ D.loops = 0 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos D.numCrossings with h0 | hpos
    · exact ⟨h0, by rw [← numComponents_of_numCrossings_eq_zero D h0]; exact h⟩
    · exfalso
      rw [numComponents_eq, StateCircles.numCircles] at h
      have hne : Nonempty (Quotient (StateCircles.circleSetoid D.edge D.opp)) :=
        ⟨Quotient.mk _ ((⟨0, hpos⟩ : D.Crossing), 0)⟩
      have := Nat.card_pos (α := Quotient (StateCircles.circleSetoid D.edge D.opp))
      omega
  · rintro ⟨h0, hl⟩
    rw [numComponents_of_numCrossings_eq_zero D h0, hl]

end PD

end Diagram
