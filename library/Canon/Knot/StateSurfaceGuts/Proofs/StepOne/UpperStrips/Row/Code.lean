/-
The slots of a code of a closed row of tangles.
-/
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Tangle.Certificate
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.StateMap
import Canon.Lemmas.Diagram.Iso
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Sides
import Canon.Lemmas.Diagram.Montesinos.RowEdges

/-!
# The code of a closed row of tangles

In the code of a diagram that is the closure of a row of tangles, the four slots of a crossing are
those of the crossing in its tangle, possibly turned by half a turn, and every edge is an arc of
one tangle or joins two neighbours at their ends.

## Main definitions

* `SkeinStructure.Guts.UpperTangle.RowCode`: the slots of a code at the crossings of a row.

## Main results

* `SkeinStructure.Guts.UpperTangle.nonempty_rowCode`: a relabelled closure of a row has such slots.
-/

namespace SkeinStructure.Guts.UpperTangle

open Diagram Sum Montesinos Canon Canon.UnorientedDiagram

/-- A code whose crossings and edges are those of a closed row of tangles. -/
structure RowCode (D : Canon.UnorientedDiagram) {n : ℕ} (X : Fin (n + 1) → TangleB.PD 2 2) where
  /-- The crossing of a crossing of a tangle. -/
  crossing : ∀ k, Fin (X k).numCrossings → Fin D.numCrossings
  /-- The slot there of the slot `0`. -/
  turn : ∀ k, Fin (X k).numCrossings → Fin 4
  /-- It is an under slot. -/
  turn_cases : ∀ k c, turn k c = 0 ∨ turn k c = 2
  /-- Every crossing is that of one crossing of one tangle. -/
  bijective : Function.Bijective fun p : Σ k, Fin (X k).numCrossings => crossing p.1 p.2
  /-- An arc inside a tangle is an edge. -/
  inner : ∀ k c j c' j', (X k).edge (slot (X k) c j) = slot (X k) c' j' →
    D.edge (crossing k c, turn k c + (ZMod.finEquiv 4).symm j) =
      (crossing k c', turn k c' + (ZMod.finEquiv 4).symm j')
  /-- The right ends of a tangle are joined to the left ends of the next. -/
  join : ∀ k c j z z', (z = endNE ∧ z' = endNW ∨ z = endSE ∧ z' = endSW) →
    (X k).edge (slot (X k) c j) = inr z → ∀ c' j',
      (X (k + 1)).edge (inr z') = slot (X (k + 1)) c' j' →
        D.edge (crossing k c, turn k c + (ZMod.finEquiv 4).symm j) =
          (crossing _ c', turn _ c' + (ZMod.finEquiv 4).symm j')

namespace RowCode

variable {D : Canon.UnorientedDiagram} {n : ℕ} {X : Fin (n + 1) → TangleB.PD 2 2} (W : RowCode D X)
  (k : Fin (n + 1)) (c : Fin (X k).numCrossings) (j : ZMod 4)

/-- The slot of a slot. -/
def slotAt : Fin D.numCrossings × Fin 4 :=
  (W.crossing k c, W.turn k c + (ZMod.finEquiv 4).symm j)

/-- The slots that face their bands are the odd ones. -/
theorem facesBand_slotAt : D.FacesBand (W.slotAt k c j) ↔ j = 1 ∨ j = 3 := by
  show W.turn k c + _ = 1 ∨ W.turn k c + _ = 3 ↔ _
  rcases W.turn_cases k c with h | h <;> rw [h] <;> revert j <;> decide

/-- A turn to the slot before. -/
theorem slotAt_sub_one :
    W.slotAt k c (j - 1) = ((W.slotAt k c j).1, (W.slotAt k c j).2 - 1) :=
  Prod.ext rfl (by
    show W.turn k c + _ = W.turn k c + _ - 1
    rcases W.turn_cases k c with h | h <;> rw [h] <;> revert j <;> decide)

/-- The opposite slot. -/
theorem slotAt_add_two :
    W.slotAt k c (j + 2) = ((W.slotAt k c j).1, (W.slotAt k c j).2 + 2) :=
  Prod.ext rfl (by
    show W.turn k c + _ = W.turn k c + _ + 2
    rcases W.turn_cases k c with h | h <;> rw [h] <;> revert j <;> decide)

/-- Across the band. -/
theorem arcPartner_true_slotAt :
    D.arcPartner true (W.slotAt k c j) = W.slotAt k c (3 - j) := by
  rw [slotAt, arcPartner_true_apply]
  refine Prod.ext rfl ?_
  show ![3, 2, 1, 0] (W.turn k c + _) = W.turn k c + _
  rcases W.turn_cases k c with h | h <;> rw [h] <;> revert j <;> decide

/-- Along the arc. -/
theorem arcPartner_false_slotAt :
    D.arcPartner false (W.slotAt k c j) =
      W.slotAt k c (if j = 0 then 1 else if j = 1 then 0 else if j = 2 then 3 else 2) := by
  rw [slotAt, arcPartner_false_apply]
  refine Prod.ext rfl ?_
  show ![1, 0, 3, 2] (W.turn k c + _) = W.turn k c + _
  rcases W.turn_cases k c with h | h <;> rw [h] <;> revert j <;> decide

/-- Every slot is that of one slot of one tangle. -/
theorem existsUnique_slotAt (x : Fin D.numCrossings × Fin 4) :
    ∃! p : Σ k, Fin (X k).numCrossings × ZMod 4, W.slotAt p.1 p.2.1 p.2.2 = x := by
  obtain ⟨a, s⟩ := x
  obtain ⟨⟨k, c⟩, hc⟩ := W.bijective.2 a
  refine ⟨⟨k, c, ZMod.finEquiv 4 (s - W.turn k c)⟩, Prod.ext hc (by simp [slotAt]), ?_⟩
  rintro ⟨k', c', j'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨rfl, hcc⟩ := Sigma.mk.inj_iff.1
    (W.bijective.1 (a₁ := ⟨k', c'⟩) (a₂ := ⟨k, c⟩) (h₁.trans hc.symm))
  obtain rfl : c' = c := eq_of_heq hcc
  have hs : s = W.turn k' c' + (ZMod.finEquiv 4).symm j' := h₂.symm
  have : j' = ZMod.finEquiv 4 (s - W.turn k' c') := by simp [hs]
  rw [this]

end RowCode

/-- The slots of a tangle are turns of its slot `0`. -/
theorem slotIndex_eq (b : Bool) (j : ZMod 4) : slotIndex b j = slotIndex b 0 + j := by
  cases b <;> simp [slotIndex, add_comm]

/-- **A relabelled closure of a row of linked tangles has the slots of the row.** -/
theorem nonempty_rowCode {n : ℕ} (X : Fin (n + 1) → TangleB.PD 2 2) (hX : ∀ k, IsLinked (X k))
    {P : PD} (o : P.Orientation)
    (h : (numerator ((List.ofFn X).foldr tangleSum zeroTangle)).Iso P) :
    Nonempty (RowCode (P.toLinkDiagram o).toUnorientedDiagram X) := by
  obtain ⟨ρ, hρ⟩ := exists_isClosedRow X hX
  obtain ⟨e, r, hv⟩ := (PD.iso_iff _ _).1 h
  generalize numerator ((List.ofFn X).foldr tangleSum zeroTangle) = P' at ρ hρ e r hv
  let t : ∀ k, Fin (X k).numCrossings → Fin 4 := fun k c => (ZMod.finEquiv 4).symm
    (slotIndex ((X k).oddOver c) 0 + r (ρ k c) - P.underInPos o (e (ρ k c)))
  have key : ∀ k c j, P.slotDart o (e (ρ k c), t k c + (ZMod.finEquiv 4).symm j) =
      hv.dartEquiv (ρ k c, slotIndex ((X k).oddOver c) j) := by
    intro k c j
    refine Prod.ext rfl ?_
    show P.underInPos o (e (ρ k c)) + ZMod.finEquiv 4 (t k c + _) = _ + r (ρ k c)
    simp only [t, map_add, RingEquiv.apply_symm_apply, slotIndex_eq _ j]
    ring
  have hedge : ∀ k c j k' c' j',
      P'.edge (ρ k c, slotIndex ((X k).oddOver c) j) = (ρ k' c', slotIndex ((X k').oddOver c') j') →
        (P.toLinkDiagram o).toUnorientedDiagram.edge
            (e (ρ k c), t k c + (ZMod.finEquiv 4).symm j) =
          (e (ρ k' c'), t k' c' + (ZMod.finEquiv 4).symm j') := by
    intro k c j k' c' j' hp
    refine (P.slotDart o).injective ((P.slotDart_toLinkDiagram_edge o _).trans ?_)
    exact (congrArg P.edge (key k c j)).trans ((hv.edge_dartEquiv _).trans
      ((congrArg hv.dartEquiv hp).trans (key k' c' j').symm))
  refine ⟨⟨fun k c => e (ρ k c), t, fun k c => ?_, e.bijective.comp hρ.bijective, ?_, ?_⟩⟩
  · have hk := key k c 0
    simp only [map_zero, add_zero] at hk
    have hover := congrArg P.isOver hk
    rw [P.isOver_slotDart, hv.isOver_dartEquiv, P'.isOver_eq, hρ.oddOver] at hover
    have key' : ∀ (s : Fin 4) (b : Bool),
        decide (s = 1 ∨ s = 3) = (decide (slotIndex b 0 = 1 ∨ slotIndex b 0 = 3) == b) →
          s = 0 ∨ s = 2 := by
      decide
    exact key' _ _ hover
  · exact fun k c j c' j' he => hedge k c j k c' j' (hρ.inner k c _ c' _ he)
  · exact fun k c j z z' hz he c' j' he' => hedge k c j _ c' j' (hρ.join k c _ z z' hz he c' _ he')

end SkeinStructure.Guts.UpperTangle
