import Canon.LinkPoly.KauffmanBracket
import Canon.Lemmas.Diagram.CircleCount
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Value

/-!
# Codes of slots and codes of darts with the same picture

A code `Canon.UnorientedDiagram` numbers the four slots of each crossing anticlockwise with the
lower strand at `0` and `2`; a code `Diagram.PD` numbers the four darts anticlockwise and labels
them over or under. A matching of the slots with the darts that respects the edges, the turn round
a crossing and the upper strand says that the two codes draw one picture.

* `Diagram.PD.SlotMatch`: such a matching.
* `Diagram.PD.SlotMatch.numCircles_state`: the state circles agree.
* `Diagram.PD.SlotMatch.bracketAt_eq`: the Kauffman brackets agree.
-/

open LaurentPolynomial

noncomputable section

namespace Diagram.PD

/-- A bijection of the slots of an unoriented code `D` with the darts of `P` that carries edges to
arcs, the turn round a crossing to the quarter turn and the upper strand to the over strand, the
two codes having as many components without crossings. -/
structure SlotMatch (D : Canon.UnorientedDiagram) (P : PD) where
  /-- The dart of a slot. -/
  dart : Fin D.numCrossings × Fin 4 ≃ P.Dart
  /-- Edges go to arcs. -/
  dart_edge : ∀ x, dart (D.edge x) = P.edge (dart x)
  /-- The anticlockwise turn goes to the quarter turn. -/
  dart_turn : ∀ x, dart (D.turn x) = P.rot (dart x)
  /-- The upper strand goes to the over strand. -/
  isOver_one : ∀ c, P.isOver (dart (c, 1)) = true
  /-- The numbers of components without crossings agree. -/
  loops_eq : D.numFreeCircles = P.loops

namespace SlotMatch

variable {D : Canon.UnorientedDiagram} {P : PD} (M : SlotMatch D P)

/-- The crossing of `P` matched with a crossing of `D`, read off from its slot `0`. -/
def crossing (c : Fin D.numCrossings) : P.Crossing := (M.dart (c, 0)).1

/-- The darts of the four slots of a crossing are the four darts of one crossing, in their order. -/
theorem dart_eq (c : Fin D.numCrossings) (s : Fin 4) :
    M.dart (c, s) = (M.crossing c, (M.dart (c, 0)).2 + ((s : ℕ) : ZMod 4)) := by
  have step : ∀ s : Fin 4, M.dart (c, s + 1) = P.rot (M.dart (c, s)) := fun s => M.dart_turn (c, s)
  have h0 : M.dart (c, 0) = (M.crossing c, (M.dart (c, 0)).2) := rfl
  have key : ∀ f : Fin 4 → ZMod 4, (∀ s, f (s + 1) = f s + 1) →
      ∀ s, f s = f 0 + ((s : ℕ) : ZMod 4) := by
    intro f hf
    have h1 := hf 0
    have h2 := hf 1
    have h3 := hf 2
    simp only [zero_add] at h1
    rw [h1] at h2
    rw [show (1 : Fin 4) + 1 = 2 from rfl] at h2
    rw [h2, show (2 : Fin 4) + 1 = 3 from rfl] at h3
    intro s
    fin_cases s <;> simp [h1, h2, h3, add_assoc] <;> rfl
  have hc : ∀ s : Fin 4, (M.dart (c, s)).1 = M.crossing c := by
    have hs : ∀ s : Fin 4, (M.dart (c, s + 1)).1 = (M.dart (c, s)).1 := fun s => by rw [step]; rfl
    intro s
    fin_cases s
    · rfl
    · exact hs 0
    · exact (hs 1).trans (hs 0)
    · exact (hs 2).trans ((hs 1).trans (hs 0))
  exact Prod.ext (hc s) (key (fun s => (M.dart (c, s)).2) (fun s => by
    show (M.dart (c, s + 1)).2 = _
    rw [step]; rfl) s)

/-- The dart of a slot lies at the crossing of the slot. -/
theorem dart_fst (x : Fin D.numCrossings × Fin 4) : (M.dart x).1 = M.crossing x.1 := by
  rw [show x = (x.1, x.2) from rfl, M.dart_eq]

/-- Passing straight through goes to the opposite dart. -/
theorem dart_opposite (x : Fin D.numCrossings × Fin 4) :
    M.dart (D.opposite x) = P.opp (M.dart x) := by
  rw [← P.rot_rot, ← M.dart_turn, ← M.dart_turn]
  exact congrArg M.dart (Prod.ext rfl (by
    show x.2 + 2 = x.2 + 1 + 1
    rw [add_assoc]; rfl))

/-- A dart is over exactly at the slots `1` and `3`. -/
theorem isOver_dart (x : Fin D.numCrossings × Fin 4) :
    P.isOver (M.dart x) = decide (x.2 = 1 ∨ x.2 = 3) := by
  obtain ⟨c, s⟩ := x
  have h0 : P.isOver (M.dart (c, 0)) = false := by
    have h := P.isOver_rot (M.dart (c, 0)).1 (M.dart (c, 0)).2
    have e : M.dart (c, 1) = P.rot (M.dart (c, 0)) := M.dart_turn (c, 0)
    have h1 := M.isOver_one c
    rw [e] at h1
    simp only [PD.rot] at h1
    rw [h] at h1
    simpa using h1
  have step : ∀ s : Fin 4, P.isOver (M.dart (c, s + 1)) = !P.isOver (M.dart (c, s)) := fun s => by
    rw [show M.dart (c, s + 1) = P.rot (M.dart (c, s)) from M.dart_turn (c, s)]
    exact P.isOver_rot _ _
  have key : ∀ f : Fin 4 → Bool, f 0 = false → (∀ s, f (s + 1) = !f s) →
      ∀ s, f s = decide (s = 1 ∨ s = 3) := by decide
  exact key (fun s => P.isOver (M.dart (c, s))) h0 step s

/-- The crossings of the two codes are matched bijectively. -/
theorem crossing_bijective : Function.Bijective M.crossing := by
  refine ⟨fun c c' h => ?_, fun c' => ⟨(M.dart.symm (c', 0)).1, ?_⟩⟩
  · have h4 : ∀ i j : ZMod 4, ∃ s : Fin 4, i + ((s : ℕ) : ZMod 4) = j := by decide
    obtain ⟨s, hs⟩ := h4 (M.dart (c, 0)).2 (M.dart (c', 0)).2
    have e : M.dart (c, s) = M.dart (c', 0) := by
      rw [M.dart_eq c s, hs, h]; rfl
    exact congrArg Prod.fst (M.dart.injective e)
  · rw [← M.dart_fst, Equiv.apply_symm_apply]

/-- The crossings of the two codes, matched. -/
def crossingEquiv : Fin D.numCrossings ≃ P.Crossing :=
  Equiv.ofBijective _ M.crossing_bijective

/-- The state of `P` that smooths as the set `B` of crossings of `D` with the `B`-smoothing. -/
def state : Finset (Fin D.numCrossings) ≃ P.State where
  toFun B c := decide (M.crossingEquiv.symm c ∈ B)
  invFun s := Finset.univ.filter fun c => s (M.crossingEquiv c) = true
  left_inv B := by ext; simp
  right_inv s := by funext c; simp

/-- The matched state smooths a crossing by membership in the set. -/
theorem state_crossing (B : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    M.state B (M.crossing c) = decide (c ∈ B) := by
  show decide (M.crossingEquiv.symm (M.crossingEquiv c) ∈ B) = _
  rw [Equiv.symm_apply_apply]

/-- The smoothing arcs are carried to the smoothing arcs. -/
theorem dart_smoothPartner (B : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    M.dart (D.smoothPartner B x) = P.smooth (M.state B) (M.dart x) := by
  obtain ⟨c, s⟩ := x
  have h4 : ∀ s : Fin 4, ∀ b : Bool,
      (if b then (![3, 2, 1, 0] : Fin 4 → Fin 4) s else ![1, 0, 3, 2] s) =
        if decide (s = 1 ∨ s = 3) = b then s + 1 else s - 1 := by decide
  have hs : D.smoothPartner B (c, s) =
      if P.isOver (M.dart (c, s)) = M.state B (M.crossing c) then (c, s + 1) else (c, s - 1) := by
    rw [M.isOver_dart, M.state_crossing]
    have h := h4 s (decide (c ∈ B))
    simp only [decide_eq_true_eq] at h
    show (c, _) = _
    rw [h]
    split_ifs <;> rfl
  rw [hs, PD.smooth, M.dart_fst]
  have e1 : M.dart (c, s + 1) = P.rot (M.dart (c, s)) := M.dart_turn (c, s)
  have e2 : P.rot (M.dart (c, s - 1)) = M.dart (c, s) := by
    rw [← M.dart_turn]
    exact congrArg M.dart (Prod.ext rfl (sub_add_cancel s 1))
  split_ifs
  · rw [e1]; exact Prod.ext (M.dart_fst _) rfl
  · refine Prod.ext ((M.dart_fst _).trans rfl) ?_
    rw [← e2]
    exact (add_sub_cancel_right _ 1).symm

/-- The state circles of the two codes are as many. -/
theorem numCircles_state (B : Finset (Fin D.numCrossings)) :
    P.numCircles (M.state B) = D.stateCircles B := by
  rw [P.numCircles_eq, D.stateCircles_eq, M.loops_eq, StateCircles.numCircles]
  congr 1
  refine (Nat.card_congr (Quotient.congr M.dart fun a b => ?_)).symm
  constructor
  · intro h
    induction h with
    | rel x y h =>
      refine Relation.EqvGen.rel _ _ (h.imp ?_ ?_) <;> rintro rfl
      · exact M.dart_edge x
      · exact M.dart_smoothPartner B x
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ i1 i2 => exact i1.trans _ _ _ i2
  · intro h
    have key : ∀ u v, StateCircles.circleSetoid P.edge (P.smooth (M.state B)) u v →
        D.stateSetoid B (M.dart.symm u) (M.dart.symm v) := by
      intro u v h
      induction h with
      | rel x y h =>
        obtain ⟨x, rfl⟩ := M.dart.surjective x
        refine Relation.EqvGen.rel _ _ (h.imp ?_ ?_) <;> rintro rfl
        · rw [← M.dart_edge]; simp
        · rw [← M.dart_smoothPartner]; simp
      | refl x => exact Relation.EqvGen.refl _
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    simpa using key _ _ h

include M in
/-- **Codes with one picture have one Kauffman bracket.** -/
theorem bracketAt_eq {R : Type*} [CommRing R] (A : Rˣ) :
    LinkPoly.bracketAt A P = Canon.Skein.SpaceBracket.evalAt A D.kauffmanBracket := by
  have hn : P.numCrossings = D.numCrossings := by
    simpa using (Fintype.card_congr M.crossingEquiv).symm
  rw [Canon.UnorientedDiagram.kauffmanBracket, map_sum, LinkPoly.bracketAt,
    ← M.state.sum_comp]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hB : (Finset.univ.filter fun c => M.state B c = true) = B.image M.crossingEquiv := by
    ext c
    obtain ⟨c, rfl⟩ := M.crossingEquiv.surjective c
    simp [state]
  have hb : (Finset.univ.filter fun c => M.state B c = true).card = B.card := by
    rw [hB, Finset.card_image_of_injective _ M.crossingEquiv.injective]
  have ha : (Finset.univ.filter fun c => M.state B c = false).card + B.card = D.numCrossings := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P.Crossing))
      (fun c => M.state B c = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [M.numCircles_state, hb, map_mul, map_pow, Canon.Skein.SpaceBracket.evalAt_T]
  congr 1
  · rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
    congr 1
    omega
  · congr 1
    rw [Canon.circleValue, map_sub, map_neg, Canon.Skein.SpaceBracket.evalAt_T,
      Canon.Skein.SpaceBracket.evalAt_T, zpow_neg, ← inv_zpow, zpow_ofNat, zpow_ofNat,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

end SlotMatch

end Diagram.PD
