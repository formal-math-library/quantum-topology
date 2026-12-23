import Canon.Bridge.Proofs.Diagram.FlypeCurve
import Canon.Lemmas.Diagram.FlypeIso

/-!
# Flypes of codes of link diagrams in the two parts of the library

A flype of a connected reduced `Canon.UnorientedDiagram` is a flype of the code `Diagram.PD`
read from it, up to a relabelling.  The arcs of the flyped code are evaluated dart by dart and
compared with the edges of the closure of the first tangle, the second one turned over and the
crossing.

## Main results

* `Canon.FlypeRow.isFlype`: the flype of a row.
* `Canon.UnorientedDiagram.FlypeEquiv.flypeRelated`: flype equivalent connected reduced planar
  codes give flype-related codes.
-/

namespace Canon

open Sum UnorientedVirtualTangleDiagram

namespace FlypeRow


variable {A C : UnorientedVirtualTangleDiagram 4} {p : Bool}
variable (hN : (before A C p).IsPlanar)

theorem dartX_zero : ((crossMid hN, firstSlot p) : (code hN).Dart) = dartX hN 0 := rfl

/-- A dart of the code, as a slot after the flype. -/
def movedDart (d : (code hN).Dart) : Fin (after A C p).numCrossings × Fin 4 := moved d

theorem movedDart_dartA (z : Fin A.numCrossings × Fin 4) :
    movedDart hN (dartA hN z) = inA' A C p z :=
  moved_inA z

theorem movedDart_dartC (z : Fin C.numCrossings × Fin 4) :
    movedDart hN (dartC hN z) = inC' A C p z :=
  moved_inC z

theorem movedDart_dartX (i : Fin 4) : movedDart hN (dartX hN i) = atMid' A C p i :=
  moved_atMid i

variable (h : RowShape A C) (b : Bool)

/-- The arcs of the code after the flype, before the second tangle is turned over. -/
def flyped (d : (code hN).Dart) : (code hN).Dart :=
  (code hN).flypeEdge (crossMid hN) (firstSlot p) (pointR₁ hN) (pointR₂ hN) b d

/-- The arcs with the new crossing put on the two joins. -/
def inserted (x : (code hN).Dart ⊕ ZMod 4) : (code hN).Dart ⊕ ZMod 4 :=
  (code hN).flypeInsert (firstSlot p) (pointR₁ hN) (pointR₂ hN) b x

include h

theorem inserted_joins :
    inserted hN b (inl (pointR₁ hN)) = inr (firstSlot p + 3) ∧
    inserted hN b (inl (pointL₁ hN)) = inr (firstSlot p + 1) ∧
    inserted hN b (inl (pointR₂ hN)) = inr (firstSlot p) ∧
    inserted hN b (inl (pointL₂ hN)) = inr (firstSlot p + 2) ∧
    inserted hN b (inr (firstSlot p + 3)) = inl (pointR₁ hN) ∧
    inserted hN b (inr (firstSlot p + 1)) = inl (pointL₁ hN) ∧
    inserted hN b (inr (firstSlot p)) = inl (pointR₂ hN) ∧
    inserted hN b (inr (firstSlot p + 2)) = inl (pointL₂ hN) := by
  obtain ⟨i₁, i₂, i₃, i₄, -, n₁, n₂, n₃, n₄⟩ :=
    _root_.Diagram.PD.flypeInsert_of_ne (D := code hN) (j := firstSlot p) (b := b)
      (pointR₂_ne_pointR₁ hN h) (pointR₂_ne_edge_pointR₁ hN h)
  rw [edge_pointR₁ hN h] at i₂ n₂
  rw [edge_pointR₂ hN h] at i₄ n₄
  exact ⟨i₁, i₂, i₃, i₄, n₁, n₂, n₃, n₄⟩

theorem inserted_offJoins {d : (code hN).Dart} (hd : OffJoins hN d) :
    inserted hN b (inl d) = inl ((code hN).edge d) := by
  have hf := (_root_.Diagram.PD.flypeInsert_of_ne (D := code hN) (j := firstSlot p) (b := b)
      (pointR₂_ne_pointR₁ hN h) (pointR₂_ne_edge_pointR₁ hN h)).2.2.2.2.1 d
  rw [edge_pointR₁ hN h, edge_pointR₂ hN h] at hf
  exact hf hd.1 hd.2.1 hd.2.2.1 hd.2.2.2

omit h

/-! ### Paths on the flyped code -/

/-- An arc off the joins and off the old crossing is not changed. -/
theorem flyped_of_insert {d d' : (code hN).Dart} (hd : d.1 ≠ crossMid hN)
    (hi : inserted hN b (inl d) = inl d') (hd' : d'.1 ≠ crossMid hN) :
    flyped hN b d = d' :=
  _root_.Diagram.PD.flypeEdge_eq_of_insert hd hi (_root_.Diagram.PD.flypeThrough_inl hd')

/-- An arc that runs to a join ends at the new crossing. -/
theorem flyped_to_new {d : (code hN).Dart} (hd : d.1 ≠ crossMid hN) {a : ZMod 4}
    (hi : inserted hN b (inl d) = inr a) : flyped hN b d = (crossMid hN, a) :=
  _root_.Diagram.PD.flypeEdge_eq_of_insert hd hi (_root_.Diagram.PD.flypeThrough_inr a)

/-- An arc that runs across the old crossing to a slot. -/
theorem flyped_across {d d' : (code hN).Dart} {k : Fin 4} (hd : d.1 ≠ crossMid hN)
    (hi : inserted hN b (inl d) = inl (dartX hN k))
    (hk : inserted hN b (inl (dartX hN (k + 2))) = inl d') (hd' : d'.1 ≠ crossMid hN) :
    flyped hN b d = d' := by
  rw [← dartX_across] at hk
  exact _root_.Diagram.PD.flypeEdge_eq_of_across hd hi hk
    (_root_.Diagram.PD.flypeThrough_inl hd')

/-- An arc that runs across the old crossing to a join. -/
theorem flyped_across_to_new {d : (code hN).Dart} {k : Fin 4} (hd : d.1 ≠ crossMid hN)
    (hi : inserted hN b (inl d) = inl (dartX hN k)) {a : ZMod 4}
    (hk : inserted hN b (inl (dartX hN (k + 2))) = inr a) :
    flyped hN b d = (crossMid hN, a) := by
  rw [← dartX_across] at hk
  exact _root_.Diagram.PD.flypeEdge_eq_of_across hd hi hk (_root_.Diagram.PD.flypeThrough_inr a)

/-- An arc from the new crossing to a slot. -/
theorem flyped_new {a : ZMod 4} {d' : (code hN).Dart}
    (hi : inserted hN b (inr a) = inl d') (hd' : d'.1 ≠ crossMid hN) :
    flyped hN b (crossMid hN, a) = d' :=
  _root_.Diagram.PD.flypeEdge_new_eq_of_insert hi (_root_.Diagram.PD.flypeThrough_inl hd')

/-- An arc from the new crossing across the old one to a slot. -/
theorem flyped_new_across {a : ZMod 4} {d' : (code hN).Dart} {k : Fin 4}
    (hi : inserted hN b (inr a) = inl (dartX hN k))
    (hk : inserted hN b (inl (dartX hN (k + 2))) = inl d') (hd' : d'.1 ≠ crossMid hN) :
    flyped hN b (crossMid hN, a) = d' := by
  rw [← dartX_across] at hk
  exact _root_.Diagram.PD.flypeEdge_new_eq_of_across hi hk
    (_root_.Diagram.PD.flypeThrough_inl hd')

include h

/-- The flyped arcs at the slots of the first tangle are the edges after the flype. -/
theorem edge_after_dartA (z : Fin A.numCrossings × Fin 4) :
    (after A C p).edge (inA' A C p z) = movedDart hN (flyped hN b (dartA hN z)) := by
  obtain ⟨i₁, i₂, i₃, i₄, -⟩ := inserted_joins hN h b
  rw [(edge_after h.left₀ h.left₁ h.right₀ h.right₁).1 z]
  have hoff : ∀ q, A.edge (inl z) = q → q ≠ inr 0 → q ≠ inr 3 →
      inserted hN b (inl (dartA hN z)) = inl (labA A C p q) := by
    intro q hq h0 h3
    rw [inserted_offJoins hN h b (offJoins_dartA hN h (hq ▸ h0) (hq ▸ h3)), edge_dartA hN h, hq]
    rfl
  rcases hz : A.edge (inl z) with w | k
  · rw [flyped_of_insert hN b (fst_dartA_ne hN z) (hoff _ hz inl_ne_inr inl_ne_inr)
      (fst_dartA_ne hN w)]
    exact (movedDart_dartA hN w).symm
  have hk : A.edge (inr k) = inl z := by rw [← hz, A.edge_edge]
  obtain rfl | rfl | rfl | rfl := four_cases k
  · rw [pointL₁_slot hN hk] at i₂
    rw [flyped_to_new hN b (fst_dartA_ne hN z) i₂, dartX_one, movedDart_dartX]
    rfl
  · have hi := hoff _ hz (by simp) (by simp)
    rcases h.right₁ with ⟨c2, c3⟩ | ⟨u, w, c2, c3⟩
    · rw [pointR₂_arc hN c2] at i₃
      rw [flyped_across_to_new hN b (k := 0) (fst_dartA_ne hN z) hi i₃, dartX_zero,
        movedDart_dartX]
      simp [labA', c3]
    · have hk' := inserted_offJoins hN h b (offJoins_dartX hN h (i := 2) (by simp) (by simp)
        (by simp [c2]) (by simp))
      rw [edge_dartX_two hN h, c3] at hk'
      rw [flyped_across hN b (k := 0) (d' := dartC hN w) (fst_dartA_ne hN z) hi hk'
        (fst_dartC_ne hN w), movedDart_dartC]
      simp [labA', c3]
  · have hi := hoff _ hz (by simp) (by simp)
    rcases h.right₀ with ⟨c0, c1⟩ | ⟨u, w, c0, c1⟩
    · rw [pointR₁_arc hN c1] at i₁
      rw [flyped_across_to_new hN b (k := 3) (fst_dartA_ne hN z) hi i₁, dartX_three,
        movedDart_dartX]
      simp [labA', c0]
    · have hk' := inserted_offJoins hN h b (offJoins_dartX hN h (i := 1) (by simp) (by simp [c1])
        (by simp) (by simp))
      rw [edge_dartX_one hN h, c0] at hk'
      rw [flyped_across hN b (k := 3) (d' := dartC hN u) (fst_dartA_ne hN z) hi hk'
        (fst_dartC_ne hN u), movedDart_dartC]
      simp [labA', c0]
  · rw [pointL₂_slot hN hk] at i₄
    rw [flyped_to_new hN b (fst_dartA_ne hN z) i₄, dartX_two, movedDart_dartX]
    rfl

/-- The flyped arcs at the slots of the second tangle are the edges after the flype. -/
theorem edge_after_dartC (z : Fin C.numCrossings × Fin 4) :
    (after A C p).edge (inC' A C p z) = movedDart hN (flyped hN b (dartC hN z)) := by
  obtain ⟨i₁, i₂, i₃, i₄, -⟩ := inserted_joins hN h b
  rw [(edge_after h.left₀ h.left₁ h.right₀ h.right₁).2.1 z]
  have hoff : ∀ q, C.edge (inl z) = q → q ≠ inr 1 → q ≠ inr 2 →
      inserted hN b (inl (dartC hN z)) = inl (labC A C p q) := by
    intro q hq h1 h2
    rw [inserted_offJoins hN h b (offJoins_dartC hN h (hq ▸ h1) (hq ▸ h2)), edge_dartC hN h, hq]
    rfl
  rcases hz : C.edge (inl z) with w | k
  · rw [flyped_of_insert hN b (fst_dartC_ne hN z) (hoff _ hz inl_ne_inr inl_ne_inr)
      (fst_dartC_ne hN w)]
    exact (movedDart_dartC hN w).symm
  have hk : C.edge (inr k) = inl z := by rw [← hz, C.edge_edge]
  obtain rfl | rfl | rfl | rfl := four_cases k
  · have hi := hoff _ hz (by simp) (by simp)
    rcases h.left₁ with ⟨a2, a3⟩ | ⟨u, w, a2, a3⟩
    · rw [pointL₂_arc hN a3] at i₄
      rw [flyped_across_to_new hN b (k := 1) (fst_dartC_ne hN z) hi i₄, dartX_two,
        movedDart_dartX]
      simp [labC', a2]
    · have hk' := inserted_offJoins hN h b (offJoins_dartX hN h (i := 3) (by simp) (by simp)
        (by simp) (by simp [a3]))
      rw [edge_dartX_three hN h, a2] at hk'
      rw [flyped_across hN b (k := 1) (d' := dartA hN u) (fst_dartC_ne hN z) hi hk'
        (fst_dartA_ne hN u), movedDart_dartA]
      simp [labC', a2]
  · rw [pointR₁_slot hN hk] at i₁
    rw [flyped_to_new hN b (fst_dartC_ne hN z) i₁, dartX_three, movedDart_dartX]
    rfl
  · rw [pointR₂_slot hN hk] at i₃
    rw [flyped_to_new hN b (fst_dartC_ne hN z) i₃, dartX_zero, movedDart_dartX]
    rfl
  · have hi := hoff _ hz (by simp) (by simp)
    rcases h.left₀ with ⟨a0, a1⟩ | ⟨u, w, a0, a1⟩
    · rw [pointL₁_arc hN a0] at i₂
      rw [flyped_across_to_new hN b (k := 2) (fst_dartC_ne hN z) hi i₂, dartX_one,
        movedDart_dartX]
      simp [labC', a1]
    · have hk' := inserted_offJoins hN h b (offJoins_dartX hN h (i := 0) (by simp [a0]) (by simp)
        (by simp) (by simp))
      rw [edge_dartX_zero hN h, a1] at hk'
      rw [flyped_across hN b (k := 2) (d' := dartA hN w) (fst_dartC_ne hN z) hi hk'
        (fst_dartA_ne hN w), movedDart_dartA]
      simp [labC', a1]

/-- When the second tangle has an end on an arc, the first has none. -/
theorem endsAtSlots_left {i k : Fin 4} (hC : C.edge (inr i) = inr k) : EndsAtSlots A := by
  rcases h.outer with ⟨-, hs⟩ | ⟨-, hs⟩
  · exact hs
  · obtain ⟨z, hz⟩ := hs i
    exact absurd (hC.symm.trans hz) inr_ne_inl

/-- When the first tangle has an end on an arc, the second has none. -/
theorem endsAtSlots_right {i k : Fin 4} (hA : A.edge (inr i) = inr k) : EndsAtSlots C := by
  rcases h.outer with ⟨-, hs⟩ | ⟨-, hs⟩
  · obtain ⟨z, hz⟩ := hs i
    exact absurd (hA.symm.trans hz) inr_ne_inl
  · exact hs

/-- The flyped arcs at the new crossing are the edges after the flype. -/
theorem edge_after_dartX (i : Fin 4) :
    (after A C p).edge (atMid' A C p i) = movedDart hN (flyped hN b (dartX hN i)) := by
  obtain ⟨-, -, -, -, n₁, n₂, n₃, n₄⟩ := inserted_joins hN h b
  rw [(edge_after h.left₀ h.left₁ h.right₀ h.right₁).2.2 i]
  obtain rfl | rfl | rfl | rfl := four_cases i
  · rw [← dartX_zero]
    show labC' A C p (C.edge (inr 2)) = _
    rcases pointR₂_cases hN h with ⟨c2, e⟩ | ⟨w, c2, e⟩ <;> rw [e] at n₃
    · obtain ⟨v, a0⟩ := endsAtSlots_left h c2 0
      obtain ⟨w, a1⟩ := endsAtSlots_left h c2 1
      have hk' := inserted_offJoins hN h b (offJoins_dartX hN h (i := 0) (by simp [a0]) (by simp)
        (by simp) (by simp))
      rw [edge_dartX_zero hN h, a1] at hk'
      rw [flyped_new_across hN b (k := 2) (d' := dartA hN w) n₃ hk' (fst_dartA_ne hN w),
        movedDart_dartA]
      simp [labC', c2, a1]
    · rw [flyped_new hN b n₃ (fst_dartC_ne hN w), movedDart_dartC, c2]
      rfl
  · rw [← dartX_one]
    show labA' A C p (A.edge (inr 0)) = _
    rcases pointL₁_cases hN h with ⟨a0, e⟩ | ⟨w, a0, e⟩ <;> rw [e] at n₂
    · obtain ⟨v, c2⟩ := endsAtSlots_right h a0 2
      obtain ⟨w, c3⟩ := endsAtSlots_right h a0 3
      have hk' := inserted_offJoins hN h b (offJoins_dartX hN h (i := 2) (by simp) (by simp)
        (by simp [c2]) (by simp))
      rw [edge_dartX_two hN h, c3] at hk'
      rw [flyped_new_across hN b (k := 0) (d' := dartC hN w) n₂ hk' (fst_dartC_ne hN w),
        movedDart_dartC]
      simp [labA', a0, c3]
    · rw [flyped_new hN b n₂ (fst_dartA_ne hN w), movedDart_dartA, a0]
      rfl
  · rw [← dartX_two]
    show labA' A C p (A.edge (inr 3)) = _
    rcases pointL₂_cases hN h with ⟨a3, e⟩ | ⟨w, a3, e⟩ <;> rw [e] at n₄
    · obtain ⟨v, c1⟩ := endsAtSlots_right h a3 1
      obtain ⟨w, c0⟩ := endsAtSlots_right h a3 0
      have hk' := inserted_offJoins hN h b (offJoins_dartX hN h (i := 1) (by simp) (by simp [c1])
        (by simp) (by simp))
      rw [edge_dartX_one hN h, c0] at hk'
      rw [flyped_new_across hN b (k := 3) (d' := dartC hN w) n₄ hk' (fst_dartC_ne hN w),
        movedDart_dartC]
      simp [labA', a3, c0]
    · rw [flyped_new hN b n₄ (fst_dartA_ne hN w), movedDart_dartA, a3]
      rfl
  · rw [← dartX_three]
    show labC' A C p (C.edge (inr 1)) = _
    rcases pointR₁_cases hN h with ⟨c1, e⟩ | ⟨w, c1, e⟩ <;> rw [e] at n₁
    · obtain ⟨v, a3⟩ := endsAtSlots_left h c1 3
      obtain ⟨w, a2⟩ := endsAtSlots_left h c1 2
      have hk' := inserted_offJoins hN h b (offJoins_dartX hN h (i := 3) (by simp) (by simp)
        (by simp) (by simp [a3]))
      rw [edge_dartX_three hN h, a2] at hk'
      rw [flyped_new_across hN b (k := 1) (d' := dartA hN w) n₁ hk' (fst_dartA_ne hN w),
        movedDart_dartA]
      simp [labC', c1, a2]
    · rw [flyped_new hN b n₁ (fst_dartC_ne hN w), movedDart_dartC, c1]
      rfl

/-- The flyped arcs are the edges after the flype. -/
theorem edge_movedDart (d : (code hN).Dart) :
    (after A C p).edge (movedDart hN d) = movedDart hN (flyped hN b d) := by
  rcases code_cases hN d with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨i, rfl⟩
  · rw [movedDart_dartA]
    exact edge_after_dartA hN h b z
  · rw [movedDart_dartC]
    exact edge_after_dartC hN h b z
  · rw [movedDart_dartX]
    exact edge_after_dartX hN h b i

omit h

/-- The flype of a row is a flype of the codes with labelled darts. -/
theorem isFlype (hN' : (after A C p).IsPlanar) (hA : A.IsPlanar) (hC : C.IsPlanar)
    (h : RowShape A C) (hloops : (after A C p).numFreeCircles = (before A C p).numFreeCircles) :
    (code hN).IsFlype (_root_.Diagram.PD.ofUnoriented _ hN') := by
  set D' := _root_.Diagram.PD.ofUnoriented _ hN' with hD'
  let e : (code hN).Crossing ≃ D'.Crossing := crossingEquiv (A := A) (C := C) (p := p)
  let r : D'.Crossing → ZMod 4 := fun c => if e.symm c ∈ codeRight hN then 3 else 0
  obtain ⟨D₁, g, hg⟩ := D'.exists_isIsoVia r
  refine ⟨(code hN).planar.out, D'.planar.out, D₁, e.trans g, crossMid hN, firstSlot p,
    codeRight hN, Or.inl ⟨pointR₁ hN, pointR₂ hN, Or.inl
      ⟨isFlypingCircle hN h hA hC, isFlypeTangle hN h, fun x => ?_, fun d => ?_,
        hg.loops_eq.symm.trans hloops⟩⟩,
    (_root_.Diagram.PD.iso_iff D₁ D').2 ⟨_, _, hg.symm⟩⟩
  · have ho := hg.2.2 (e x) (1 - r (e x))
    rw [sub_add_cancel] at ho
    refine ho.trans ?_
    show _root_.Diagram.PD.overOfOdd (fun _ => true) (e x, 1 - r (e x)) =
      (true != decide (x ∈ codeRight hN))
    simp only [r, Equiv.symm_apply_apply]
    by_cases hx : x ∈ codeRight hN
    · rw [if_pos hx, decide_eq_true hx]
      rfl
    · rw [if_neg hx, decide_eq_false hx]
      rfl
  · have hmove : ∀ d : (code hN).Dart, ((e.trans g) ((code hN).flypeReflect (codeRight hN) d).1,
        ((code hN).flypeReflect (codeRight hN) d).2) = hg.dartEquiv (movedDart hN d) := by
      intro d
      have hr : r (e d.1) = if d.1 ∈ codeRight hN then 3 else 0 :=
        if_congr (by rw [e.symm_apply_apply]) rfl rfl
      by_cases hd : d.1 ∈ codeRight hN
      · rw [if_pos hd] at hr
        have hm : movedDart hN d = ((e d.1, (1 : ZMod 4) - d.2) : D'.Dart) :=
          Prod.ext rfl (if_pos hd)
        rw [_root_.Diagram.PD.flypeReflect, if_pos hd, hm]
        exact Prod.ext rfl ((by decide : ∀ s : ZMod 4, -s = 1 - s + 3) d.2 |>.trans
          (congrArg (1 - d.2 + ·) hr.symm))
      · rw [if_neg hd] at hr
        have hm : movedDart hN d = ((e d.1, d.2) : D'.Dart) := Prod.ext rfl (if_neg hd)
        rw [_root_.Diagram.PD.flypeReflect, if_neg hd, hm]
        exact Prod.ext rfl ((add_zero d.2).symm.trans (congrArg (d.2 + ·) hr.symm))
    rw [hmove, hmove]
    exact (hg.edge_dartEquiv _).trans (congrArg hg.dartEquiv (edge_movedDart hN h _ d))

/-- A connected code with a crossing has no free circle. -/
theorem numFreeCircles_eq_zero {E : UnorientedDiagram} (hc : E.IsConnected)
    (c : Fin E.numCrossings) : E.numFreeCircles = 0 := by
  unfold UnorientedDiagram.IsConnected UnorientedDiagram.numPieces at hc
  have : 0 < numClassesUnder E.edge E.turn := Finset.card_pos.2
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ((c, 0) : Fin _ × Fin 4))⟩
  omega

end FlypeRow

namespace UnorientedDiagram

/-- A flype of a connected reduced code gives flype-related codes with labelled darts. -/
theorem IsFlype.flypeRelated {D D' : UnorientedDiagram} (h : D.IsFlype D') (hc : D.IsConnected)
    (hr : D.IsReduced) (hp : D.IsPlanar) (hp' : D'.IsPlanar) :
    (_root_.Diagram.PD.ofUnoriented D hp).FlypeRelated (_root_.Diagram.PD.ofUnoriented D' hp') := by
  have hc' : D'.IsConnected := (IsFlype.isConnected_iff h).1 hc
  obtain ⟨A, C, q, hA, hC, i, i'⟩ := h
  rw [← FlypeRow.before_eq] at i
  rw [← FlypeRow.after_eq] at i'
  have hN : (FlypeRow.before A C q).IsPlanar := i.isPlanar_iff.1 hp
  have hN' : (FlypeRow.after A C q).IsPlanar := i'.isPlanar_iff.1 hp'
  have hbc : (FlypeRow.before A C q).IsConnected := i.isConnected_iff.1 hc
  have hac : (FlypeRow.after A C q).IsConnected := i'.isConnected_iff.1 hc'
  have hf := FlypeRow.isFlype hN hN' hA hC
    (FlypeRow.rowShape hA hC hbc (i.isReduced_iff.1 hr))
    ((FlypeRow.numFreeCircles_eq_zero hac (FlypeRow.mid' A C q)).trans
      (FlypeRow.numFreeCircles_eq_zero hbc (FlypeRow.mid A C q)).symm)
  refine ⟨(_root_.Diagram.PD.ofUnoriented D hp).planar.out,
    (_root_.Diagram.PD.ofUnoriented D' hp').planar.out, ?_⟩
  exact .trans _ (_root_.Diagram.PD.ofUnoriented _ hN) _
    (.rel _ _ (.inr (i.iso_ofUnoriented hp hN)))
    (.trans _ (_root_.Diagram.PD.ofUnoriented _ hN') _ (.rel _ _ (.inl hf))
      (.rel _ _ (.inr (i'.symm.iso_ofUnoriented hN' hp'))))

/-- Flype equivalent connected reduced planar codes give flype-related codes with labelled
darts. -/
theorem FlypeEquiv.flypeRelated {D D' : UnorientedDiagram} (h : D.FlypeEquiv D')
    (hc : D.IsConnected) (hr : D.IsReduced) (hp : D.IsPlanar) (hp' : D'.IsPlanar) :
    (_root_.Diagram.PD.ofUnoriented D hp).FlypeRelated (_root_.Diagram.PD.ofUnoriented D' hp') := by
  induction h with
  | rel a b h =>
    rcases h with h | h
    · exact ⟨(_root_.Diagram.PD.ofUnoriented a hp).planar.out,
        (_root_.Diagram.PD.ofUnoriented b hp').planar.out,
        .rel _ _ (.inr (h.iso_ofUnoriented hp hp'))⟩
    · exact IsFlype.flypeRelated h hc hr hp hp'
  | refl a => exact ⟨(_root_.Diagram.PD.ofUnoriented a hp).planar.out,
      (_root_.Diagram.PD.ofUnoriented a hp').planar.out, .refl _⟩
  | symm a b hab ih =>
    have k := FlypeEquiv.invariants hab
    obtain ⟨p₁, p₂, e⟩ := ih ((FlypeEquiv.isConnected_iff hab).2 hc) (k.2.2.2.2.1.2 hr) hp' hp
    exact ⟨p₂, p₁, .symm _ _ e⟩
  | trans a b c hab hbc ih ih' =>
    have k := FlypeEquiv.invariants hab
    have hb : b.IsPlanar := k.2.2.2.1.1 hp
    obtain ⟨p₁, -, e⟩ := ih hc hr hp hb
    obtain ⟨-, p₃, e'⟩ := ih' ((FlypeEquiv.isConnected_iff hab).1 hc) (k.2.2.2.2.1.1 hr) hb hp'
    exact ⟨p₁, p₃, .trans _ _ _ e e'⟩

end UnorientedDiagram

end Canon
