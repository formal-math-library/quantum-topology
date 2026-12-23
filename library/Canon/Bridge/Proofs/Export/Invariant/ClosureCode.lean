import Canon.Braid.ClosureDiagram
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Other.Proofs.Braid.Closure

/-!
# The code of a closed braid in the two parts of the library

The translation of `Braid.closureDiagram w`, directed by `Braid.closureOrientation w`, is the
diagram `Canon.BraidWord.closureDiagram w`: the slot `0` of a crossing is its upper left dart for
a generator and its upper right dart for an inverse.
-/

namespace Export

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- A position of a closed word carries the same letters in the two parts of the library. -/
theorem nextLetterAt_eq_nextCrossing (p : Fin n) :
    Braid.nextLetterAt w p.val = Canon.BraidWord.nextCrossing w p := by
  refine congrArg List.formPerm (List.filter_congr fun j _ => decide_eq_decide.2 ?_)
  simp [Canon.BraidWord.Touches, Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.ext_iff]

/-- The slot `0` is the upper left dart at a generator and the upper right one at an inverse. -/
theorem slotDart_closureDiagram (x : Fin w.length × Fin 4) :
    (Braid.closureDiagram w).slotDart (Braid.closureOrientation w) x =
      (x.1, (if (w.get x.1).2 then 2 else 1) + (ZMod.finEquiv 4) x.2) := by
  have h1 : (Braid.closureOrientation w).out (x.1, (0 : ZMod 4)) = true := rfl
  have h2 : (Braid.closureOrientation w).out (x.1, (1 : ZMod 4)) = false := rfl
  have h3 : (Braid.closureDiagram w).oddOver x.1 = (w.get x.1).2 := by
    have key : ∀ b : Bool, (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == b) = b := by decide
    exact key _
  refine Prod.ext rfl (congrArg (· + _) ?_)
  rw [Diagram.PD.underInPos, h3, h1, h2]
  cases (w.get x.1).2 <;> rfl

/-- The dart of a slot of the closed braid lies at the position of the slot. -/
theorem dartPosition_slotDart (x : Fin w.length × Fin 4) :
    Braid.dartPosition w ((Braid.closureDiagram w).slotDart (Braid.closureOrientation w) x) =
      (Canon.BraidWord.slotPos w x).val := by
  obtain ⟨c, s⟩ := x
  unfold Canon.BraidWord.slotPos Braid.dartPosition
  rw [slotDart_closureDiagram]
  dsimp only
  have key : ∀ (b : Bool) (s : Fin 4),
      ((if b then (2 : ZMod 4) else 1) + (ZMod.finEquiv 4) s = 0 ∨
        (if b then (2 : ZMod 4) else 1) + (ZMod.finEquiv 4) s = 1) ↔
      Canon.BraidWord.slotIsRight b s = true := by decide
  cases hr : Canon.BraidWord.slotIsRight (w.get c).2 s
  · refine (if_neg ((key _ _).not.2 ?_)).trans rfl
    simp only [hr, Bool.false_eq_true, not_false_eq_true]
  · exact (if_pos ((key _ _).2 hr)).trans rfl

/-- The dart of a slot of the closed braid is below its crossing exactly when the slot leaves. -/
theorem below_slotDart (x : Fin w.length × Fin 4) :
    (((Braid.closureDiagram w).slotDart (Braid.closureOrientation w) x).2 = 0 ∨
      ((Braid.closureDiagram w).slotDart (Braid.closureOrientation w) x).2 = 3) ↔
      Canon.BraidWord.slotIsOut w x = true := by
  obtain ⟨c, s⟩ := x
  unfold Canon.BraidWord.slotIsOut
  rw [slotDart_closureDiagram]
  have key : ∀ (b : Bool) (s : Fin 4),
      ((if b then (2 : ZMod 4) else 1) + (ZMod.finEquiv 4) s = 0 ∨
        (if b then (2 : ZMod 4) else 1) + (ZMod.finEquiv 4) s = 3) ↔
      (![false, b, true, !b] : Fin 4 → Bool) s = true := by decide
  exact key _ _

/-- The dart of the slot at a given place of a crossing. -/
theorem slotDart_slotAt (c : Fin w.length) (out : Bool) {q : Fin n}
    (hq : Canon.BraidWord.Touches w c q) :
    (Braid.closureDiagram w).slotDart (Braid.closureOrientation w)
        (c, Canon.BraidWord.slotAt (w.get c).2 out
          (decide (q = Canon.BraidGroup.right (w.get c).1))) =
      (c, Braid.dartAt w c q.val out) := by
  refine (slotDart_closureDiagram w (c, _)).trans ?_
  refine Prod.ext rfl ?_
  dsimp only
  have key : ∀ b o r : Bool, (if b then (2 : ZMod 4) else 1) +
      (ZMod.finEquiv 4) (Canon.BraidWord.slotAt b o r) =
      if r then (if o then 0 else 1) else (if o then 3 else 2) := by decide
  rw [key, Braid.dartAt]
  rcases hq with rfl | rfl
  · rw [if_neg (by simp [Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.ext_iff])]
    exact (if_pos (rfl : (Canon.BraidGroup.left (w.get c).1).val = (w.get c).1.val)).symm
  · rw [if_pos (decide_eq_true rfl)]
    exact (if_neg (show (Canon.BraidGroup.right (w.get c).1).val ≠ (w.get c).1.val by
      simp [Canon.BraidGroup.right])).symm

/-- **The translation of the code of a closed braid is the closed braid of the older part of the library.** -/
theorem toLinkDiagram_closureDiagram :
    (Braid.closureDiagram w).toLinkDiagram (Braid.closureOrientation w) =
      Canon.BraidWord.closureDiagram w := by
  have hloops : (Braid.closureDiagram w).loops =
      (Canon.BraidWord.closureDiagram w).numFreeCircles := by
    show (Finset.univ.filter fun p : Fin n => ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card =
      (Finset.univ.filter fun p => ∀ c, ¬ Canon.BraidWord.Touches w c p).card
    refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
    refine ⟨fun h c => ?_, fun h a ha => ?_⟩
    · have := h (w.get c) (List.get_mem _ _)
      simpa [Canon.BraidWord.Touches, Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.ext_iff]
        using this
    · obtain ⟨c, rfl⟩ := List.mem_iff_get.1 ha
      have := h c
      simpa [Canon.BraidWord.Touches, Canon.BraidGroup.left, Canon.BraidGroup.right,
        Fin.ext_iff] using this
  have hpos : (Braid.closureDiagram w).isPositiveAt (Braid.closureOrientation w) =
      fun c => (w.get c).2 := funext fun c => by
    have key : ∀ b : Bool,
        ((decide ((0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 3) ==
          decide ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3)) !=
          (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == b)) = b := by decide
    exact key _
  have hedge : ∀ x, ((Braid.closureDiagram w).toLinkDiagram (Braid.closureOrientation w)).edge x =
      Canon.BraidWord.closureEdge w x := by
    intro x
    apply ((Braid.closureDiagram w).slotDart (Braid.closureOrientation w)).injective
    refine (Diagram.PD.slotDart_toLinkDiagram_edge _ _ x).trans ?_
    have hp := dartPosition_slotDart w x
    have hb := below_slotDart w x
    have hfst : ((Braid.closureDiagram w).slotDart (Braid.closureOrientation w) x).1 = x.1 := rfl
    show Braid.closureEdge w _ = _
    cases ho : Canon.BraidWord.slotIsOut w x
    · unfold Braid.closureEdge
      rw [if_neg (by rw [hb, ho]; decide), hp, hfst, nextLetterAt_eq_nextCrossing]
      unfold Canon.BraidWord.closureEdge
      simp only [ho, Bool.false_eq_true, if_false, Bool.not_false]
      exact (slotDart_slotAt w _ true (Canon.BraidWord.touches_nextCrossing_symm w
        (Canon.BraidWord.touches_slotPos w x))).symm
    · unfold Braid.closureEdge
      rw [if_pos (hb.2 ho), hp, hfst, nextLetterAt_eq_nextCrossing]
      unfold Canon.BraidWord.closureEdge
      simp only [ho, if_true, Bool.not_true]
      exact (slotDart_slotAt w _ false (Canon.BraidWord.touches_nextCrossing w
        (Canon.BraidWord.touches_slotPos w x))).symm
  have key : ∀ {N F F' : ℕ} (_ : F = F') {e e' : Equiv.Perm (Fin N × Fin 4)} (_ : ∀ x, e x = e' x)
      {p p' : Fin N → Bool} (_ : p = p') a b a' b' c c',
      (⟨⟨N, F, e, a, b⟩, p, c⟩ : Canon.LinkDiagram) = ⟨⟨N, F', e', a', b'⟩, p', c'⟩ := by
    intro N F F' hF e e' he p p' hp a b a' b' c c'
    obtain rfl := Equiv.ext he
    subst hF hp
    rfl
  exact key hloops hedge hpos _ _ _ _ _ _

end Export
