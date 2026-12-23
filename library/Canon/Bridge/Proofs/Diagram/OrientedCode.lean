import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.Iso
import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Oriented codes with rotating darts and oriented codes with fixed slots

An oriented code `(P, o)` names the four darts at a crossing counterclockwise from an arbitrary
one. A code `Canon.LinkDiagram` always gives the number `0` to the incoming end of the lower
strand. `Diagram.PD.toLinkDiagram` turns every crossing so that this holds; two codes that differ by
a relabelling respecting the directions then become isomorphic.
-/

namespace Diagram

namespace PD

variable (P : PD) (o : P.Orientation)

/-- Whether a crossing of an oriented code is positive. -/
def isPositiveAt (c : P.Crossing) : Bool := (o.out (c, 0) == o.out (c, 1)) != P.oddOver c

/-- The position of the dart at which the lower strand runs into a crossing. -/
def underInPos (c : P.Crossing) : ZMod 4 :=
  bif P.oddOver c then (bif o.out (c, 0) then 2 else 0) else (bif o.out (c, 1) then 3 else 1)

/-- The numbering of the darts that starts at the incoming end of the lower strand: the slot `s`
of a crossing is its dart at position `underInPos c + s`. -/
def slotDart : Fin P.numCrossings × Fin 4 ≃ P.Dart where
  toFun x := (x.1, P.underInPos o x.1 + (ZMod.finEquiv 4) x.2)
  invFun d := (d.1, (ZMod.finEquiv 4).symm (d.2 - P.underInPos o d.1))
  left_inv x := by simp
  right_inv d := by simp

/-- The slot `s` of a crossing is one of its darts. -/
@[simp] theorem slotDart_fst (x : Fin P.numCrossings × Fin 4) :
    (P.slotDart o x).1 = x.1 := rfl

/-- The directions and the positions of the darts `0` and `1` decide all four directions. -/
theorem out_eq (c : P.Crossing) (i : ZMod 4) :
    o.out (c, i) = if i = 0 then o.out (c, 0) else if i = 1 then o.out (c, 1)
      else if i = 2 then !o.out (c, 0) else !o.out (c, 1) := by
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl
  · rw [if_pos rfl]
  · rw [if_neg (by decide), if_pos rfl]
  · rw [h2, if_neg (by decide), if_neg (by decide), if_pos rfl]
  · rw [h3, if_neg (by decide), if_neg (by decide), if_neg (by decide)]

/-- In the numbering from the lower incoming end the strands leave at the slot `2` and at the
slot `1` of a positive crossing or `3` of a negative one. -/
theorem out_slotDart (x : Fin P.numCrossings × Fin 4) :
    o.out (P.slotDart o x) = ![false, P.isPositiveAt o x.1, true, !P.isPositiveAt o x.1] x.2 := by
  obtain ⟨c, s⟩ := x
  change o.out (c, P.underInPos o c + (ZMod.finEquiv 4) s) = _
  rw [out_eq]
  have key : ∀ (b a₀ a₁ : Bool) (t : Fin 4) (i : ZMod 4),
      i = (bif b then (bif a₀ then (2 : ZMod 4) else 0) else (bif a₁ then 3 else 1)) +
        (ZMod.finEquiv 4) t →
      (if i = 0 then a₀ else if i = 1 then a₁ else if i = 2 then !a₀ else !a₁) =
        ![false, (a₀ == a₁) != b, true, !((a₀ == a₁) != b)] t := by decide
  exact key _ _ _ s _ rfl

/-- In the numbering from the lower incoming end the odd slots lie on the upper strand. -/
theorem isOver_slotDart (x : Fin P.numCrossings × Fin 4) :
    P.isOver (P.slotDart o x) = decide (x.2 = 1 ∨ x.2 = 3) := by
  obtain ⟨c, s⟩ := x
  change P.isOver (c, P.underInPos o c + (ZMod.finEquiv 4) s) = _
  rw [P.isOver_eq]
  have key : ∀ (b a₀ a₁ : Bool) (t : Fin 4) (i : ZMod 4),
      i = (bif b then (bif a₀ then (2 : ZMod 4) else 0) else (bif a₁ then 3 else 1)) +
        (ZMod.finEquiv 4) t →
      (decide (i = 1 ∨ i = 3) == b) = decide (t = 1 ∨ t = 3) := by decide
  exact key _ _ _ s _ rfl

/-- The sign of a crossing is `1` exactly when it is positive. -/
theorem sign_eq_ite_isPositiveAt (c : P.Crossing) :
    P.sign o c = if P.isPositiveAt o c then 1 else -1 := rfl

/-- An oriented code written with the slot `0` of every crossing at the incoming end of the
lower strand. -/
def toLinkDiagram : Canon.LinkDiagram where
  numCrossings := P.numCrossings
  numFreeCircles := P.loops
  edge := (P.slotDart o).trans (P.edgePerm.trans (P.slotDart o).symm)
  edge_edge x := show (P.slotDart o).symm
      (P.edge (P.slotDart o ((P.slotDart o).symm (P.edge (P.slotDart o x))))) = x by
    rw [Equiv.apply_symm_apply, P.edge_edge, Equiv.symm_apply_apply]
  edge_ne x h := P.edge_ne (P.slotDart o x) ((P.slotDart o).symm_apply_eq.1 h)
  isPositive := P.isPositiveAt o
  edge_outgoing x := by
    rw [← out_slotDart, ← out_slotDart]
    show o.out (P.slotDart o ((P.slotDart o).symm (P.edge (P.slotDart o x)))) = _
    rw [Equiv.apply_symm_apply, o.out_edge]

/-- The translated code has the crossings of the original one. -/
@[simp] theorem toLinkDiagram_numCrossings : (P.toLinkDiagram o).numCrossings = P.numCrossings :=
  rfl

/-- The free circles of the translated code are the loops of the original one. -/
@[simp] theorem toLinkDiagram_numFreeCircles : (P.toLinkDiagram o).numFreeCircles = P.loops := rfl

/-- The signs of the translated code. -/
@[simp] theorem toLinkDiagram_isPositive : (P.toLinkDiagram o).isPositive = P.isPositiveAt o := rfl

/-- The edges of the translated code are the arcs of the original one. -/
theorem slotDart_toLinkDiagram_edge (x : Fin P.numCrossings × Fin 4) :
    P.slotDart o ((P.toLinkDiagram o).edge x) = P.edge (P.slotDart o x) :=
  (P.slotDart o).apply_symm_apply _

/-- The translation keeps the writhe. -/
theorem writhe_toLinkDiagram : (P.toLinkDiagram o).writhe = P.writhe o := rfl

variable {P o}

namespace IsIsoVia

variable {P' : PD} {o' : P'.Orientation} {e : P.Crossing ≃ P'.Crossing}
  {r : P.Crossing → ZMod 4}

/-- A relabelling that respects the directions sends the dart of a slot to the dart of the same
slot. -/
theorem dartEquiv_slotDart (h : P.IsIsoVia P' e r)
    (ho : ∀ d, o'.out (h.dartEquiv d) = o.out d) (x : Fin P.numCrossings × Fin 4) :
    h.dartEquiv (P.slotDart o x) = P'.slotDart o' (Prod.map e id x) := by
  obtain ⟨c, s⟩ := x
  have h0 : h.dartEquiv (P.slotDart o (c, 0)) = P'.slotDart o' (e c, 0) := by
    obtain ⟨⟨c', t⟩, ht⟩ := (P'.slotDart o').surjective (h.dartEquiv (P.slotDart o (c, 0)))
    have hc : c' = e c := congrArg Prod.fst ht
    subst hc
    have h1 := ho (P.slotDart o (c, 0))
    have h2 := h.isOver_dartEquiv (P.slotDart o (c, 0))
    rw [← ht, out_slotDart, out_slotDart] at h1
    rw [← ht, isOver_slotDart, isOver_slotDart] at h2
    obtain rfl : t = 0 := by
      have key : ∀ (u : Fin 4) (p q : Bool),
          ![false, p, true, !p] u = ![false, q, true, !q] 0 →
          decide (u = 1 ∨ u = 3) = decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) → u = 0 := by
        decide
      exact key t _ _ h1 h2
    exact ht.symm
  simp only [dartEquiv_apply, slotDart, Equiv.coe_fn_mk, Prod.map, id, map_zero, add_zero,
    Prod.mk.injEq, true_and] at h0 ⊢
  rw [← h0]
  exact add_right_comm _ _ _

/-- A relabelling that respects the directions gives isomorphic translated codes. -/
theorem isIso_toLinkDiagram (h : P.IsIsoVia P' e r)
    (ho : ∀ d, o'.out (h.dartEquiv d) = o.out d) :
    (P.toLinkDiagram o).IsIso (P'.toLinkDiagram o') := by
  refine ⟨h.loops_eq, e, fun c => ?_, fun x => ?_⟩
  · have h1 := ho (P.slotDart o (c, 1))
    rw [dartEquiv_slotDart h ho, out_slotDart, out_slotDart] at h1
    exact h1
  · apply (P'.slotDart o').injective
    erw [← dartEquiv_slotDart h ho, slotDart_toLinkDiagram_edge, ← h.edge_dartEquiv,
      slotDart_toLinkDiagram_edge]
    exact congrArg P'.edge (dartEquiv_slotDart h ho x)

end IsIsoVia

/-- Oriented codes with isomorphic translations differ by a relabelling that respects the
directions. -/
theorem exists_isIsoVia_of_isIso_toLinkDiagram {P' : PD} {o' : P'.Orientation}
    (h : (P.toLinkDiagram o).IsIso (P'.toLinkDiagram o')) :
    ∃ (e : P.Crossing ≃ P'.Crossing) (r : P.Crossing → ZMod 4) (hv : P.IsIsoVia P' e r),
      ∀ d, o'.out (hv.dartEquiv d) = o.out d := by
  obtain ⟨hl, e, hpos, he⟩ : P.loops = P'.loops ∧ ∃ e : P.Crossing ≃ P'.Crossing,
      (∀ c, P'.isPositiveAt o' (e c) = P.isPositiveAt o c) ∧
      ∀ x : Fin P.numCrossings × Fin 4, Prod.map e id ((P.toLinkDiagram o).edge x) =
        (P'.toLinkDiagram o').edge (Prod.map e id x) := h
  let r : P.Crossing → ZMod 4 := fun c => P'.underInPos o' (e c) - P.underInPos o c
  have hm : ∀ x, (e (P.slotDart o x).1, (P.slotDart o x).2 + r (P.slotDart o x).1) =
      P'.slotDart o' (Prod.map e id x) := fun x => by
    obtain ⟨c, s⟩ := x
    simp [slotDart, r]
    ring
  have hv : P.IsIsoVia P' e r := by
    refine ⟨hl, fun c i => ?_, fun c i => ?_⟩
    · obtain ⟨x, hx⟩ := (P.slotDart o).surjective (c, i)
      have h1 := hm x
      have h2 := hm ((P.toLinkDiagram o).edge x)
      rw [hx] at h1
      erw [slotDart_toLinkDiagram_edge, hx] at h2
      change (e c, i + r c) = _ at h1
      erw [h1, h2, he, slotDart_toLinkDiagram_edge]
      rfl
    · obtain ⟨x, hx⟩ := (P.slotDart o).surjective (c, i)
      have h1 := hm x
      rw [hx] at h1
      change (e c, i + r c) = _ at h1
      rw [h1, ← hx, isOver_slotDart, isOver_slotDart]
      rfl
  refine ⟨e, r, hv, fun d => ?_⟩
  obtain ⟨x, rfl⟩ := (P.slotDart o).surjective d
  rw [IsIsoVia.dartEquiv_apply, hm, out_slotDart, out_slotDart]
  simp [Prod.map, hpos x.1]

end PD

end Diagram
