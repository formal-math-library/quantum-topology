/-
The matching of the places of the free module and of the subdivision.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Generators

/-!
# The matching in the cone

A basis vector of the free module of the exchanged system is an end of an arc followed by a path
from its side.  In each weight these vectors and the places of the subdivision are matched in
pairs, either along an arc or by the map of modules.

## Main definitions

* `BorderedFloer.CurvePairing.ArcSystem.FreePlace`: an end followed by a path.
* `BorderedFloer.CurvePairing.ArcSystem.coneStep`, `BorderedFloer.CurvePairing.ArcSystem.coneBack`:
  the matching in the two directions.

## Main statements

* `BorderedFloer.CurvePairing.ArcSystem.coneStep_coneBack`: they are inverse to each other.
-/

namespace BorderedFloer.CurvePairing

open CurveClassification CurveTwist

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- A path leads from the exchanged side of the end to the given side. -/
abbrev IsFreePlace (e : B.Arc × Bool) (l : Fin 4) : Prop :=
  exchangeSide (B.endSideAt e) < l ∨
    exchangeSide (B.endSideAt e) = l ∧ exchangeSide (B.endSideAt e) < 2

/-- The ends followed by paths. -/
abbrev FreePlace : Type := {x : (B.Arc × Bool) × Fin 4 // B.IsFreePlace x.1 x.2}

/-- The edge to an end followed by a path, if there is one. -/
def freeEdge (e : B.Arc × Bool) (l : Fin 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Edge (B.FreePlace ⊕ B.Cut) n :=
  if h : B.IsFreePlace e l then some (Sum.inl ⟨(e, l), h⟩, M) else none

/-- An edge among the places as one in the cone. -/
def placeEdge (a : Edge B.Cut n) : Edge (B.FreePlace ⊕ B.Cut) n :=
  a.map fun yM => (Sum.inr yM.1, yM.2)

/-- The inverse of the matrix of the last chord, if it is a chord at the given side. -/
def lastLinkInv (p : B.Arc) (s : Fin 4) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  if B.endSideAt (p, true) = s then ((B.link p)⁻¹).1 else 1

/-- The last chord and back. -/
theorem lastLink_mul_lastLinkInv (p : B.Arc) (s : Fin 4) :
    B.lastLink p s * B.lastLinkInv p s = 1 ∧ B.lastLinkInv p s * B.lastLink p s = 1 := by
  unfold lastLink lastLinkInv
  split_ifs <;> simp

/-- The place matched with an end followed by a path that starts no other one. -/
def placeImage (e : B.Arc × Bool) (l : Fin 4) : Edge B.Cut n :=
  if l = 0 then B.pointEdge (B.hop 3 e).1 0 ((B.link (B.hop 3 e).1)⁻¹).1
  else if l = 1 then B.pointEdge e.1 1 1
  else if l = 2 then B.pointEdge e.1 2 (B.lastLink e.1 2)
  else B.pointEdge (B.hop 0 (e.1, !e.2)).1 3
    (B.transport e * B.lastLink (B.hop 0 (e.1, !e.2)).1 1)

/-- The end matched with a place. -/
def placeOrigin (x : B.Cut) : Edge (B.FreePlace ⊕ B.Cut) n :=
  if x.1.2 = 0 then B.freeEdge (B.hop 1 (x.1.1, true)) 0 (B.link x.1.1).1
  else if x.1.2 = 1 then B.freeEdge (x.1.1, false) 1 1
  else if x.1.2 = 2 then B.freeEdge (x.1.1, false) 2 (B.lastLinkInv x.1.1 2)
  else B.freeEdge ((B.hop 2 (x.1.1, false)).1, !(B.hop 2 (x.1.1, false)).2) 3
    (B.lastLinkInv x.1.1 1 * B.transport (B.hop 2 (x.1.1, false)))

/-- The end followed by the path is matched with a place. -/
abbrev IsSource (e : B.Arc × Bool) (l : Fin 4) : Prop :=
  B.isUp e = false ∧ ¬ B.IsFreePlace (e.1, !e.2) l

/-- The matching from the upper to the lower vectors. -/
def coneStep : B.FreePlace ⊕ B.Cut → Edge (B.FreePlace ⊕ B.Cut) n
  | Sum.inl x =>
    if B.isUp x.1.1 then B.freeEdge (x.1.1.1, !x.1.1.2) x.1.2 (B.transport x.1.1)
    else if B.IsFreePlace (x.1.1.1, !x.1.1.2) x.1.2 then none
    else B.placeEdge (B.placeImage x.1.1 x.1.2)
  | Sum.inr _ => none

/-- The matching backwards. -/
def coneBack : B.FreePlace ⊕ B.Cut → Edge (B.FreePlace ⊕ B.Cut) n
  | Sum.inl x =>
    if B.isUp x.1.1 then none
    else B.freeEdge (x.1.1.1, !x.1.1.2) x.1.2 (B.transport x.1.1)
  | Sum.inr x => B.placeOrigin x

/-- Exactly one end of an arc becomes upper. -/
theorem isUp_not (p : B.Arc) (x : Bool) : B.isUp (p, !x) = !B.isUp (p, x) := by
  simp only [isUp]
  cases x <;> cases B.flips p <;> rfl

/-- The upper end is on the higher side. -/
theorem exchangeSide_lt_of_isUp {e : B.Arc × Bool} (h : B.isUp e) :
    exchangeSide (B.endSideAt (e.1, !e.2)) < exchangeSide (B.endSideAt e) := by
  obtain ⟨p, x⟩ := e
  have hs := B.endSideAt_lt p
  cases x <;> simp only [isUp, flips, Bool.not_true, Bool.not_false] at h ⊢ <;> revert h hs <;>
    generalize B.endSideAt (p, false) = a <;> generalize B.endSideAt (p, true) = b <;>
    revert a b <;> decide

/-- The lower end of a path from the upper one gives a path. -/
theorem isFreePlace_not {e : B.Arc × Bool} {l : Fin 4} (h : B.isUp e) (hl : B.IsFreePlace e l) :
    B.IsFreePlace (e.1, !e.2) l := by
  have := B.exchangeSide_lt_of_isUp h
  revert this hl
  simp only [IsFreePlace]
  generalize exchangeSide (B.endSideAt e) = a
  generalize exchangeSide (B.endSideAt (e.1, !e.2)) = b
  revert a b l
  decide

/-- The sides of an end that is matched with a place. -/
theorem isSource_cases {e : B.Arc × Bool} (l : Fin 4) (hl : B.IsFreePlace e l)
    (hs : B.IsSource e l) : (l = 0 → B.endSideAt e = 1) ∧
      (l = 1 ∨ l = 2 → e.2 = false ∧ B.IsPoint e.1 l) ∧
      (l = 3 → B.endSideAt (e.1, !e.2) = 2) := by
  obtain ⟨p, x⟩ := e
  have hc := B.endSideAt_lt p
  have hcases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hcases l with rfl | rfl | rfl | rfl <;> cases x <;>
    simp only [IsSource, IsPoint, IsFreePlace, isUp, flips, Bool.not_true, Bool.not_false]
      at hl hs ⊢ <;> revert hl hs hc <;>
    generalize B.endSideAt (p, false) = a <;> generalize B.endSideAt (p, true) = b <;>
    revert a b <;> decide

/-- An end on a given side with the other end on another one. -/
theorem isSource_of_sides (e : B.Arc × Bool) (l : Fin 4)
    (h : (l = 0 ∧ B.endSideAt e = 1) ∨ ((l = 1 ∨ l = 2) ∧ e.2 = false ∧ B.IsPoint e.1 l) ∨
      (l = 3 ∧ B.endSideAt (e.1, !e.2) = 2)) :
    B.IsFreePlace e l ∧ B.IsSource e l := by
  obtain ⟨p, x⟩ := e
  have hc := B.endSideAt_lt p
  have hcases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hcases l with rfl | rfl | rfl | rfl <;> cases x <;>
    simp only [IsSource, IsPoint, IsFreePlace, isUp, flips, Bool.not_true, Bool.not_false]
      at h ⊢ <;> revert h hc <;>
    generalize B.endSideAt (p, false) = a <;> generalize B.endSideAt (p, true) = b <;>
    revert a b <;> decide

/-- A place at the top of its arc. -/
theorem isPoint_zero {p : B.Arc} (h : B.endSideAt (p, true) = 3) : B.IsPoint p 0 := by
  have := B.endSideAt_lt p
  simp only [IsPoint, h] at this ⊢
  revert this
  generalize B.endSideAt (p, false) = a
  revert a; decide

/-- A place at the bottom of its arc. -/
theorem isPoint_three {p : B.Arc} (h : B.endSideAt (p, false) = 0) : B.IsPoint p 3 := by
  have := B.endSideAt_lt p
  simp only [IsPoint, h] at this ⊢
  revert this
  generalize B.endSideAt (p, true) = b
  revert b; decide

/-- A matched end has a place, which leads back to it. -/
theorem placeOrigin_placeImage {e : B.Arc × Bool} {l : Fin 4} (hl : B.IsFreePlace e l)
    (hs : B.IsSource e l) :
    (B.placeEdge (B.placeImage e l)).comp B.coneBack = some (Sum.inl ⟨(e, l), hl⟩, 1) := by
  obtain ⟨h0, h12, h3⟩ := B.isSource_cases l hl hs
  have hcases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hcases l with rfl | rfl | rfl | rfl
  · have he := h0 rfl
    have hu : B.endSideAt (B.hop 3 e) = 3 := B.endSideAt_hop (by rw [he]; decide)
    have hb := B.eq_true_of_endSideAt_eq_three hu
    rcases hq : B.hop 3 e with ⟨q, y⟩
    rw [hq] at hu hb
    obtain rfl : y = true := hb
    have hback : B.hop 1 (q, true) = e := by rw [← hq, B.hop_hop, B.hop_self he]
    simp [placeImage, hq, B.pointEdge_of_isPoint (B.isPoint_zero hu), placeEdge, coneBack,
      placeOrigin, hback, freeEdge, hl, Edge.scale]
  · obtain ⟨hx, hp⟩ := h12 (Or.inl rfl)
    obtain ⟨p, x⟩ := e
    obtain rfl : x = false := hx
    simp [placeImage, B.pointEdge_of_isPoint hp, placeEdge, coneBack, placeOrigin, freeEdge, hl]
  · obtain ⟨hx, hp⟩ := h12 (Or.inr rfl)
    obtain ⟨p, x⟩ := e
    obtain rfl : x = false := hx
    simp [placeImage, B.pointEdge_of_isPoint hp, placeEdge, coneBack, placeOrigin, freeEdge, hl,
      Edge.scale, (B.lastLink_mul_lastLinkInv p 2).1]
  · have he := h3 rfl
    have hu : B.endSideAt (B.hop 0 (e.1, !e.2)) = 0 := B.endSideAt_hop (by rw [he]; decide)
    have ha := B.eq_false_of_endSideAt_eq_zero hu
    rcases hq : B.hop 0 (e.1, !e.2) with ⟨q, y⟩
    rw [hq] at hu ha
    obtain rfl : y = false := ha
    have hback : B.hop 2 (q, false) = (e.1, !e.2) := by rw [← hq, B.hop_hop, B.hop_self he]
    obtain ⟨p, x⟩ := e
    simp [placeImage, hq, B.pointEdge_of_isPoint (B.isPoint_three hu), placeEdge, coneBack,
      placeOrigin, hback, freeEdge, hl, Edge.scale, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (B.lastLink q 1), (B.lastLink_mul_lastLinkInv q 1).1, Matrix.one_mul,
      B.transport_mul_transport]

/-- A place comes from a matched end, which leads back to it. -/
theorem placeImage_placeOrigin (x : B.Cut) :
    (B.placeOrigin x).comp B.coneStep = some (Sum.inr x, 1) := by
  obtain ⟨⟨p, w⟩, hw⟩ := x
  have step : ∀ (e : B.Arc × Bool) (l : Fin 4) (h : B.IsFreePlace e l), B.IsSource e l →
      B.coneStep (Sum.inl ⟨(e, l), h⟩) = B.placeEdge (B.placeImage e l) := fun e l h hs => by
    simp [coneStep, hs.1, hs.2]
  have hcases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hcases w with rfl | rfl | rfl | rfl
  · have hb : B.endSideAt (p, true) = 3 := by
      have : weightSegment 0 < B.endSideAt (p, true) := hw.2
      revert this
      generalize B.endSideAt (p, true) = b
      revert b; decide
    have he : B.endSideAt (B.hop 1 (p, true)) = 1 := B.endSideAt_hop (by rw [hb]; decide)
    obtain ⟨hl, hs⟩ := B.isSource_of_sides _ 0 (Or.inl ⟨rfl, he⟩)
    simp [placeOrigin, freeEdge, hl, step _ _ hl hs, placeImage, B.hop_hop, B.hop_self hb,
      B.pointEdge_of_isPoint (B.isPoint_zero hb), placeEdge, Edge.scale]
  · obtain ⟨hl, hs⟩ := B.isSource_of_sides (p, false) 1
      (Or.inr (Or.inl ⟨Or.inl rfl, rfl, hw⟩))
    simp [placeOrigin, freeEdge, hl, step _ _ hl hs, placeImage, B.pointEdge_of_isPoint hw,
      placeEdge]
  · obtain ⟨hl, hs⟩ := B.isSource_of_sides (p, false) 2
      (Or.inr (Or.inl ⟨Or.inr rfl, rfl, hw⟩))
    simp [placeOrigin, freeEdge, hl, step _ _ hl hs, placeImage, B.pointEdge_of_isPoint hw,
      placeEdge, Edge.scale, (B.lastLink_mul_lastLinkInv p 2).2]
  · have ha : B.endSideAt (p, false) = 0 := by
      have : B.endSideAt (p, false) ≤ weightSegment 3 := hw.1
      revert this
      generalize B.endSideAt (p, false) = a
      revert a; decide
    have hz : B.endSideAt (B.hop 2 (p, false)) = 2 := B.endSideAt_hop (by rw [ha]; decide)
    rcases hr : B.hop 2 (p, false) with ⟨r, y⟩
    rw [hr] at hz
    have hback : B.hop 0 (r, y) = (p, false) := by rw [← hr, B.hop_hop, B.hop_self ha]
    obtain ⟨hl, hs⟩ := B.isSource_of_sides (r, !y) 3
      (Or.inr (Or.inr ⟨rfl, by simpa using hz⟩))
    simp [placeOrigin, hr, freeEdge, hl, step _ _ hl hs, placeImage, hback,
      B.pointEdge_of_isPoint (B.isPoint_three ha), placeEdge, Edge.scale]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B.transport (r, y)), B.transport_mul_transport,
      Matrix.one_mul, (B.lastLink_mul_lastLinkInv p 1).2]

/-- **The matching is perfect.** -/
theorem coneStep_coneBack (x : B.FreePlace ⊕ B.Cut) :
    ((B.coneStep x).comp B.coneBack = some (x, 1) ∧ B.coneBack x = none) ∨
      ((B.coneBack x).comp B.coneStep = some (x, 1) ∧ B.coneStep x = none) := by
  rcases x with ⟨⟨⟨p, y⟩, l⟩, hl⟩ | x
  · by_cases hup : B.isUp (p, y)
    · refine Or.inl ⟨?_, by simp [coneBack, hup]⟩
      have hv := B.isFreePlace_not hup hl
      simp [coneStep, hup, freeEdge, hv, coneBack, B.isUp_not, hl, Edge.scale,
        B.transport_mul_transport]
    · by_cases hv : B.IsFreePlace (p, !y) l
      · refine Or.inr ⟨?_, by simp [coneStep, hup, hv]⟩
        simp [coneStep, hup, freeEdge, hv, coneBack, B.isUp_not, hl, Edge.scale,
          B.transport_mul_transport]
      · refine Or.inl ⟨?_, by simp [coneBack, hup, freeEdge, hv]⟩
        rw [show B.coneStep (Sum.inl ⟨((p, y), l), hl⟩) = B.placeEdge (B.placeImage (p, y) l) by
          simp [coneStep, hup, hv]]
        exact B.placeOrigin_placeImage hl ⟨Bool.not_eq_true _ ▸ hup, hv⟩
  · exact Or.inr ⟨B.placeImage_placeOrigin x, rfl⟩

end ArcSystem

end BorderedFloer.CurvePairing
