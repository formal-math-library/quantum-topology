/-
The arcs of twisted pieces.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.Arcs

/-!
# Twisting arcs

The Dehn twist turns pieces with matched ends into new ones.  A piece in `ι₀` gets a second piece
in `ι₁` after it, joined to it by a short arc.  An arc between the sides `2` and `3` makes the
second piece at its first end and the piece at its other end cancel; the first end then continues
along the arc that leaves the other side of the piece that went away.

## Main definitions

* `BorderedFloer.CurveTwist.Arcs.IsCut`: the pieces at such arcs.
* `BorderedFloer.CurveTwist.Arcs.twist`: the twisted arcs.
-/

noncomputable section

namespace BorderedFloer.CurveTwist

open Matrix TorusAlgebra CurveClassification

namespace Arcs

variable {X : Type*} {n : ℕ} (P : Arcs X n)

/-- The piece lies at an arc between the sides `2` and `3`. -/
def IsCut (x : X) : Prop :=
  (P.arc (x, true)).2 = true

instance (x : X) : Decidable (P.IsCut x) := inferInstanceAs (Decidable (_ = _))

/-- The piece at the other end of the arc from the high end. -/
def partner (x : X) : X :=
  (P.arc (x, true)).1

variable {P}

/-- At a cut the arc joins the two high ends. -/
theorem IsCut.arc_eq {x : X} (h : P.IsCut x) : P.arc (x, true) = (P.partner x, true) :=
  Prod.ext rfl h

/-- The partner of a cut piece is cut, with the first piece as its partner. -/
theorem IsCut.partner {x : X} (h : P.IsCut x) :
    P.IsCut (P.partner x) ∧ P.partner (P.partner x) = x := by
  have e : P.arc (P.partner x, true) = (x, true) := by rw [← h.arc_eq, P.arc_arc]
  exact ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩

/-- A cut joins the two handles. -/
theorem IsCut.idem_partner {x : X} (h : P.IsCut x) : P.idem (P.partner x) = P.idem x + 1 := by
  have hne := P.side_arc_ne (x, true)
  rw [h.arc_eq] at hne
  simp only at hne
  generalize P.idem (P.partner x) = a at hne
  generalize P.idem x = b at hne
  revert hne
  revert a b
  decide

/-- The high end of an uncut piece has no cut piece at the other end. -/
theorem not_isCut_of_arc {e : X × Bool} (he : e.2 = true → ¬ P.IsCut e.1)
    (h : (P.arc e).2 = true) : ¬ P.IsCut (P.arc e).1 := fun hc => by
  have e' : P.arc (P.arc e) = (P.partner (P.arc e).1, true) := by
    rw [← hc.arc_eq]; congr 1; exact Prod.ext rfl h
  rw [P.arc_arc] at e'
  refine he (congrArg Prod.snd e') ?_
  rw [congrArg Prod.fst e']
  exact hc.partner.1

variable (P)

/-- The pieces after the twist. -/
abbrev TwistPiece : Type _ :=
  {x // P.idem x = 0 ∨ ¬ P.IsCut x} ⊕ {x // P.idem x = 0 ∧ ¬ P.IsCut x}

/-- The handles of the pieces after the twist. -/
def twistPieceIdem : P.TwistPiece → ZMod 2 :=
  Sum.elim (fun x => P.idem x.1) fun _ => 1

/-- The short arcs from a piece in `ι₀` to its second piece. -/
def IsInternal : P.TwistPiece × Bool → Prop
  | (.inl x, b) => b = true ∧ P.idem x.1 = 0 ∧ ¬ P.IsCut x.1
  | (.inr _, b) => b = false

instance (e : P.TwistPiece × Bool) : Decidable (P.IsInternal e) := by
  rcases e with ⟨x | x, b⟩ <;> simp only [IsInternal] <;> infer_instance

/-- The end before the twist from which an arc after the twist continues. -/
def source : P.TwistPiece × Bool → X × Bool
  | (.inl x, b) =>
    if b = true ∧ P.idem x.1 = 0 ∧ P.IsCut x.1 then (P.partner x.1, false) else (x.1, b)
  | (.inr x, _) => (x.1, true)

/-- The matrix passed on the way to the source. -/
def detour : P.TwistPiece × Bool → GL (Fin n) (ZMod 2)
  | (.inl x, b) => if b = true ∧ P.idem x.1 = 0 ∧ P.IsCut x.1 then P.glue (x.1, true) else 1
  | (.inr _, _) => 1

/-- The end after the twist at which an arc ends. -/
def target (e : X × Bool) (h : e.2 = true → ¬ P.IsCut e.1) : P.TwistPiece × Bool :=
  if hb : e.2 = true then
    if hi : P.idem e.1 = 0 then (.inr ⟨e.1, hi, h hb⟩, true) else (.inl ⟨e.1, .inr (h hb)⟩, true)
  else if hc : P.idem e.1 = 1 ∧ P.IsCut e.1 then
    (.inl ⟨P.partner e.1, .inl (by rw [hc.2.idem_partner, hc.1]; decide)⟩, true)
  else (.inl ⟨e.1, by
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (P.idem e.1) with h0 | h1
    · exact .inl h0
    · exact .inr fun hn => hc ⟨h1, hn⟩⟩, false)

variable {P}

/-- The source of an arc is no high end of a cut piece. -/
theorem source_not_isCut {e : P.TwistPiece × Bool} (_h : ¬ P.IsInternal e) :
    (P.source e).2 = true → ¬ P.IsCut (P.source e).1 := by
  rcases e with ⟨⟨x, hx⟩ | ⟨x, hx⟩, b⟩
  · simp only [source]
    split_ifs with hc
    · simp
    · intro hb hcut
      exact hx.elim (fun h0 => hc ⟨hb, h0, hcut⟩) fun hn => hn hcut
  · exact fun _ => hx.2

/-- The source of the target of an arc is its end. -/
theorem source_target (e : X × Bool) (h : e.2 = true → ¬ P.IsCut e.1) :
    P.source (P.target e h) = e ∧ ¬ P.IsInternal (P.target e h) := by
  obtain ⟨x, b⟩ := e
  cases b
  · by_cases hc : P.idem x = 1 ∧ P.IsCut x
    · simp [target, source, IsInternal, hc, hc.2.idem_partner, hc.2.partner, show (1 : ZMod 2) + 1 = 0 from rfl]
    · simp [target, source, IsInternal, hc]
  · by_cases hi : P.idem x = 0
    · simp [target, source, IsInternal, hi]
    · simp [target, source, IsInternal, hi]

/-- An end that is not internal is the target of its source. -/
theorem target_source {e : P.TwistPiece × Bool} (he : ¬ P.IsInternal e) (f : X × Bool)
    (h : f.2 = true → ¬ P.IsCut f.1) (hf : f = P.source e) : P.target f h = e := by
  subst hf
  rcases e with ⟨⟨x, hx⟩ | ⟨x, hx⟩, b⟩
  · by_cases hc : b = true ∧ P.idem x = 0 ∧ P.IsCut x
    · have e1 : P.source (.inl ⟨x, hx⟩, b) = (P.partner x, false) := if_pos hc
      simp only [target, e1, Bool.false_eq_true, dite_false]
      rw [dif_pos ⟨by rw [hc.2.2.idem_partner, hc.2.1]; decide, hc.2.2.partner.1⟩]
      simp [hc.1, hc.2.2.partner.2]
    · have e1 : P.source (.inl ⟨x, hx⟩, b) = (x, b) := if_neg hc
      cases b
      · simp only [target, e1, Bool.false_eq_true, dite_false]
        rw [dif_neg fun hn => hx.elim (fun h0 => by rw [h0] at hn; exact absurd hn.1 (by decide))
          fun hh => hh hn.2]
      · have hi : P.idem x ≠ 0 := fun h0 => he ⟨rfl, h0, fun hcut => hc ⟨rfl, h0, hcut⟩⟩
        simp only [target, e1, dite_true]
        rw [dif_neg hi]
  · have hb : b = true := by simpa [IsInternal] using he
    subst hb
    simp [target, source, hx.1]

variable (P)

/-- The other end of a short arc. -/
def internalPartner : P.TwistPiece × Bool → P.TwistPiece × Bool
  | (.inl x, b) => if h : P.idem x.1 = 0 ∧ ¬ P.IsCut x.1 then (.inr ⟨x.1, h⟩, false) else (.inl x, b)
  | (.inr x, _) => (.inl ⟨x.1, .inl x.2.1⟩, true)

/-- The arcs after the twist. -/
def twistArc (e : P.TwistPiece × Bool) : P.TwistPiece × Bool :=
  if h : P.IsInternal e then P.internalPartner e
  else P.target (P.arc (P.source e)) (P.not_isCut_of_arc (source_not_isCut h))

/-- The matrices along the arcs after the twist. -/
def twistGlue (e : P.TwistPiece × Bool) : GL (Fin n) (ZMod 2) :=
  if P.IsInternal e then 1
  else P.detour e * P.glue (P.source e) * (P.detour (P.twistArc e))⁻¹

/-- The side classes before and after the twist. -/
def sideKind (k : Fin 4) : Fin 3 :=
  if k = 0 then 0 else if k = 3 then 2 else 1

/-- The kind of a side seen from the source. -/
theorem sideKind_source {e : P.TwistPiece × Bool} (he : ¬ P.IsInternal e) :
    sideKind (endSide (P.twistPieceIdem e.1) e.2) =
      if (P.source e).2 then 2 else if P.idem (P.source e).1 = 0 then 0 else 1 := by
  rcases e with ⟨⟨x, hx⟩ | ⟨x, hx⟩, b⟩
  · by_cases hc : b = true ∧ P.idem x = 0 ∧ P.IsCut x
    · rw [show P.source (.inl ⟨x, hx⟩, b) = (P.partner x, false) from if_pos hc]
      simp [twistPieceIdem, hc.1, hc.2.1, hc.2.2.idem_partner, endSide, sideKind]
    · rw [show P.source (.inl ⟨x, hx⟩, b) = (x, b) from if_neg hc]
      show sideKind (endSide (P.idem x) b) = if b then 2 else if P.idem x = 0 then 0 else 1
      have : b = true → P.idem x ≠ 0 := fun hb h0 =>
        he ⟨hb, h0, fun hcut => hc ⟨hb, h0, hcut⟩⟩
      generalize P.idem x = z at this ⊢
      clear hc he
      revert this
      revert z b
      decide
  · have hb : b = true := by simpa [IsInternal] using he
    subst hb
    simp [twistPieceIdem, source, endSide, sideKind]

/-- The twisted arcs. -/
def twist : Arcs P.TwistPiece n where
  idem := P.twistPieceIdem
  arc := P.twistArc
  glue := P.twistGlue
  arc_arc e := by
    by_cases h : P.IsInternal e
    · rcases e with ⟨⟨x, hx⟩ | ⟨x, hx⟩, b⟩
      · obtain ⟨rfl, hi, hc⟩ := h
        simp [twistArc, IsInternal, internalPartner, hi, hc]
      · obtain rfl : b = false := h
        simp [twistArc, IsInternal, internalPartner, hx.1, hx.2]
    · have e₁ : P.twistArc e =
          P.target (P.arc (P.source e)) (P.not_isCut_of_arc (source_not_isCut h)) := dif_neg h
      obtain ⟨hs, hn⟩ := source_target (P := P) (P.arc (P.source e))
        (P.not_isCut_of_arc (source_not_isCut h))
      rw [e₁, twistArc, dif_neg hn]
      exact target_source h _ _ (by rw [hs, P.arc_arc])
  glue_arc e := by
    by_cases h : P.IsInternal e
    · have h' : P.IsInternal (P.twistArc e) := by
        rw [twistArc, dif_pos h]
        rcases e with ⟨⟨x, hx⟩ | ⟨x, hx⟩, b⟩
        · obtain ⟨rfl, hi, hc⟩ := h
          simp [IsInternal, internalPartner, hi, hc]
        · simp [IsInternal, internalPartner, hx.1, hx.2]
      simp [twistGlue, h, h']
    · have e₁ : P.twistArc e =
          P.target (P.arc (P.source e)) (P.not_isCut_of_arc (source_not_isCut h)) := dif_neg h
      obtain ⟨hs, hn⟩ := source_target (P := P) (P.arc (P.source e))
        (P.not_isCut_of_arc (source_not_isCut h))
      have hn' : ¬ P.IsInternal (P.twistArc e) := by rw [e₁]; exact hn
      have back : P.twistArc (P.twistArc e) = e := by
        rw [e₁, twistArc, dif_neg hn]
        exact target_source h _ _ (by rw [hs, P.arc_arc])
      rw [twistGlue, twistGlue, if_neg h, if_neg hn', back,
        show P.source (P.twistArc e) = P.arc (P.source e) by rw [e₁, hs], P.glue_arc]
      group
  side_arc_ne e := by
    by_cases h : P.IsInternal e
    · rw [twistArc, dif_pos h]
      rcases e with ⟨⟨x, hx⟩ | ⟨x, hx⟩, b⟩
      · obtain ⟨rfl, hi, hc⟩ := h
        simp [internalPartner, twistPieceIdem, endSide, hi, hc]
      · obtain rfl : b = false := h
        simp [internalPartner, twistPieceIdem, endSide, hx.1]
    · rw [twistArc, dif_neg h]
      obtain ⟨hs, hn⟩ := source_target (P := P) (P.arc (P.source e))
        (P.not_isCut_of_arc (source_not_isCut h))
      intro heq
      have hk := (P.sideKind_source hn).symm.trans
        ((congrArg sideKind heq).trans (P.sideKind_source h))
      rw [hs] at hk
      have hside := P.side_arc_ne (P.source e)
      have hcut := P.source_not_isCut h
      generalize hsrc : P.source e = s at hk hside hcut
      obtain ⟨x, b⟩ := s
      cases b
      · generalize P.idem x = z at hk hside
        generalize P.idem (P.arc (x, false)).1 = z' at hk hside
        generalize (P.arc (x, false)).2 = b' at hk hside
        simp only at hk hside
        have key : ∀ (z z' : ZMod 2) (b' : Bool),
            ((if b' = true then 2 else if z' = 0 then 0 else 1) =
              if z = 0 then (0 : Fin 3) else 1) → endSide z' b' ≠ endSide z false → False := by
          decide
        exact key z z' b' (by simpa using hk) hside
      · have hne : ¬ (P.arc (x, true)).2 = true := hcut rfl
        simp [hne] at hk
        split_ifs at hk <;> exact absurd hk (by decide)

end Arcs

end BorderedFloer.CurveTwist
