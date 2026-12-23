import Canon.DGGPR.StateSpace.Proofs.GraphValue.Words
import Canon.DGGPR.StateSpace.Proofs.Words.Legs

/-!
# Words with a colour for every red cycle, read as plain words

In a word with a new colour for each red cycle the bichrome coupons are read as words with fingers
from strands of old colours.  For all labels of the cycles these have the values of the coupons, and
for red labels they are the readings of the coupons with these labels.

## Main definitions

* `DGGPR.cycleReading`: the reading of the coupons.

## Main results

* `DGGPR.isPlain_cycleReading`: the coupons of the reading are blue.
* `DGGPR.map_mapColours_cycleReading`: the reading with red labels.
* `DGGPR.sameBetween_map_cycleReading`: **the reading has the value of the coupon**.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

namespace DGGPR

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [HasZeroMorphisms C] {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (G : C)
  (base : C → Prop) {n : ℕ}

/-- The old colours in `base` among the colours with a new one for each cycle. -/
abbrev cycleBase (n : ℕ) : C ⊕ Fin n → Prop :=
  Sum.elim base fun _ => False

variable {base} in
/-- The coupon of a finger from a strand of an old colour. -/
def cycleFinger : ∀ p : TangleEnd (C ⊕ Fin n), cycleBase base n p.1 →
    CycleBox F n [p] [(.inl G, false), (.inl G, true), (.inl F, true), p]
  | (.inl P, o), _ => .blue ⟨fingerBox (toRightCoendLeg i) G (P, o), by simp⟩
  | (.inr _, _), h => h.elim

variable (F n) in
/-- The evaluation of `F` as a coupon between old colours. -/
def cycleEval : CycleBox F n [(.inl (Fᘁ : C), true), (.inl F, true)] [] :=
  .blue ⟨evalBox F, by simp⟩

/-- **The reading of the bichrome coupons** in a word with a new colour for each cycle. -/
def cycleReading : ∀ ⦃s t : List (TangleEnd (C ⊕ Fin n))⦄, CycleBox F n s t →
    List (TangleEnd (C ⊕ Fin n)) → List (Slice (C ⊕ Fin n) (CycleBox F n))
  | _, _, .blue f, M => [⟨[], .coupon (.blue f), M⟩]
  | _, _, .coend a, M => legWord (base := cycleBase base n) (cycleFinger i G) (.inr a, true) M
  | _, _, .endLeg a, M =>
    endWord (base := cycleBase base n) (cycleFinger i G) (cycleEval F n) (.inr a) M

variable {i G base} {X : Fin n → C}

/-- The coupon of a finger with labels filled in. -/
theorem fillBox_cycleFinger (X : Fin n → C) (p : TangleEnd (C ⊕ Fin n))
    (hp : cycleBase base n p.1) :
    fillBox i X (cycleFinger i G p hp) =
      fingerBox (toRightCoendLeg i) G (Prod.map (Sum.elim _root_.id X) _root_.id p) := by
  obtain ⟨P | a, o⟩ := p
  · exact (Category.id_comp _).trans (Category.comp_id (fingerBox (toRightCoendLeg i) G (P, o)))
  · exact hp.elim

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- The evaluation with labels filled in. -/
theorem fillBox_cycleEval (X : Fin n → C) : fillBox i X (cycleEval F n) = evalBox F :=
  (Category.id_comp _).trans (Category.comp_id (evalBox F))

/-- **The reading with red labels filled in** is that of the bichrome coupons with red labels. -/
theorem map_mapColours_cycleReading {red : C → Prop} (hX : ∀ a, red (X a))
    (hb : ∀ Y, base Y → ¬ red Y) {s t : List (TangleEnd (C ⊕ Fin n))} (box : CycleBox F n s t)
    (hbox : ∀ a ∈ s ++ t, ∀ Y : C, a.1 = .inl Y → ¬ red Y) (M : List (TangleEnd (C ⊕ Fin n))) :
    (cycleReading i G base box M).map (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X)) =
      legReading i G red base (fillBox i X box)
        (M.map (Prod.map (Sum.elim _root_.id X) _root_.id)) := by
  have hx : ∀ c : C ⊕ Fin n, base (Sum.elim _root_.id X c) ↔ cycleBase base n c := by
    rintro (P | a)
    · exact Iff.rfl
    · exact iff_false_intro fun h => hb _ h (hX a)
  cases box with
  | blue f =>
    refine Eq.trans ?_ (legReading_of_blue (fillBox i X (.blue f)) (fun e he => ?_) _).symm
    · simp [cycleReading, Slice.mapColours, Generator.mapColours]
    · rw [← List.map_append] at he
      obtain ⟨⟨c, o⟩, hc, rfl⟩ := List.mem_map.1 he
      have hl := f.2 _ hc
      cases c with
      | inl Y => exact hbox _ hc Y rfl
      | inr a => simp at hl
  | coend a =>
    refine Eq.trans (map_mapColours_legWord _ _ (fun p hp _ => fillBox_cycleFinger X p hp)
      (Sum.inr a, true) fun e _ => hx e.1) (legReading_coendBox (hX a) _).symm
  | endLeg a =>
    refine Eq.trans (map_mapColours_endWord (base' := base)
      (h' := fun p _ => fingerBox (toRightCoendLeg i) G p) _ _
      (fun p hp _ => fillBox_cycleFinger X p hp) (cycleEval F n) (Sum.inr a) (hx _)
        fun e _ => hx e.1) ?_
    rw [fillBox_cycleEval]
    exact (legReading_endBox (hX a) _).symm

/-- **The reading is plain** beside a strand of an old colour in `base`: its coupons are blue. -/
theorem isPlain_cycleReading {s t : List (TangleEnd (C ⊕ Fin n))} (box : CycleBox F n s t)
    {M : List (TangleEnd (C ⊕ Fin n))} (hM : IsBased (cycleBase base n) M) :
    IsPlain (fun c : C ⊕ Fin n => c.isRight) (s ++ M) (t ++ M) (cycleReading i G base box M) := by
  have hb : ∀ c : C ⊕ Fin n, cycleBase base n c → ¬ (c.isRight = true) := by
    rintro (P | a) hc
    · simp
    · exact hc.elim
  cases box with
  | blue f =>
    refine ⟨⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩, ?_⟩
    rintro y hy s' t' box' hbox a ha
    obtain rfl := List.mem_singleton.1 hy
    cases hbox
    have hl := f.2 a ha
    obtain ⟨P | b, o⟩ := a
    · simp
    · simp at hl
  | coend a => exact isPlain_legWord (cycleFinger i G) hM hb (by simp) (by simp) (Sum.inr a, true)
  | endLeg a =>
    exact isPlain_endWord (cycleFinger i G) hM hb (by simp) (by simp) (by simp) (cycleEval F n)
      (Sum.inr a)

/-- The words in the place of the coaction with labels filled in. -/
theorem sameBetween_map_coactionWord (h : HasFingers (toRightCoendLeg i) G base) (X : Fin n → C)
    (e : TangleEnd (C ⊕ Fin n)) {M : List (TangleEnd (C ⊕ Fin n))}
    (hM : IsBased (cycleBase base n) M) :
    SameBetween (Prod.map (Sum.elim _root_.id X) _root_.id e ::
        M.map (Prod.map (Sum.elim _root_.id X) _root_.id))
      (Prod.map (Sum.elim _root_.id X) _root_.id e :: (F, true) ::
        M.map (Prod.map (Sum.elim _root_.id X) _root_.id))
      ((coactionWord (base := cycleBase base n) (cycleFinger i G) e M).map
        (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X)))
      [⟨[], .coupon (coactionBox (toRightCoendLeg i) (Prod.map (Sum.elim _root_.id X) _root_.id e)),
        M.map (Prod.map (Sum.elim _root_.id X) _root_.id)⟩] := by
  obtain ⟨A, B, p, hp, rfl, he⟩ := exists_coactionWord_eq (base := cycleBase base n)
    (cycleFinger i G) e hM
  have hp' : base (Prod.map (Sum.elim _root_.id X) _root_.id p).1 := by
    obtain ⟨P | a, o⟩ := p
    · exact hp
    · exact hp.elim
  rw [he, map_mapColours_whisker, map_mapColours_fingerWord, fillBox_cycleFinger]
  simpa [Slice.whisker] using (sameBetween_fingerWord (h.same hp' _)
    (A.map (Prod.map (Sum.elim _root_.id X) _root_.id))).whisker []
      (B.map (Prod.map (Sum.elim _root_.id X) _root_.id))

/-- **The reading has the value of the coupon** for all labels of the cycles. -/
theorem sameBetween_map_cycleReading (hi : IsDualCoend (𝟭 C) F i)
    (h : HasFingers (toRightCoendLeg i) G base) (X : Fin n → C)
    {s t : List (TangleEnd (C ⊕ Fin n))} (box : CycleBox F n s t)
    {M : List (TangleEnd (C ⊕ Fin n))} (hM : IsBased (cycleBase base n) M) :
    SameBetween ((s ++ M).map (Prod.map (Sum.elim _root_.id X) _root_.id))
      ((t ++ M).map (Prod.map (Sum.elim _root_.id X) _root_.id))
      ((cycleReading i G base box M).map (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X)))
      [⟨[], .coupon (fillBox i X box), M.map (Prod.map (Sum.elim _root_.id X) _root_.id)⟩] := by
  cases box with
  | blue f =>
    refine .refl ⟨?_, ?_⟩
    · simp [Slice.src, Slice.mapColours, Generator.mapColours, Generator.src]
    · simp [IsPath, Slice.tgt, Slice.mapColours, Generator.mapColours, Generator.tgt]
  | coend a =>
    have e := sameBetween_coendBox (X := X a)
      (sameBetween_map_coactionWord h X (Sum.inr a, true) hM)
    rw [cycleReading, map_mapColours_legWord_eq, List.map_append, List.map_append]
    exact e
  | endLeg a =>
    have e := sameBetween_endBox hi (X := X a) (sameBetween_map_coactionWord h X (Sum.inr a, false)
      (hM.append_left [(Sum.inr a, true), (Sum.inr a, false)]))
    rw [← fillBox_cycleEval (i := i) X] at e
    rw [cycleReading, map_mapColours_endWord_eq, map_mapColours_legWord_eq, List.map_append,
      List.map_append]
    exact e

end DGGPR

end
