import Canon.DGGPR.StateSpace.Proofs.Words.CycleReading
import Canon.DGGPR.StateSpace.Proofs.Words.Reading

/-!
# Opened words with a colour for every red cycle, read as plain words

The reading of the coupons, extended to words.

## Main results

* `DGGPR.isPlain_readWord_cycleReading`: the coupons of the reading are blue.
* `DGGPR.readWord_map_mapColours`: the reading with red labels.
* `DGGPR.sameBetween_map_readWord`: **the reading has the value of the word** for all labels.
* `DGGPR.isReadable_map_mapColours`: a word with red labels filled in is readable.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

namespace DGGPR

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [HasZeroMorphisms C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {G : C}
  {base : C → Prop} {n : ℕ} {S T M : List (TangleEnd (C ⊕ Fin n))}
  {w : List (Slice (C ⊕ Fin n) (CycleBox F n))}

/-- **The reading of a word is plain** beside a strand of an old colour in `base`. -/
theorem isPlain_readWord_cycleReading (hw : IsPath S w T) (hM : IsBased (cycleBase base n) M) :
    IsPlain (fun c : C ⊕ Fin n => c.isRight) (S ++ M) (T ++ M)
      (readWord (cycleReading i G base) w M) := by
  induction w generalizing S with
  | nil =>
    obtain rfl := hw
    exact .nil _
  | cons x w ih =>
    obtain ⟨l, g, r⟩ := x
    obtain ⟨rfl, hw⟩ := hw
    rw [readWord_cons]
    refine IsPlain.append (T := l ++ (g.tgt ++ (r ++ M))) ?_ (by simpa [Slice.tgt] using ih hw)
    have h : IsPlain (fun c : C ⊕ Fin n => c.isRight) (g.src ++ (r ++ M)) (g.tgt ++ (r ++ M))
        (readGen (cycleReading i G base) (r ++ M) g) := by
      cases g with
      | coupon box => exact isPlain_cycleReading box (hM.append_left r)
      | _ =>
        exact .of_gen ⟨by simp [Slice.src], by simp [IsPath, Slice.tgt]⟩ (by simp [readGen])
    simpa [Slice.src] using h.left l

/-- **The reading of a word with red labels filled in.** -/
theorem readWord_map_mapColours {red : C → Prop} {X : Fin n → C} (hX : ∀ a, red (X a))
    (hb : ∀ Y, base Y → ¬ red Y)
    (hw : ∀ x ∈ w, ∀ a ∈ x.src ++ x.tgt, ∀ P : C, a.1 = .inl P → ¬ red P)
    (M : List (TangleEnd (C ⊕ Fin n))) :
    readWord (legReading i G red base)
        (w.map (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X)))
        (M.map (Prod.map (Sum.elim _root_.id X) _root_.id)) =
      (readWord (cycleReading i G base) w M).map
        (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X)) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨l, g, r⟩ := x
    rw [List.map_cons, readWord_cons, readWord_cons, List.map_append, map_mapColours_whisker,
      ih fun y hy => hw y (List.mem_cons_of_mem _ hy)]
    congr 1
    have h : readGen (legReading i G red base)
        ((r ++ M).map (Prod.map (Sum.elim _root_.id X) _root_.id))
        (g.mapColours (Sum.elim _root_.id X) (fillBox i X)) =
        (readGen (cycleReading i G base) (r ++ M) g).map
          (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X)) := by
      cases g with
      | coupon box =>
        refine (map_mapColours_cycleReading hX hb box (fun a ha P hP => ?_) (r ++ M)).symm
        refine hw _ List.mem_cons_self a ?_ P hP
        simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.mem_append] at ha ⊢
        tauto
      | _ => rfl
    rw [← h, List.map_append]
    rfl

/-- **The reading has the value of the word** for all labels of the cycles. -/
theorem sameBetween_map_readWord (hi : IsDualCoend (𝟭 C) F i)
    (h : HasFingers (toRightCoendLeg i) G base) (X : Fin n → C) (hw : IsPath S w T)
    (hM : IsBased (cycleBase base n) M) :
    SameBetween ((S ++ M).map (Prod.map (Sum.elim _root_.id X) _root_.id))
      ((T ++ M).map (Prod.map (Sum.elim _root_.id X) _root_.id))
      ((readWord (cycleReading i G base) w M).map
        (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X)))
      ((w.map (Slice.whisker · [] M)).map
        (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X))) := by
  induction w generalizing S with
  | nil =>
    obtain rfl := hw
    exact .refl rfl
  | cons x w ih =>
    obtain ⟨l, g, r⟩ := x
    obtain ⟨rfl, hw⟩ := hw
    rw [readWord_cons, List.map_append, map_mapColours_whisker]
    have e : SameBetween ((g.src ++ (r ++ M)).map (Prod.map (Sum.elim _root_.id X) _root_.id))
        ((g.tgt ++ (r ++ M)).map (Prod.map (Sum.elim _root_.id X) _root_.id))
        ((readGen (cycleReading i G base) (r ++ M) g).map
          (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X)))
        [⟨[], g.mapColours (Sum.elim _root_.id X) (fillBox i X),
          (r ++ M).map (Prod.map (Sum.elim _root_.id X) _root_.id)⟩] := by
      cases g with
      | coupon box => exact sameBetween_map_cycleReading hi h X box (hM.append_left r)
      | _ =>
        refine .refl ⟨?_, ?_⟩
        · simp [Slice.src, Generator.src, Slice.mapColours, Generator.mapColours, TangleEnd.flip]
        · simp [IsPath, Slice.tgt, Generator.tgt, Slice.mapColours, Generator.mapColours,
            TangleEnd.flip]
    have e₁ := (e.whisker (l.map (Prod.map (Sum.elim _root_.id X) _root_.id)) []).append (by
      simpa [Slice.tgt] using ih hw)
    simpa [Slice.src, Slice.whisker, Slice.mapColours, Function.comp_def] using e₁

/-- **A word with red labels filled in is readable.** -/
theorem isReadable_map_mapColours {red : C → Prop} {I : ObjectProperty C}
    {hj : IsRightDualCoend F (toRightCoendLeg i)} {α : 𝟙_ C ⟶ F} {hI : ModifiedTrace.IsIdeal I}
    {k : Type w} [Zero k] {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
    {ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f)}
    (h : HasFingers (toRightCoendLeg i) G fun X => ¬ red X ∧ I X) (hG : ¬ red G) (hF : ¬ red F)
    (hF' : ¬ red (Fᘁ : C)) {X : Fin n → C} (hX : ∀ a, red (X a))
    (hw : ∀ x ∈ w, ∀ a ∈ x.src ++ x.tgt, ∀ P : C, a.1 = .inl P → ¬ red P) :
    IsReadable (legReading i G red fun X => ¬ red X ∧ I X) (valueExchange hj α red hI ht)
      (w.map (Slice.mapColours (Sum.elim _root_.id X) (fillBox i X))) := by
  intro x hx s t box hg
  obtain ⟨⟨l, g, r⟩, hy, rfl⟩ := List.mem_map.1 hx
  cases g with
  | @coupon s' t' b =>
    cases hg
    cases b with
    | blue f =>
      refine isFamily_legReading_of_blue _ fun e he => ?_
      rw [← List.map_append] at he
      obtain ⟨⟨c, o⟩, hc, rfl⟩ := List.mem_map.1 he
      have hl := f.2 _ hc
      cases c with
      | inl Y =>
        refine hw _ hy (.inl Y, o) ?_ Y rfl
        simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.mem_append] at hc ⊢
        tauto
      | inr a => simp at hl
    | coend a => exact isFamily_legReading_coendBox h hG hF (hX a)
    | endLeg a => exact isFamily_legReading_endBox h hG hF hF' (hX a)
  | crossing a b o => simp [Slice.mapColours, Generator.mapColours] at hg
  | cup a => simp [Slice.mapColours, Generator.mapColours] at hg
  | cap a => simp [Slice.mapColours, Generator.mapColours] at hg

end DGGPR

end
