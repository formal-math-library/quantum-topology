import Canon.DGGPR.StateSpace.Proofs.Words.CoactionFamily
import Canon.DGGPR.StateSpace.Proofs.Words.LegValue

/-!
# The bichrome coupons read as plain words

A bichrome coupon joins a red strand with a strand of the coend or of its dual, the end.  Beside a
projective strand it is read as a plain word, with a finger from that strand to the red one.

## Main definitions

* `DGGPR.coendBox`, `DGGPR.endBox`: the bichrome coupons.
* `DGGPR.HasFingers`: there are fingers from the strands of some colours.
* `DGGPR.legReading`: the reading of bichrome coupons.

## Main results

* `DGGPR.hasFingers_of_copairing`: there are fingers from projective strands.
* `DGGPR.isFamily_legReading_coendBox`, `DGGPR.isFamily_legReading_endBox`: **bichrome coupons are
  read as natural families**.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

namespace DGGPR

universe w v u

section Family

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {red base b : κ → Prop} {R : Exchange Coupon red base} {F G F' : κ}
  {h : ∀ p : TangleEnd κ, b p.1 → Coupon [p] [(G, false), (G, true), (F, true), p]}

/-- The words of a leg form a natural family when those in the place of the coaction do. -/
theorem isFamily_legWord {e : TangleEnd κ} (he : IsFamily R [e] [e, (F, true)] (coactionWord h e)) :
    IsFamily R [e.flip, e] [(F, true)] (legWord h e) := by
  have hc : IsPlain (Coupon := Coupon) red [e.flip, e, (F, true)] [(F, true)]
      [⟨[], .cap e.flip, [(F, true)]⟩] :=
    .of_gen ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
      (by simp)
  exact (he.left [e.flip]).comp (.of_plain hc)

/-- The words of a coupon above which a strand leaves and comes back form a natural family when
those in the place of the coaction do. -/
theorem isFamily_endWord {x : κ}
    (he : IsFamily R [(x, false)] [(x, false), (F, true)] (coactionWord h (x, false)))
    (ev : Coupon [(F', true), (F, true)] []) (hF : ¬ red F) (hF' : ¬ red F') :
    IsFamily R [(F', true)] [(x, true), (x, false)] (endWord h ev x) := by
  have h₁ : IsPlain (Coupon := Coupon) red [(F', true)]
      [(F', true), (x, true), (x, false), (x, true), (x, false)]
      [⟨[(F', true)], .cup (x, true), []⟩,
        ⟨[(F', true), (x, true)], .cup (x, false), [(x, false)]⟩] :=
    .of_gen ⟨rfl, rfl, rfl⟩ (by simp)
  have h₂ : IsPlain (Coupon := Coupon) red [(F', true), (F, true), (x, true), (x, false)]
      [(x, true), (x, false)] [⟨[], .coupon ev, [(x, true), (x, false)]⟩] := by
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    rintro y hy s t box hb a ha
    obtain rfl := List.mem_singleton.1 hy
    cases hb
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  exact (IsFamily.of_plain h₁).comp ((((isFamily_legWord he).right [(x, true), (x, false)]).left
    [(F', true)]).comp (.of_plain h₂))

end Family

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

/-- The structure morphism of the coend `F` at `X` as a coupon. -/
def coendBox (X : C) : Box C [(X, false), (X, true)] [(F, true)] :=
  show (Xᘁ : C) ⊗ (X ⊗ 𝟙_ C) ⟶ F ⊗ 𝟙_ C from
    (Xᘁ : C) ◁ (ρ_ X).hom ≫ toRightCoendLeg i X ≫ (ρ_ F).inv

/-- The structure morphism of the end `Fᘁ` at `X` as a coupon. -/
def endBox (X : C) : Box C [((Fᘁ : C), true)] [(X, true), (X, false)] :=
  show (Fᘁ : C) ⊗ 𝟙_ C ⟶ X ⊗ ((Xᘁ : C) ⊗ 𝟙_ C) from
    (ρ_ (Fᘁ : C)).hom ≫ endLeg i X ≫ X ◁ (ρ_ (Xᘁ : C)).inv

variable (F) in
/-- The evaluation of `F` as a coupon. -/
def evalBox : Box C [((Fᘁ : C), true), (F, true)] [] :=
  show (Fᘁ : C) ⊗ (F ⊗ 𝟙_ C) ⟶ 𝟙_ C from (Fᘁ : C) ◁ (ρ_ F).hom ≫ ε_ F (Fᘁ : C)

variable [BraidedCategory C] [Canon.RibbonCategory C]

/-- The coaction on a strand that closes has the value of the coupon of the coend. -/
theorem same_coendBox (X : C) :
    Same [⟨[(X, false)], .coupon (coactionBox (toRightCoendLeg i) (X, true)), []⟩,
        ⟨[], .cap (X, false), [(F, true)]⟩] [⟨[], .coupon (coendBox i X), []⟩] := by
  refine ⟨[(X, false), (X, true)], [(F, true)], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  change 𝟙 (lineObj [(X, false), (X, true)]) ≫ Slice.eval id boxMap ⟨[(X, false)],
        .coupon (coactionBox (toRightCoendLeg i) (X, true)), []⟩ ≫
      𝟙 (lineObj [(X, false), (X, true), (F, true)]) ≫ Slice.eval id boxMap
        ⟨[], .cap (X, false), [(F, true)]⟩ ≫ 𝟙 (lineObj [(F, true)]) =
    𝟙 (lineObj [(X, false), (X, true)]) ≫ Slice.eval id boxMap ⟨[], .coupon (coendBox i X), []⟩ ≫
      𝟙 (lineObj [(F, true)])
  simp only [boxMap, Slice.eval, padEnds, Generator.eval, capMap, Generator.src,
    Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, Canon.tensorList_cons,
    Canon.tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, coactionBox,
    coendBox]
  have e := whiskerLeft_coaction_evaluation (toRightCoendLeg i) X
  dsimp only [endObject, signedObject, TangleEnd.flip, _root_.id, cond_true, cond_false,
    Bool.not_false]
  calc
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ◁ coaction (toRightCoendLeg i) X ⊗≫ ε_ X (Xᘁ : C) ▷ F ⊗≫ 𝟙 F) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [e]; monoidal

variable {i}

/-- Two minima, the coaction on the strand that comes down between them, a maximum and an evaluation
have the value of the coupon of the end. -/
theorem same_endBox (hi : IsDualCoend (𝟭 C) F i) (X : C) :
    Same [⟨[((Fᘁ : C), true)], .cup (X, true), []⟩,
        ⟨[((Fᘁ : C), true), (X, true)], .cup (X, false), [(X, false)]⟩,
        ⟨[((Fᘁ : C), true), (X, true)], .coupon (coactionBox (toRightCoendLeg i) (X, false)),
          [(X, true), (X, false)]⟩,
        ⟨[((Fᘁ : C), true)], .cap (X, true), [(F, true), (X, true), (X, false)]⟩,
        ⟨[], .coupon (evalBox F), [(X, true), (X, false)]⟩] [⟨[], .coupon (endBox i X), []⟩] := by
  refine ⟨[((Fᘁ : C), true)], [(X, true), (X, false)], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
    ?_⟩
  change 𝟙 (lineObj [((Fᘁ : C), true)]) ≫ Slice.eval id boxMap
        ⟨[((Fᘁ : C), true)], .cup (X, true), []⟩ ≫
      𝟙 (lineObj [((Fᘁ : C), true), (X, true), (X, false)]) ≫ Slice.eval id boxMap
        ⟨[((Fᘁ : C), true), (X, true)], .cup (X, false), [(X, false)]⟩ ≫
      𝟙 (lineObj [((Fᘁ : C), true), (X, true), (X, false), (X, true), (X, false)]) ≫
        Slice.eval id boxMap ⟨[((Fᘁ : C), true), (X, true)],
          .coupon (coactionBox (toRightCoendLeg i) (X, false)), [(X, true), (X, false)]⟩ ≫
      𝟙 (lineObj [((Fᘁ : C), true), (X, true), (X, false), (F, true), (X, true), (X, false)]) ≫
        Slice.eval id boxMap ⟨[((Fᘁ : C), true)], .cap (X, true),
          [(F, true), (X, true), (X, false)]⟩ ≫
      𝟙 (lineObj [((Fᘁ : C), true), (F, true), (X, true), (X, false)]) ≫
        Slice.eval id boxMap ⟨[], .coupon (evalBox F), [(X, true), (X, false)]⟩ ≫
          𝟙 (lineObj [(X, true), (X, false)]) =
    𝟙 (lineObj [((Fᘁ : C), true)]) ≫ Slice.eval id boxMap ⟨[], .coupon (endBox i X), []⟩ ≫
      𝟙 (lineObj [(X, true), (X, false)])
  simp only [boxMap, Slice.eval, padEnds, Generator.eval, capMap, cupMap, Generator.src,
    Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, Canon.tensorList_cons,
    Canon.tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, coactionBox,
    endBox, evalBox]
  have e := endLeg_eq hi X
  dsimp only [endObject, signedObject, TangleEnd.flip, _root_.id, cond_true, cond_false,
    Bool.not_false, Bool.not_true]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (Fᘁ : C) ⊗≫ (Fᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫
      (Fᘁ : C) ◁ X ◁ leftCoevaluation X ▷ (Xᘁ : C) ⊗≫
      ((Fᘁ : C) ◁ (X ◁ coaction (toRightCoendLeg i) (Xᘁ : C) ⊗≫ leftEvaluation X ▷ F ⊗≫ 𝟙 F) ≫
        ε_ F (Fᘁ : C)) ▷ (X ⊗ (Xᘁ : C)) ⊗≫ 𝟙 (X ⊗ (Xᘁ : C))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [e]; monoidal

/-- A word in the place of the coaction gives one in the place of a leg of the coend. -/
theorem sameBetween_coendBox {X : C} {M : List (TangleEnd C)} {w : List (Sl C)}
    (hw : SameBetween ((X, true) :: M) ((X, true) :: (F, true) :: M) w
      [⟨[], .coupon (coactionBox (toRightCoendLeg i) (X, true)), M⟩]) :
    SameBetween ((X, false) :: (X, true) :: M) ((F, true) :: M)
      (w.map (Slice.whisker · [(X, false)] []) ++ [⟨[], .cap (X, false), (F, true) :: M⟩])
      [⟨[], .coupon (coendBox i X), M⟩] := by
  have h₁ := hw.whisker [(X, false)] []
  have h₂ : SameBetween [(X, false), (X, true)] [(F, true)]
      [⟨[(X, false)], .coupon (coactionBox (toRightCoendLeg i) (X, true)), []⟩,
        ⟨[], .cap (X, false), [(F, true)]⟩] [⟨[], .coupon (coendBox i X), []⟩] :=
    sameBetween_of_same (same_coendBox i X) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
  have h₃ : SameBetween ((X, false) :: (X, true) :: (F, true) :: M) ((F, true) :: M)
      [⟨[], .cap (X, false), (F, true) :: M⟩] [⟨[], .cap (X, false), (F, true) :: M⟩] :=
    .refl ⟨rfl, rfl⟩
  have h₁' : SameBetween ((X, false) :: (X, true) :: M) ((X, false) :: (X, true) :: (F, true) :: M)
      (w.map (Slice.whisker · [(X, false)] []))
      [⟨[(X, false)], .coupon (coactionBox (toRightCoendLeg i) (X, true)), M⟩] := by
    simpa [Slice.whisker] using h₁
  refine (h₁'.append h₃).trans ?_
  simpa [Slice.whisker] using h₂.whisker [] M

/-- A word in the place of the coaction gives one in the place of a leg of the end. -/
theorem sameBetween_endBox (hi : IsDualCoend (𝟭 C) F i) {X : C} {M : List (TangleEnd C)}
    {w : List (Sl C)}
    (hw : SameBetween ((X, false) :: (X, true) :: (X, false) :: M)
      ((X, false) :: (F, true) :: (X, true) :: (X, false) :: M) w
      [⟨[], .coupon (coactionBox (toRightCoendLeg i) (X, false)), (X, true) :: (X, false) :: M⟩]) :
    SameBetween (((Fᘁ : C), true) :: M) ((X, true) :: (X, false) :: M)
      (⟨[((Fᘁ : C), true)], .cup (X, true), M⟩ ::
        ⟨[((Fᘁ : C), true), (X, true)], .cup (X, false), (X, false) :: M⟩ ::
        ((w.map (Slice.whisker · [(X, true)] []) ++
          [(⟨[], .cap (X, true), (F, true) :: (X, true) :: (X, false) :: M⟩ : Sl C)]).map
            (Slice.whisker · [((Fᘁ : C), true)] []) ++
          [⟨[], .coupon (evalBox F), (X, true) :: (X, false) :: M⟩]))
      [⟨[], .coupon (endBox i X), M⟩] := by
  let F' : TangleEnd C := ((Fᘁ : C), true)
  let N : List (TangleEnd C) := (X, true) :: (X, false) :: M
  have h₁ := SameBetween.refl (S := F' :: M) (T := F' :: (X, true) :: (X, false) :: N)
    (w := [⟨[F'], .cup (X, true), M⟩, ⟨[F', (X, true)], .cup (X, false), (X, false) :: M⟩])
    ⟨rfl, rfl, rfl⟩
  have h₂ : SameBetween (F' :: (X, true) :: (X, false) :: N)
      (F' :: (X, true) :: (X, false) :: (F, true) :: N) (w.map (Slice.whisker · [F', (X, true)] []))
      [⟨[F', (X, true)], .coupon (coactionBox (toRightCoendLeg i) (X, false)), N⟩] := by
    simpa [Slice.whisker] using hw.whisker [F', (X, true)] []
  have h₃ := SameBetween.refl (S := F' :: (X, true) :: (X, false) :: (F, true) :: N) (T := N)
    (w := [⟨[F'], .cap (X, true), (F, true) :: N⟩, ⟨[], .coupon (evalBox F), N⟩]) ⟨rfl, rfl, rfl⟩
  have h₄ := (sameBetween_of_same (same_endBox hi X) (S := [F']) (T := [(X, true), (X, false)])
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩).whisker [] M
  have h₅ := h₁.append (h₂.append h₃)
  simp only [F', N, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    Slice.whisker, List.append_assoc, List.append_nil, List.nil_append, List.cons_append]
    at h₄ h₅ ⊢
  exact h₅.trans h₄

section Reading

variable {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {G : C} {red : C → Prop} {I : ObjectProperty C}

variable (j G) in
/-- The coaction has a finger from every strand whose colour is in `base`, with a pair of strands of
the colour `G`. -/
def HasFingers (base : C → Prop) : Prop :=
  ∀ p : TangleEnd C, base p.1 → ∃ h : Box C [p] [(G, false), (G, true), (F, true), p],
    ∀ e, Same (emissionWord h e) [⟨[], .coupon (coactionBox j e), [p]⟩]

/-- **There are fingers from the projective strands** when the pairing of the coend is
non-degenerate. -/
theorem hasFingers_of_copairing {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : ∀ X Y : C, (j X ⊗ₘ j Y) ≫ w = rightCoendPairingTangle X Y) {c : 𝟙_ C ⟶ F ⊗ F}
    (hc : (ρ_ F).inv ≫ F ◁ c ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom = 𝟙 F) (G : C) [Epi (j G)]
    (hI : ModifiedTrace.IsIdeal (isProjective C)) (red : C → Prop) :
    HasFingers j G fun X => ¬ red X ∧ isProjective C X := fun p hp => by
  have : Projective (lineObj [p]) := prop_lineObj hI List.mem_cons_self hp.2
  exact exists_emission hw hc G p

variable [HasZeroMorphisms C]

open Classical in
variable (j G) in
/-- The coupon of a finger from the strand at `p`, if there is one. -/
def fingerBox (p : TangleEnd C) : Box C [p] [(G, false), (G, true), (F, true), p] :=
  if h : ∃ h : Box C [p] [(G, false), (G, true), (F, true), p],
    ∀ e, Same (emissionWord h e) [⟨[], .coupon (coactionBox j e), [p]⟩] then h.choose else 0

/-- The chosen coupon makes a finger with the value of the coaction. -/
theorem HasFingers.same {base : C → Prop} (h : HasFingers j G base) {p : TangleEnd C}
    (hp : base p.1) (e : TangleEnd C) :
    Same (emissionWord (fingerBox j G p) e) [⟨[], .coupon (coactionBox j e), [p]⟩] := by
  rw [fingerBox, dif_pos (h p hp)]
  exact (h p hp).choose_spec e

/-- The fingers take the place of the coaction. -/
theorem HasFingers.isCoactionWord {base : C → Prop} (h : HasFingers j G base)
    (hb : ∀ X, base X → ¬ red X) (hG : ¬ red G) (hF : ¬ red F) (e : TangleEnd C)
    {M : List (TangleEnd C)} (hM : IsBased base M) :
    IsCoactionWord j red e M (coactionWord (base := base) (fun p _ => fingerBox j G p) e M) := by
  obtain ⟨A, B, p, hp, rfl, he⟩ := exists_coactionWord_eq (base := base)
    (fun p _ => fingerBox j G p) e hM
  rw [he]
  simpa using (isCoactionWord_fingerWord (fun e => h.same hp e) (hb _ hp) hG hF e A).right B

variable {hj : IsRightDualCoend F j} {α : 𝟙_ C ⟶ F} {hI : ModifiedTrace.IsIdeal I} {k : Type w}
  [Zero k] {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
  {ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    t P (f ≫ g) = t Q (g ≫ f)}

/-- **The fingers form a natural family.** -/
theorem HasFingers.isFamily (h : HasFingers j G fun X => ¬ red X ∧ I X) (hG : ¬ red G)
    (hF : ¬ red F) (e : TangleEnd C) :
    IsFamily (valueExchange hj α red hI ht) [e] [e, (F, true)]
      (coactionWord (base := fun X => ¬ red X ∧ I X) (fun p _ => fingerBox j G p) e) :=
  isFamily_of_isCoactionWord hG hF (fun p hr hp => h p ⟨hr, hp⟩) fun _ hM =>
    h.isCoactionWord (fun _ hX => hX.1) hG hF e hM

end Reading

section Legs

variable [HasZeroMorphisms C] (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (G : C) (red base : C → Prop)

open Classical in
/-- **The reading of bichrome coupons**: the coupons of the legs of the coend and of the end with
red strands are read as words with fingers, all others as they stand. -/
def legReading ⦃s t : List (TangleEnd C)⦄ (box : Box C s t) (M : List (TangleEnd C)) :
    List (Sl C) :=
  if h : ∃ X, red X ∧ (Generator.coupon box : Generator C (Box C)) = .coupon (coendBox i X) then
    legWord (base := base) (fun p _ => fingerBox (toRightCoendLeg i) G p) (h.choose, true) M
  else if h : ∃ X, red X ∧ (Generator.coupon box : Generator C (Box C)) = .coupon (endBox i X) then
    endWord (base := base) (fun p _ => fingerBox (toRightCoendLeg i) G p) (evalBox F) h.choose M
  else [⟨[], .coupon box, M⟩]

variable {i G red base} {X : C}

/-- The reading of a leg of the coend with a red strand. -/
theorem legReading_coendBox (hX : red X) (M : List (TangleEnd C)) :
    legReading i G red base (coendBox i X) M =
      legWord (base := base) (fun p _ => fingerBox (toRightCoendLeg i) G p) (X, true) M := by
  have h : ∃ Y, red Y ∧ (Generator.coupon (coendBox i X) : Generator C (Box C)) =
      .coupon (coendBox i Y) := ⟨X, hX, rfl⟩
  have e : h.choose = X := by
    have := congrArg Generator.src h.choose_spec.2
    simpa [Generator.src] using this.symm
  rw [legReading, dif_pos h, e]

/-- The reading of a leg of the end with a red strand. -/
theorem legReading_endBox (hX : red X) (M : List (TangleEnd C)) :
    legReading i G red base (endBox i X) M =
      endWord (base := base) (fun p _ => fingerBox (toRightCoendLeg i) G p) (evalBox F) X M := by
  have h' : ¬ ∃ Y, red Y ∧ (Generator.coupon (endBox i X) : Generator C (Box C)) =
      .coupon (coendBox i Y) := fun ⟨Y, _, e⟩ => by
    have := congrArg (fun g => (Generator.src g).length) e
    simp [Generator.src] at this
  have h : ∃ Y, red Y ∧ (Generator.coupon (endBox i X) : Generator C (Box C)) =
      .coupon (endBox i Y) := ⟨X, hX, rfl⟩
  have e : h.choose = X := by
    have := congrArg Generator.tgt h.choose_spec.2
    simpa [Generator.tgt] using this.symm
  rw [legReading, dif_neg h', dif_pos h, e]

/-- A blue coupon is read as it stands. -/
theorem legReading_of_blue {s t : List (TangleEnd C)} (box : Box C s t)
    (hb : ∀ a ∈ s ++ t, ¬ red a.1) (M : List (TangleEnd C)) :
    legReading i G red base box M = [⟨[], .coupon box, M⟩] := by
  have h₁ : ¬ ∃ Y, red Y ∧ (Generator.coupon box : Generator C (Box C)) =
      .coupon (coendBox i Y) := fun ⟨Y, hY, e⟩ => by
    have : s = [(Y, false), (Y, true)] := congrArg Generator.src e
    exact hb (Y, true) (by simp [this]) hY
  have h₂ : ¬ ∃ Y, red Y ∧ (Generator.coupon box : Generator C (Box C)) =
      .coupon (endBox i Y) := fun ⟨Y, hY, e⟩ => by
    have : t = [(Y, true), (Y, false)] := congrArg Generator.tgt e
    exact hb (Y, true) (by simp [this]) hY
  rw [legReading, dif_neg h₁, dif_neg h₂]

variable {I : ObjectProperty C} {hj : IsRightDualCoend F (toRightCoendLeg i)} {α : 𝟙_ C ⟶ F}
  {hI : ModifiedTrace.IsIdeal I} {k : Type w} [Zero k]
  {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
  {ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    t P (f ≫ g) = t Q (g ≫ f)}

/-- A blue coupon is read as a natural family. -/
theorem isFamily_legReading_of_blue {s u : List (TangleEnd C)} (box : Box C s u)
    (hb : ∀ a ∈ s ++ u, ¬ red a.1) :
    IsFamily (valueExchange hj α red hI ht) s u (legReading i G red base box) := by
  have h : IsPlain red s u [(⟨[], .coupon box, []⟩ : Sl C)] := by
    refine ⟨⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩, ?_⟩
    rintro y hy s' t' box' hbox a ha
    obtain rfl := List.mem_singleton.1 hy
    cases hbox
    exact hb a ha
  have e : legReading i G red base box =
      fun M => [(⟨[], .coupon box, []⟩ : Sl C)].map (Slice.whisker · [] M) :=
    funext fun M => legReading_of_blue box hb M
  rw [e]
  exact .of_plain h

/-- **The legs of the coend are read as a natural family.** -/
theorem isFamily_legReading_coendBox
    (h : HasFingers (toRightCoendLeg i) G fun X => ¬ red X ∧ I X) (hG : ¬ red G) (hF : ¬ red F)
    (hX : red X) :
    IsFamily (valueExchange hj α red hI ht) [(X, false), (X, true)] [(F, true)]
      (legReading i G red (fun X => ¬ red X ∧ I X) (coendBox i X)) := by
  rw [funext (legReading_coendBox hX)]
  exact isFamily_legWord (h.isFamily hG hF (X, true))

/-- **The legs of the end are read as a natural family.** -/
theorem isFamily_legReading_endBox
    (h : HasFingers (toRightCoendLeg i) G fun X => ¬ red X ∧ I X) (hG : ¬ red G) (hF : ¬ red F)
    (hF' : ¬ red (Fᘁ : C)) (hX : red X) :
    IsFamily (valueExchange hj α red hI ht) [((Fᘁ : C), true)] [(X, true), (X, false)]
      (legReading i G red (fun X => ¬ red X ∧ I X) (endBox i X)) := by
  rw [funext (legReading_endBox hX)]
  exact isFamily_endWord (h.isFamily hG hF (X, false)) (evalBox F) hF hF'

end Legs

end DGGPR

end
