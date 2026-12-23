/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Basic
import Canon.Lemmas.BordismPresentation.StringNet.Words.Slide

/-!
# Morphisms of words carried round the other legs

The rotation of legs is natural in the legs that are carried round, for those morphisms of words
that slide round the other legs.  The evaluations and the coevaluations of the letters do, and so do
the values that a full turn does not change.

## Main definitions and results

* `LetterPairing.Slides`: a morphism of words slides round the other legs.
* `LetterPairing.slides_unit`, `LetterPairing.slides_counit`, `LetterPairing.slides_of_turn`: the
  strands and the values that a full turn does not change.
* `LetterPairing.Slides.turn_turn`: a full turn of a value followed by a morphism that slides.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι}

namespace LetterPairing

variable (P : LetterPairing o flip)

/-- A morphism of words may be applied before or after its legs are carried round the others. -/
def Slides {X Y : List ι} (g : listObj o X ⟶ listObj o Y) : Prop :=
  ∀ {W L L' M M' : List ι} (h : L = X ++ W) (h' : L' = W ++ X) (e : M = Y ++ W) (e' : M' = W ++ Y)
    (k : L = [] ++ (X ++ W)) (k' : M = [] ++ (Y ++ W)) (l : L' = W ++ (X ++ []))
    (l' : M' = W ++ (Y ++ [])) (b : listObj o [] ⟶ listObj o L),
    P.turn Y W e e' (b ≫ inWord [] W k k' g) = P.turn X W h h' b ≫ inWord W [] l l' g

variable {P}

/-- A value that a full turn does not change slides round the legs of other values. -/
theorem slides_of_turn {Y : List ι} {v : listObj o [] ⟶ listObj o Y}
    (hv : P.turn Y [] (List.append_nil Y).symm rfl v = v) : P.Slides v := by
  intro W L L' M M' h h' e e' k k' l l' b
  obtain rfl : L = W := h
  have h1 : b ≫ inWord [] L k k' v =
      v ≫ inWord (L' := M) Y [] (by simp) (by simp [e]) b :=
    (inWord_exchange_values _ _ _ _ v b).symm
  rw [h1]
  have h2 := P.turn_comp (U := Y) (V := []) (V' := L) (L := Y) (L' := [] ++ Y) (M := M) (M' := M')
    (A := Y) (B := Y) (T := []) (W := []) (Y := []) (Y' := L) (by simp) rfl e e' (by simp)
    (by simp [e]) (by simp) (by simp) (by simp [e']) (by simp) (by simp) (by simp) v b
  have h3 : P.turn (L := Y) (L' := [] ++ Y) Y [] (by simp) rfl v = v := hv
  rw [h2, h3, P.turn_nil]
  obtain rfl : L' = L := by simpa using h'
  rw [castIso_refl, Iso.refl_hom, Category.comp_id]
  exact (inWord_exchange_values _ _ _ _ b v).symm

/-- A morphism that is the mate of its mate slides round the legs of values. -/
theorem slides_of_mate {X Y : List ι} {g : listObj o X ⟶ listObj o Y}
    (eX : revFlip flip (revFlip flip X) = X) (eY : Y = revFlip flip (revFlip flip Y))
    (hg : P.mate (P.mate g) = (castIso o eX).hom ≫ g ≫ (castIso o eY).hom) : P.Slides g := by
  intro W L L' M M' h h' e e' k k' l l' b
  have h1 : P.bend (revFlip flip Y) (by rw [P.revFlip_revFlip', e])
      (b ≫ inWord (L' := M) [] W k k' g) =
        P.mate g ≫ P.bend (revFlip flip X) (V := W) (by rw [P.revFlip_revFlip', h]) b := by
    have h2 := P.bend_mate (P.mate g) (V := W) (L := L) (M := M) (by rw [eX, h])
      (by rw [eX, h]; rfl)
      (by rw [← eY, e]; rfl) (by rw [← eY, e]) b
    rw [← h2, hg, inWord_of_comp, inWord_of_comp, inWord_castIso, inWord_castIso]
    congr 2
    simp [castIso_comp_inWord, inWord_comp_castIso]
  unfold turn
  rw [h1, inWord_of_comp]
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (P.unbend_eq_mate g rfl rfl).symm)).trans ?_
  rw [unbend, Category.assoc, Category.assoc]
  refine congrArg (P.cup X ≫ ·) ?_
  rw [inWord_swap' (U := []) (M := []) (g := g) (eU := by simp) (eW := by simp)]
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_
    _ _ _ _ _)) <;> simp [h']

variable (P)

/-- The mate of the evaluation of a letter. -/
theorem mate_counit (l : ι) :
    P.mate (A := [l, flip l]) (B := []) (P.counit l) = P.unit (flip l) := by
  have h1 : ∀ g : listObj o [] ⟶ listObj o [flip (flip l), flip l],
      P.cup [] ≫ inWord [] [] rfl rfl g = g := fun g =>
    (Category.id_comp _).trans ((inWord_whole (X := []) (Y := [flip (flip l), flip l]) rfl rfl
      g).trans ((Category.id_comp _).trans (Category.comp_id _)))
  have h2 : P.cup [l, flip l] = P.unit (flip l) ≫
      inWord (L' := [flip (flip l), flip l, l, flip l]) [flip (flip l)] [flip l] rfl rfl
        (P.unit l) :=
    congrArg (· ≫ _) (P.cup_singleton (flip l))
  refine (h1 _).symm.trans ((P.unbend_eq_mate (A := [l, flip l]) (B := []) (P.counit l) rfl
    rfl).symm.trans ?_)
  rw [unbend, h2]
  refine (Category.assoc _ _ _).trans ((congrArg (P.unit (flip l) ≫ ·)
    (inWord_lift [flip (flip l)] [] (P.zag l) rfl rfl rfl rfl rfl rfl rfl rfl)).trans ?_)
  exact Category.comp_id _

/-- The mate of the coevaluation of a letter. -/
theorem mate_unit (l : ι) :
    P.mate (A := []) (B := [flip l, l]) (P.unit l) = P.counit (flip l) := by
  have h1 : ∀ {L : List ι} (g : listObj o L ⟶ listObj o []) (h : L = [] ++ (L ++ [])),
      inWord (L' := []) [] [] h rfl g = g := fun g h =>
    (inWord_whole h rfl g).trans (by simp)
  have h2 : P.cap [flip l, l] = inWord (L' := [flip l, flip (flip l)]) [flip l] [flip (flip l)]
      rfl rfl (P.counit l) ≫ P.counit (flip l) :=
    congrArg (fun c => inWord (L' := [flip l, flip (flip l)]) [flip l] [flip (flip l)] rfl rfl c ≫
      P.counit (flip l)) (P.cap_singleton l)
  have h3 := inWord_lift [] [flip (flip l)] (P.zag l) rfl rfl rfl rfl
    (L := [flip l, flip (flip l)]) (L' := [flip l, flip (flip l)])
    (L₁ := [flip l, l, flip l, flip (flip l)]) rfl rfl rfl rfl
  show inWord (L := [flip l, flip (flip l)]) (L' := [flip l, flip (flip l)]) []
      [flip l, flip (flip l)] rfl rfl (𝟙 (listObj o [])) ≫
    inWord (L' := [flip l, l, flip l, flip (flip l)]) [] [flip l, flip (flip l)] rfl rfl
      (P.unit l) ≫
    inWord (X := [flip l, l, flip l, flip (flip l)]) (L' := []) [] [] rfl rfl
      (P.cap [flip l, l]) = _
  rw [inWord_id_self, Category.id_comp]
  refine (congrArg (_ ≫ ·) ((h1 _ rfl).trans h2)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.counit (flip l)) h3).trans ?_)
  exact Category.id_comp _

/-- The evaluation of a letter slides round the legs of values. -/
theorem slides_counit (l : ι) : P.Slides (P.counit l) := by
  refine slides_of_mate (P.revFlip_revFlip' _) (P.revFlip_revFlip' _).symm ?_
  rw [mate_counit]
  have h : ∀ {a b : ι} (_ : a = b) (h : [a, flip a] = [b, flip b]),
      P.counit a = (castIso o h).hom ≫ P.counit b ≫ (castIso o (rfl : ([] : List ι) = [])).hom := by
    rintro a _ rfl h
    simp
  exact (P.mate_unit (flip l)).trans (h (P.flip_flip l) _)

/-- The coevaluation of a letter slides round the legs of values. -/
theorem slides_unit (l : ι) : P.Slides (P.unit l) := by
  refine slides_of_mate (P.revFlip_revFlip' _) (P.revFlip_revFlip' _).symm ?_
  rw [mate_unit]
  have h : ∀ {a b : ι} (_ : a = b) (h : [flip b, b] = [flip a, a]),
      P.unit a = (castIso o (rfl : ([] : List ι) = [])).hom ≫ P.unit b ≫ (castIso o h).hom := by
    rintro a _ rfl h
    simp
  exact (P.mate_counit (flip l)).trans (h (P.flip_flip l) _)

variable {P}

/-- A full turn does not change a value followed by a morphism that slides when it does not change
the value. -/
theorem Slides.turn_turn {X Y p q L M : List ι} {g : listObj o X ⟶ listObj o Y}
    (hg : P.Slides g) (h : L = p ++ (X ++ q)) (h' : M = p ++ (Y ++ q))
    {b : listObj o [] ⟶ listObj o L} (hb : P.turn L [] (List.append_nil L).symm rfl b = b) :
    P.turn M [] (List.append_nil M).symm rfl (b ≫ inWord p q h h' g) = b ≫ inWord p q h h' g := by
  have key : ∀ {Z K : List ι} (k : K = p ++ (Z ++ q)) (c : listObj o [] ⟶ listObj o K),
      P.turn q (p ++ Z) (L := q ++ (p ++ Z)) (L' := K) rfl (by simp [k])
        (P.turn Z (q ++ p) (L := Z ++ (q ++ p)) (by simp) (by simp)
          (P.turn p (Z ++ q) (L' := Z ++ (q ++ p)) k (by simp) c)) =
      P.turn K [] (List.append_nil K).symm rfl c := by
    intro Z K k c
    rw [P.turn_append (U := p) (V := Z) (W := q) k (by simp) (by simp) (by simp) (by simp [k]) rfl]
    have h1 := P.turn_append (U := p ++ Z) (V := q) (W := []) (L := K) (L' := q ++ (p ++ Z))
      (L'' := K) (by simp [k]) (by simp) (by simp) (by simp [k]) (by simp [k]) (by simp [k]) c
    rw [P.turn_congr rfl (List.append_nil q) _ _ (by simp [k]) rfl] at h1
    refine h1.trans (P.turn_congr (by simp [k]) rfl _ _ _ _ c)
  rw [← key h' (b ≫ inWord p q h h' g),
    P.turn_comp (V := X ++ q) (L' := X ++ (q ++ p)) (T := []) (B := q ++ p) h (by simp) h' (by simp)
      h h' (by simp) (by simp) (by simp) rfl (by simp) (by simp) b g,
    hg (L' := q ++ (p ++ X)) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp),
    P.turn_comp (V := p ++ X) (L' := L) (T := p) (B := q) (by simp) (by simp [h]) (by simp)
      (by simp [h']) (by simp) (by simp) (by simp) h h' (by simp) (by simp) (by simp)]
  congr 1
  exact (key h b).trans hb

/-- A pairing is cyclic when carrying round all legs changes no value. -/
theorem isCyclic_of_turn (h : ∀ {L : List ι} (b : listObj o [] ⟶ listObj o L),
    P.turn L [] (List.append_nil L).symm rfl b = b) : P.IsCyclic := by
  intro U V L L' e e' a
  have h1 := P.turn_append (U := U) (V := V) (W := []) (L := L) (L' := L') (L'' := L) (by simp [e])
    (by simp [e']) (by simp [e']) (by simp [e]) (by simp [e]) (by simp [e]) a
  rw [P.turn_congr rfl (List.append_nil V) _ _ e e'] at h1
  exact h1.trans ((P.turn_congr e.symm rfl _ _ _ rfl a).trans (h a))

end LetterPairing

end BordismPresentation.StringNets
