import Canon.Lemmas.BordismPresentation.StringNet.Words.LineTurn
import Canon.Lemmas.StringNet.PairingSymmetry

/-!
# Sliding morphisms along strands

A morphism between the products of two words has a mate between the opposite words, and a value
glued along a word followed by the morphism is the value glued to the other one followed by the
mate.  This carries a morphism through a strand; a word is also bundled into one leg.

## Main definitions and results

* `LetterPairing.mate`: the mate of a morphism of words.
* `LetterPairing.bend_mate`, `LetterPairing.unbend_eq_mate`: sliding.
* `LetterPairing.mate_id`, `LetterPairing.mate_comp`: functoriality.
* `BordismPresentation.StringNets.bundle`, `bundleDual`: a word as one leg, and its opposite.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u

section Letter

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι}

/-- The mate of a morphism between two letters, computed on objects. -/
theorem mate_letters {a a' b b' : ι} (u : 𝟙_ C ⟶ o a' ⊗ o a) (g : o a ⟶ o b)
    (e : o b ⊗ o b' ⟶ 𝟙_ C) (h : [b'] = [] ++ ([] ++ [b']))
    (h' : [a', a, b'] = [] ++ ([a', a] ++ [b']))
    (k : [a', a, b'] = [a'] ++ ([a] ++ [b'])) (k' : [a', b, b'] = [a'] ++ ([b] ++ [b']))
    (l : [a', b, b'] = [a'] ++ ([b, b'] ++ [])) (l' : [a'] = [a'] ++ ([] ++ [])) :
    inWord (o := o) [] [b'] h h'
          (u ≫ o a' ◁ (ρ_ (o a)).inv : listObj o [] ⟶ listObj o [a', a]) ≫
        inWord [a'] [b'] k k'
          ((ρ_ (o a)).hom ≫ g ≫ (ρ_ (o b)).inv : listObj o [a] ⟶ listObj o [b]) ≫
        inWord [a'] [] l l'
          (o b ◁ (ρ_ (o b')).hom ≫ e : listObj o [b, b'] ⟶ listObj o []) =
      (ρ_ (o b')).hom ≫ ((λ_ (o b')).inv ≫ u ▷ o b' ≫ (α_ _ _ _).hom ≫
          o a' ◁ (g ▷ o b' ≫ e) ≫ (ρ_ (o a')).hom) ≫ (ρ_ (o a')).inv := by
  simp only [inWord, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, onRight,
    onLeft, List.cons_append, List.nil_append, appIso_cons_hom, appIso_nil_hom,
    appIso_cons_inv, appIso_nil_inv]
  monoidal

namespace LetterPairing

variable (P : LetterPairing o flip)

/-- The mate of a morphism of words, between the opposite words in the other direction. -/
def mate {A B : List ι} (f : listObj o A ⟶ listObj o B) :
    listObj o (revFlip flip B) ⟶ listObj o (revFlip flip A) :=
  inWord (L' := [] ++ ((revFlip flip A ++ A) ++ revFlip flip B)) [] (revFlip flip B) (by simp) rfl
      (P.cup A) ≫
    inWord (L' := revFlip flip A ++ (B ++ revFlip flip B)) (revFlip flip A) (revFlip flip B)
      (by simp) rfl f ≫
    inWord (revFlip flip A) [] (by simp) (by simp) (P.cap B)

/-- Bending a value followed by a mate is following the morphism by the bent value. -/
theorem bend_mate {A B V L M : List ι} (f : listObj o A ⟶ listObj o B)
    (h : L = revFlip flip B ++ V) (k : L = [] ++ (revFlip flip B ++ V))
    (k' : M = [] ++ (revFlip flip A ++ V)) (h' : M = revFlip flip A ++ V)
    (b : listObj o [] ⟶ listObj o L) :
    P.bend A h' (b ≫ inWord [] V k k' (P.mate f)) = f ≫ P.bend B h b := by
  simp only [bend, mate, inWord_of_comp, inWord_nest, Category.assoc]
  rw [inWord_swap' (M := []) (g := P.cap B) (f := P.cap A) (eU := by simp) (eW := by simp),
    inWord_swap'_assoc (M := []) (g := f) (f := P.cap A) (eU := by simp) (eW := by simp),
    inWord_lift_assoc [] (revFlip flip B ++ V)
      (P.zig_word A (L := A ++ ((revFlip flip A ++ A) ++ []))
      (by simp) rfl (by simp) (by simp)) (by simp) (by simp) (by simp) (by simp),
    castIso_comp_inWord_assoc,
    inWord_swap'_assoc (M := []) (g := b) (f := f) (eU := by simp) (eW := by simp [h])]
  have e : ∀ {K : List ι} (a : A = [] ++ (A ++ ([] ++ ([] ++ [])))) (a' : K = [] ++ (B ++ []))
      (g : listObj o A ⟶ listObj o B), inWord [] [] (show A = [] ++ (A ++ []) by simp) a' g =
        g ≫ (castIso o (show B = K by simp [a'])).hom := by
    intro K a a' g
    rw [inWord_whole]
    simp
  simp only [List.nil_append, List.append_nil]
  rw [e (by simp), Category.assoc, castIso_comp_inWord_assoc]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp [h]

/-- Parallel strands followed by a morphism are parallel strands followed by its mate on the
other side. -/
theorem unbend_eq_mate {A B : List ι} (f : listObj o A ⟶ listObj o B)
    (k : revFlip flip B ++ B = [] ++ (revFlip flip B ++ B))
    (k' : revFlip flip A ++ B = [] ++ (revFlip flip A ++ B)) :
    P.unbend f = P.cup B ≫ inWord [] B k k' (P.mate f) := by
  have e := P.bend_mate f rfl k k' rfl (P.cup B)
  rw [bend_cup, Category.comp_id] at e
  conv_lhs => rw [← e]
  rw [unbend_bend, castIso_refl, Iso.refl_hom, Category.comp_id]

/-- The mate of the identity. -/
theorem mate_id (A : List ι) : P.mate (𝟙 (listObj o A)) = 𝟙 _ := by
  rw [mate, inWord_id, castIso_comp_inWord]
  exact P.zag_word A _ _ _ _

/-- The mate of a composite. -/
theorem mate_comp {A B D : List ι} (f : listObj o A ⟶ listObj o B)
    (g : listObj o B ⟶ listObj o D) : P.mate (f ≫ g) = P.mate g ≫ P.mate f := by
  symm
  simp only [mate, Category.assoc, inWord_of_comp]
  rw [inWord_swap'_assoc (M := revFlip flip B) (g := P.cap D) (f := P.cup A) (eU := by simp)
      (eW := by simp),
    inWord_swap'_assoc (M := revFlip flip B) (g := P.cap D) (f := f) (eU := by simp)
      (eW := by simp),
    inWord_swap' (M := []) (g := P.cap D) (f := P.cap B) (eU := by simp) (eW := by simp),
    inWord_swap'_assoc (M := revFlip flip B) (g := g) (f := P.cup A) (eU := by simp)
      (eW := by simp),
    inWord_swap'_assoc (M := revFlip flip B) (g := g) (f := f) (eU := by simp) (eW := by simp),
    inWord_swap'_assoc (M := []) (g := P.cup B) (f := P.cup A) (eU := by simp) (eW := by simp),
    inWord_swap'_assoc (M := []) (g := P.cup B) (f := f) (eU := by simp) (eW := by simp),
    inWord_swap'_assoc (M := []) (g := g) (f := P.cap B) (eU := by simp) (eW := by simp),
    inWord_lift_assoc (revFlip flip A) (revFlip flip D)
      (P.zig_word B (L := B ++ ((revFlip flip B ++ B) ++ [])) (by simp) rfl (by simp) (by simp))
      (by simp) (by simp) (by simp) (by simp),
    castIso_comp_inWord_assoc]
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)))) <;> simp

/-- The mate of an isomorphism. -/
def mateIso {A B : List ι} (e : listObj o A ≅ listObj o B) :
    listObj o (revFlip flip B) ≅ listObj o (revFlip flip A) where
  hom := P.mate e.hom
  inv := P.mate e.inv
  hom_inv_id := by rw [← mate_comp, Iso.inv_hom_id, mate_id]
  inv_hom_id := by rw [← mate_comp, Iso.hom_inv_id, mate_id]

end LetterPairing

end Letter

section Line

open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine glueLines)
open _root_.StringNet (pivotalEvaluation pivotalCoevaluation)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A line as one leg coloured by its product. -/
def bundle (X : List (C × Bool)) : lineObj [(lineObj X, true)] ≅ lineObj X :=
  ρ_ (lineObj X)

/-- The opposite of a line as one leg coloured by the dual of its product. -/
def bundleDual (X : List (C × Bool)) :
    lineObj [(lineObj X, false)] ≅ lineObj (oppositeLine X) :=
  (linePairing.mateIso (A := [(lineObj X, true)]) (B := X) (bundle X)).symm

/-- The cup of one signed colour. -/
theorem cup_singleton (a : C × Bool) :
    linePairing.cup [a] = letterCoeval a ≫ lineLetter (opposite a) ◁ (ρ_ (lineLetter a)).inv := by
  rw [LetterPairing.cup]
  erw [Category.id_comp, inWord_whole]
  simp only [linePairing]
  rw [turnOn_opposite]
  simp

/-- The cap of one signed colour. -/
theorem cap_singleton (a : C × Bool) :
    linePairing.cap [a] = lineLetter a ◁ (ρ_ (lineLetter (opposite a))).hom ≫ letterEval a := by
  rw [LetterPairing.cap]
  erw [inWord_id_self, Category.id_comp]
  exact turnOff_eq _

/-- The mate of a morphism on a leg that carries its colour outwards is the dual morphism. -/
theorem mate_out {X Y : C} (g : X ⟶ Y) :
    linePairing.mate (A := [(X, true)]) (B := [(Y, true)]) ((ρ_ X).hom ≫ g ≫ (ρ_ Y).inv) =
      (ρ_ (Yᘁ : C)).hom ≫ gᘁ ≫ (ρ_ (Xᘁ : C)).inv := by
  rw [LetterPairing.mate, cup_singleton, cap_singleton]
  refine (mate_letters (o := lineLetter) (a := (X, true)) (a' := (X, false)) (b := (Y, true))
    (b' := (Y, false)) (letterCoeval (X, true)) g (letterEval (Y, true)) rfl rfl rfl rfl rfl
    rfl).trans ?_
  change (ρ_ (Yᘁ : C)).hom ≫ ((λ_ (Yᘁ : C)).inv ≫ pivotalCoevaluation X ▷ (Yᘁ : C) ≫
    (α_ _ _ _).hom ≫ (Xᘁ : C) ◁ (g ▷ (Yᘁ : C) ≫ pivotalEvaluation Y) ≫ (ρ_ (Xᘁ : C)).hom) ≫
      (ρ_ (Xᘁ : C)).inv = _
  congr 2
  have z : pivotalCoevaluation X ▷ (Xᘁ : C) ≫ (α_ _ _ _).hom ≫
      (Xᘁ : C) ◁ pivotalEvaluation X = (λ_ _).hom ≫ (ρ_ _).inv :=
    @ExactPairing.evaluation_coevaluation C _ _ (Xᘁ : C) X
      (PivotalCategoryB.leftDualPairing X)
  rw [_root_.StringNet.whiskerRight_comp_pivotalEvaluation',
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, reassoc_of% z]
  simp

end Line

end BordismPresentation.StringNets
