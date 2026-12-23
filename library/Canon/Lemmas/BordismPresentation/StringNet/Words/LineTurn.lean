import Canon.Lemmas.BordismPresentation.StringNet.Words.LinePairing
import Canon.Lemmas.StringNet.RebaseTrans
import Canon.Lemmas.TensorCat.PivotalRotation

/-!
# Rotation of values in a pivotal category

The rotation of a value by its first legs is the turn of the colour of a vertex, so a full turn
is the identity.

## Main results

* `BordismPresentation.StringNets.turn_eq_turnList`: the turn of a word.
* `BordismPresentation.StringNets.turn_turn`: turning back.
-/

open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine turnOn turnOff
  insertLine removeLine rotateLine)

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.StringNet (turnEquiv turnList pivotalCoevaluation)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Turning one signed colour is bending it down by its evaluation and up again by its
coevaluation. -/
theorem turnEquiv_lineLetter (W : C) :
    ∀ (a : C × Bool) (ψ : 𝟙_ C ⟶ lineLetter a ⊗ W),
      turnEquiv (lineLetter a) W ψ = letterCoeval a ≫
        ((ρ_ (lineLetter (opposite a))).inv ≫ lineLetter (opposite a) ◁ ψ ≫
          (α_ _ _ _).inv ≫
          (lineLetter (opposite a) ◁ eqToHom (congrArg lineLetter (opposite_opposite a).symm) ≫
            letterEval (opposite a)) ▷ W ≫ (λ_ W).hom) ▷ lineLetter a
  | (X, true), ψ => by
    suffices h : ∀ φ : 𝟙_ C ⟶ X ⊗ W, pivotalCoevaluation X ≫
        Pivotal.bendLeft X (Xᘁ : C) φ ▷ X =
          pivotalCoevaluation X ≫ ((ρ_ (Xᘁ : C)).inv ≫ (Xᘁ : C) ◁ φ ≫ (α_ _ _ _).inv ≫
            ((Xᘁ : C) ◁ 𝟙 X ≫ ε_ X (Xᘁ : C)) ▷ W ≫ (λ_ W).hom) ▷ X from
      (_root_.StringNet.turnEquiv_apply _ _ _).trans (h ψ)
    intro φ
    simp [Pivotal.bendLeft]
  | (X, false), ψ => by
    suffices h : ∀ φ : 𝟙_ C ⟶ (Xᘁ : C) ⊗ W, pivotalCoevaluation (Xᘁ : C) ≫
        Pivotal.bendLeft (Xᘁ : C) ((Xᘁ : C)ᘁ : C) φ ▷ (Xᘁ : C) =
          η_ X (Xᘁ : C) ≫ ((ρ_ X).inv ≫ X ◁ φ ≫ (α_ _ _ _).inv ≫
            (X ◁ 𝟙 (Xᘁ : C) ≫ (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) ≫
              ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ▷ W ≫ (λ_ W).hom) ▷ (Xᘁ : C) from
      (_root_.StringNet.turnEquiv_apply _ _ _).trans (h ψ)
    intro φ
    have hc : pivotalCoevaluation (Xᘁ : C) =
        η_ X (Xᘁ : C) ≫ (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) := by
      have h : (PivotalCategoryB.pivotalIso (Xᘁ : C)).inv =
          ((PivotalCategoryB.pivotalIso X).hom)ᘁ := by
        rw [← cancel_epi (PivotalCategoryB.pivotalIso (Xᘁ : C)).hom, Iso.hom_inv_id,
          PivotalCategoryB.pivotalIso_rightDual_hom_eq, ← comp_rightAdjointMate, Iso.hom_inv_id,
          rightAdjointMate_id]
      rw [pivotalCoevaluation, h, coevaluation_comp_rightAdjointMate]
    have hb : (PivotalCategoryB.pivotalIso X).hom ≫
          Pivotal.bendLeft (Xᘁ : C) ((Xᘁ : C)ᘁ : C) φ =
        (ρ_ X).inv ≫ X ◁ φ ≫ (α_ _ _ _).inv ≫
          ((PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) ≫
            ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ▷ W ≫ (λ_ W).hom := by
      change (PivotalCategoryB.pivotalIso X).hom ≫ (ρ_ _).inv ≫ ((Xᘁ : C)ᘁ : C) ◁ φ ≫
        (α_ _ _ _).inv ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ W ≫ (λ_ W).hom = _
      rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
        whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
    rw [hc, Category.assoc, ← comp_whiskerRight, hb]
    simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A letter bent round a word, computed on objects. -/
theorem bend_letter {ι : Type*} {o : ι → C} {a b c : ι} (hc : c = a) (V : List ι)
    (u : 𝟙_ C ⟶ o b ⊗ o a) (e : o b ⊗ o c ⟶ 𝟙_ C) (f : listObj o [] ⟶ listObj o (a :: V))
    (h : [b, a] = [] ++ ([b] ++ [a])) (h' : V ++ [a] = [] ++ (V ++ [a]))
    (k : [b] = [b] ++ ([] ++ [])) (k' : b :: c :: V = [b] ++ ((a :: V) ++ []))
    (l : b :: c :: V = [] ++ ([b, c] ++ V)) (l' : V = [] ++ ([] ++ V)) :
    (u ≫ o b ◁ (ρ_ (o a)).inv : listObj o [] ⟶ listObj o [b, a]) ≫
        inWord [] [a] h h' (inWord [b] [] k k' f ≫
          inWord [] V l l' (o b ◁ (ρ_ (o c)).hom ≫ e : listObj o [b, c] ⟶ listObj o [])) =
      (u ≫ ((ρ_ (o b)).inv ≫ o b ◁ f ≫ (α_ _ _ _).inv ≫
          (o b ◁ eqToHom (congrArg o hc.symm) ≫ e) ▷ listObj o V ≫ (λ_ _).hom) ▷ o a) ≫
        listObj o V ◁ (ρ_ (o a)).inv ≫ (appIso o V [a]).inv := by
  subst hc
  simp only [inWord, onLeft_nil, onRight_comp, onRight_castIso, castIso_hom_trans,
    castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id,
    Category.assoc]
  simp only [onRight, onLeft, List.cons_append, List.nil_append, appIso_cons_hom, appIso_cons_inv,
    appIso_nil_hom, appIso_nil_inv, eqToHom_refl]
  monoidal

/-- The turn of one leg as a turn of the colours of a vertex. -/
theorem turn_singleton (a : C × Bool) (V : List (C × Bool)) (h : a :: V = [a] ++ V)
    (h' : V ++ [a] = V ++ [a]) (f : 𝟙_ C ⟶ lineObj (a :: V)) :
    linePairing.turn [a] V h h' f = turnList lineLetter [a] V h h' f := by
  have hcup : linePairing.cup [a] = letterCoeval a ≫
      lineLetter (opposite a) ◁ (ρ_ (lineLetter a)).inv := by
    rw [LetterPairing.cup]
    erw [Category.id_comp, inWord_whole]
    simp only [linePairing]
    rw [turnOn_opposite]
    simp
  have hcap : linePairing.cap [opposite a] =
      lineLetter (opposite a) ◁ (ρ_ (lineLetter (opposite (opposite a)))).hom ≫
        letterEval (opposite a) := by
    rw [LetterPairing.cap]
    erw [inWord_id_self, Category.id_comp]
    exact turnOff_eq _
  have key := bend_letter (o := lineLetter) (opposite_opposite a) V (letterCoeval a)
    (letterEval (opposite a)) f rfl rfl rfl
    (by simp; exact opposite_opposite a) rfl rfl
  rw [← turnEquiv_lineLetter] at key
  rw [_root_.StringNet.turnList_apply]
  have n := _root_.StringNet.turnEquiv_comp_tensorHom f (ρ_ (lineLetter a)).inv (𝟙 (lineObj V))
  rw [tensorHom_id, id_tensorHom] at n
  have hA : f ≫ (castIso lineLetter h).hom ≫ (appIso lineLetter [a] V).hom =
      f ≫ (ρ_ (lineLetter a)).inv ▷ lineObj V := by
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp, appIso_cons_hom, appIso_nil_hom]
    congr 1
    change lineLetter a ◁ (λ_ (lineObj V)).inv ≫ (α_ (lineLetter a) (𝟙_ C) (lineObj V)).inv =
      (ρ_ (lineLetter a)).inv ▷ lineObj V
    monoidal
  have hm : f ≫ (castIso lineLetter h).hom ≫ (appIso lineLetter [a] V).hom = _ := hA
  rw [hm]
  refine Eq.trans ?_ ((congrArg (· ≫ (appIso lineLetter V [a]).inv) n).symm.trans ?_)
  · refine Eq.trans ?_ (key.trans (Category.assoc _ _ _).symm)
    rw [← hcup, ← hcap]
    unfold LetterPairing.turn LetterPairing.bend
    refine congrArg (fun g => linePairing.cup [a] ≫ inWord [] [a] _ _ g) ?_
    refine inWord_comp_congr (o := lineLetter) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;>
      simp [revFlip]
    exact (opposite_opposite a).symm
  · simp only [castIso, eqToIso.inv, eqToHom_refl, Category.comp_id]

/-- The turn of a word is the turn of the colours of a vertex. -/
theorem turn_eq_turnList : ∀ (U V : List (C × Bool)) {L L' : List (C × Bool)}
    (h : L = U ++ V) (h' : L' = V ++ U) (f : 𝟙_ C ⟶ lineObj L),
    linePairing.turn U V h h' f = turnList lineLetter U V h h' f
  | [], V, L, L', h, h', f => by
    obtain rfl : L = V := h
    obtain rfl : L' = L := h'.trans (List.append_nil L)
    rw [LetterPairing.turn_nil, _root_.StringNet.turnList_nil]
    simp
  | a :: U, V, L, L', h, h', f => by
    subst h
    refine (linePairing.turn_append (U := [a]) (V := U) (W := V) (L' := (U ++ V) ++ [a]) rfl rfl
      (List.append_assoc U V [a]) (h'.trans (List.append_assoc V [a] U).symm) rfl h' f).symm.trans
        ?_
    rw [turn_eq_turnList U _]
    refine (congrArg _ (turn_singleton a (U ++ V) rfl rfl f)).trans ?_
    exact _root_.StringNet.turnList_trans lineLetter [a] U V rfl rfl _ _ rfl h' f

/-- A full turn is the identity. -/
theorem turn_turn (U V : List (C × Bool)) {L L' : List (C × Bool)} (h : L = U ++ V)
    (h' : L' = V ++ U) (f : listObj lineLetter [] ⟶ listObj lineLetter L) :
    linePairing.turn V U h' h (linePairing.turn U V h h' f) = f := by
  rw [turn_eq_turnList, turn_eq_turnList]
  exact _root_.StringNet.turnList_turnList lineLetter U V h h' f

end BordismPresentation.StringNets
