import Canon.Lemmas.BordismPresentation.StringNet.Words.Bend
import Canon.Lemmas.BordismPresentation.StringNet.Words.LineOps
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# Signed colours as paired letters

The coevaluation and the evaluation of a signed colour satisfy the zigzag identities, and the
operations on lines are those of bending along words.

## Main definitions and results

* `BordismPresentation.StringNets.linePairing`: signed colours as paired letters.
* `BordismPresentation.StringNets.glueLines_eq`, `rotateBy_eq`, `nestedTurnOn_eq`.
-/

open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine turnOn turnOff
  insertLine removeLine rotateLine glueLines contractLines)

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- Flipping a signed colour twice gives it back. -/
theorem opposite_opposite (a : C × Bool) : opposite (opposite a) = a := by
  simp [opposite]

/-- The objects of signed colours. -/
abbrev lineLetter (a : C × Bool) : C :=
  _root_.StringNet.signed a.2 a.1

omit [PivotalCategoryB C] in
/-- Transport of lines is transport of products of lists. -/
theorem castLine_eq {L L' : List (C × Bool)} (h : L = L') :
    castLine h = (castIso lineLetter h).hom :=
  rfl

/-- The evaluation of a signed colour with its opposite, as objects. -/
def letterEval : ∀ a : C × Bool, lineLetter a ⊗ lineLetter (opposite a) ⟶ 𝟙_ C
  | (X, true) => (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) ≫
      ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
  | (X, false) => ε_ X (Xᘁ : C)

/-- The coevaluation of the opposite of a signed colour with it, as objects. -/
def letterCoeval : ∀ a : C × Bool, 𝟙_ C ⟶ lineLetter (opposite a) ⊗ lineLetter a
  | (X, true) => η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (PivotalCategoryB.pivotalIso X).inv
  | (X, false) => η_ X (Xᘁ : C)

/-- The zigzag on a signed colour. -/
theorem letter_zig : ∀ a : C × Bool,
    lineLetter a ◁ letterCoeval a ≫ (α_ _ _ _).inv ≫ letterEval a ▷ lineLetter a =
      (ρ_ _).hom ≫ (λ_ _).inv
  | (X, true) => @ExactPairing.coevaluation_evaluation C _ _ (Xᘁ : C) X
      (PivotalCategoryB.leftDualPairing X)
  | (X, false) => ExactPairing.coevaluation_evaluation X (Xᘁ : C)

/-- The zigzag on the opposite of a signed colour. -/
theorem letter_zag : ∀ a : C × Bool,
    letterCoeval a ▷ lineLetter (opposite a) ≫ (α_ _ _ _).hom ≫
        lineLetter (opposite a) ◁ letterEval a = (λ_ _).hom ≫ (ρ_ _).inv
  | (X, true) => @ExactPairing.evaluation_coevaluation C _ _ (Xᘁ : C) X
      (PivotalCategoryB.leftDualPairing X)
  | (X, false) => ExactPairing.evaluation_coevaluation X (Xᘁ : C)

/-- The coevaluation as a morphism of lines. -/
theorem turnOn_opposite (a : C × Bool) (h : [opposite a, opposite (opposite a)] = [opposite a, a]) :
    turnOn (opposite a) ≫ castLine h =
      letterCoeval a ≫ lineLetter (opposite a) ◁ (ρ_ (lineLetter a)).inv := by
  rcases a with ⟨X, _ | _⟩
  · simp only [castLine, eqToHom_refl, turnOn, letterCoeval]
    exact Category.comp_id _
  · change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
        (Xᘁ : C) ◁ ((PivotalCategoryB.pivotalIso X).inv ≫ (ρ_ X).inv)) ≫ eqToHom _ =
      (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (PivotalCategoryB.pivotalIso X).inv) ≫
        (Xᘁ : C) ◁ (ρ_ X).inv
    refine (Category.comp_id _).trans ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The evaluation as a morphism of lines. -/
theorem turnOff_eq (a : C × Bool) :
    turnOff a = lineLetter a ◁ (ρ_ (lineLetter (opposite a))).hom ≫ letterEval a := by
  rcases a with ⟨X, _ | _⟩ <;> rfl

/-- Signed colours with their coevaluations and evaluations. -/
def linePairing : LetterPairing (lineLetter (C := C)) opposite where
  flip_flip := opposite_opposite
  unit l := turnOn (opposite l) ≫
    castLine (show [opposite l, opposite (opposite l)] = [opposite l, l] by
      rw [opposite_opposite])
  counit l := turnOff l
  zig l := by
    rw [turnOn_opposite, turnOff_eq]
    simp only [inWord, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, onRight,
      onLeft, List.cons_append, List.nil_append, appIso_cons_hom, appIso_nil_hom,
      appIso_cons_inv, appIso_nil_inv]
    have z := letter_zig l
    calc
      _ = 𝟙 _ ⊗≫ (lineLetter l ◁ letterCoeval l ≫ (α_ _ _ _).inv ≫
            letterEval l ▷ lineLetter l) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [z]
        monoidal
  zag l := by
    rw [turnOn_opposite, turnOff_eq]
    simp only [inWord, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, onRight,
      onLeft, List.cons_append, List.nil_append, appIso_cons_hom, appIso_nil_hom,
      appIso_cons_inv, appIso_nil_inv]
    have z := letter_zag l
    calc
      _ = 𝟙 _ ⊗≫ (letterCoeval l ▷ lineLetter (opposite l) ≫ (α_ _ _ _).hom ≫
            lineLetter (opposite l) ◁ letterEval l) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [z]
        monoidal

omit [PivotalCategoryB C] in
/-- An inserted value is a morphism applied inside a word. -/
theorem insertLine_eq (l r : List (C × Bool)) {m : List (C × Bool)} (f : 𝟙_ C ⟶ lineObj m) :
    insertLine l r f = inWord (o := lineLetter) (X := []) l r rfl rfl f := by
  simp [insertLine, inWord, onLeft, onRight]

omit [PivotalCategoryB C] in
/-- An applied evaluation is a morphism applied inside a word. -/
theorem removeLine_eq (l r : List (C × Bool)) {m : List (C × Bool)} (f : lineObj m ⟶ 𝟙_ C) :
    removeLine l r f = inWord (o := lineLetter) (Y := []) l r rfl rfl f := by
  simp [removeLine, inWord, onLeft, onRight]

/-- The nested evaluations of `contractLines` are the caps of the word. -/
theorem contractLines_eq : ∀ (X U W : List (C × Bool))
    (h : U ++ (X ++ (oppositeLine X ++ W)) = U ++ ((X ++ revFlip opposite X) ++ W))
    (h' : U ++ W = U ++ ([] ++ W)),
    contractLines X U W = inWord U W h h' (linePairing.cap X)
  | [], U, W, h, h' => (inWord_id_self (X := []) U W h h').symm
  | a :: X, U, W, h, h' => by
    rw [contractLines, contractLines_eq X _ _ (by simp [oppositeLine, revFlip]) rfl, removeLine_eq,
      LetterPairing.cap, inWord_of_comp, inWord_nest]
    simp only [castLine_eq, castIso_comp_inWord_assoc, castIso_comp_inWord]
    refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp

/-- Composition along legs is following a value by the other one bent. -/
theorem glueLines_eq (U X W : List (C × Bool)) (f : 𝟙_ C ⟶ lineObj (U ++ X))
    (g : 𝟙_ C ⟶ lineObj (oppositeLine X ++ W)) (h : oppositeLine X ++ W = revFlip opposite X ++ W)
    (k : U ++ X = U ++ (X ++ [])) (k' : U ++ W = U ++ (W ++ [])) :
    glueLines U X W f g = f ≫ inWord U [] k k' (linePairing.bend X h g) := by
  rw [glueLines, insertLine_eq, contractLines_eq X U W (by simp [revFlip]) rfl,
    LetterPairing.bend, inWord_of_comp, inWord_nest, inWord_nest]
  simp only [castLine_eq, castIso_comp_inWord_assoc, inWord_comp_castIso_assoc]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp

/-- Nested coevaluations are the cups of the word. -/
theorem nestedTurnOn_eq : ∀ X : List (C × Bool), nestedTurnOn X = linePairing.cup X
  | [] => rfl
  | l :: X => by
    rw [nestedTurnOn, nestedTurnOn_eq X, insertLine_eq, LetterPairing.cup]
    simp only [castLine_eq, inWord_comp_castIso]
    rfl

/-- The rotation of one leg is the turn of the word with that leg. -/
theorem rotateLine_eq (a : C × Bool) (L : List (C × Bool)) (f : 𝟙_ C ⟶ lineObj (a :: L))
    (h : a :: L = [a] ++ L) (h' : L ++ [a] = L ++ [a]) :
    rotateLine a L f = linePairing.turn [a] L h h' f := by
  have hc : ∀ h : [opposite a, opposite (opposite a)] = revFlip opposite [a] ++ [a],
      linePairing.cup [a] = turnOn (opposite a) ≫ (castIso lineLetter h).hom := fun h => by
    rw [LetterPairing.cup]
    erw [Category.id_comp, inWord_whole]
    simp [linePairing, castLine_eq]
  have hk : linePairing.cap [opposite a] = turnOff (opposite a) := by
    rw [LetterPairing.cap]
    erw [inWord_id, Category.id_comp]
    rfl
  rw [rotateLine, insertLine_eq, removeLine_eq, LetterPairing.turn, LetterPairing.bend,
    hc (congrArg (fun z => [opposite a, z]) (opposite_opposite a))]
  simp only [inWord_of_comp, inWord_nest, Category.assoc, castLine_eq, castIso_comp_inWord_assoc,
    inWord_comp_castIso_assoc]
  congr 1
  erw [castIso_comp_inWord_assoc]
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    ?_) <;> first | (simp [revFlip, opposite]; done) | skip
  rw [show linePairing.cap (revFlip opposite [a]) = linePairing.cap [opposite a] from rfl, hk]
  exact inWord_heq _ _ (by simp [revFlip]; exact opposite_opposite a) (by simp) (by simp)
      (by simp) _ _ _ _ _

/-- Rotation by several legs is the turn of their word. -/
theorem rotateBy_eq : ∀ (U V : List (C × Bool)) (f : 𝟙_ C ⟶ lineObj (U ++ V)),
    rotateBy U V f = linePairing.turn U V rfl rfl f
  | [], V, f => by
    rw [rotateBy, LetterPairing.turn_nil]
    rfl
  | a :: U, V, f => by
    rw [rotateBy, rotateBy_eq U _, rotateLine_eq a (U ++ V) f rfl rfl]
    have key := linePairing.turn_append (U := [a]) (V := U) (W := V)
      (L := a :: U ++ V) (L' := (U ++ V) ++ [a]) (L'' := (V ++ [a]) ++ U)
      rfl rfl (List.append_assoc U V [a]) rfl rfl (List.append_assoc V [a] U) f
    simp only [castLine_eq]
    have e : ∀ {L L' L'' M : List (C × Bool)} (ha : L = L') (hb : L' = U ++ (V ++ [a]))
        (hc : L'' = (V ++ [a]) ++ U) (hd : L'' = M)
        (x : listObj lineLetter [] ⟶ listObj lineLetter L),
        linePairing.turn U (V ++ [a]) hb hc (x ≫ (castIso lineLetter ha).hom) ≫
            (castIso lineLetter hd).hom =
          linePairing.turn U (V ++ [a]) (ha.trans hb) hc x ≫ (castIso lineLetter hd).hom := by
      intro L L' L'' M ha hb hc hd x
      subst ha
      simp
    refine (e (L := (U ++ V) ++ [a]) _ rfl rfl _ _).trans ?_
    refine (congrArg (fun x => x ≫ (castIso lineLetter (List.append_assoc V [a] U)).hom)
        key).trans ?_
    exact linePairing.turn_castIso _ _ _ _ _

end BordismPresentation.StringNets
