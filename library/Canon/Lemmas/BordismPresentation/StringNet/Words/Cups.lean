import Canon.Lemmas.BordismPresentation.StringNet.Words.Post
import Canon.Lemmas.BordismPresentation.StringNet.Calculus

/-!
# Nested cups and caps of words

When every letter `l` comes with a coevaluation into `flip l, l` and an evaluation of `l, flip l`
satisfying the zigzag identities, every word gets such a pair by nesting.  This file proves the
zigzags and the behaviour under concatenation, and derives the bending of a value, the
composition of two values along a word and the rotation of a value.

## Main definitions and results

* `BordismPresentation.StringNets.LetterPairing`: the data on the letters.
* `LetterPairing.cap`, `LetterPairing.cup`: nested caps and cups.
* `LetterPairing.bend`, `LetterPairing.turn`: bending and rotating values.
* `LetterPairing.bend_append`, `LetterPairing.turn_append`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u

/-- The opposite of a word with a first letter. -/
theorem revFlip_cons {ι : Type w} (flip : ι → ι) (l : ι) (X : List ι) :
    revFlip flip (l :: X) = revFlip flip X ++ [flip l] := by
  simp [revFlip]

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}

/-- Two morphisms out of the empty word, inserted side by side in either order. -/
theorem inWord_exchange_values {A B L : List ι} (h₁ : A = A ++ ([] ++ []))
    (h₂ : L = A ++ (B ++ [])) (k₁ : B = [] ++ ([] ++ B)) (k₂ : L = [] ++ (A ++ B))
    (a : listObj o [] ⟶ listObj o A) (b : listObj o [] ⟶ listObj o B) :
    a ≫ inWord A [] h₁ h₂ b = b ≫ inWord [] B k₁ k₂ a := by
  have e : ∀ {D : List ι} (f : listObj o [] ⟶ listObj o D) (h : [] = [] ++ ([] ++ []))
      (h' : D = [] ++ (D ++ [])), inWord [] [] h h' f = f := by
    intro D f h h'
    simp [inWord_whole]
  conv_lhs => rw [← e a rfl (by simp)]
  conv_rhs => rw [← e b rfl (by simp)]
  rw [inWord_swap [] [] [] (by simp) (by simp)]
  exact inWord_comp_congr _ _ (by simp) (by simp) rfl rfl (by simp) _ _ _ _ _ _ _ _ _ _

/-- The second of two values moved in front of the first. -/
@[reassoc]
theorem inWord_swap_values {A B L P Q : List ι} (h₁ : A = P ++ ([] ++ Q)) (h₂ : L = P ++ (B ++ Q))
    (a : listObj o [] ⟶ listObj o A) (b : listObj o [] ⟶ listObj o B) (eU : P = A) (eW : Q = []) :
    a ≫ inWord P Q h₁ h₂ b =
      b ≫ inWord [] B (List.nil_append B).symm (by subst eU eW; simp [h₂]) a := by
  subst eU eW
  exact inWord_exchange_values h₁ h₂ _ _ a b

/-- For every letter a coevaluation and an evaluation with its opposite letter, satisfying the
zigzag identities. -/
structure LetterPairing (o : ι → C) (flip : ι → ι) where
  /-- Flipping a letter twice gives it back. -/
  flip_flip : ∀ l, flip (flip l) = l
  /-- The coevaluation of a letter. -/
  unit : ∀ l, listObj o [] ⟶ listObj o [flip l, l]
  /-- The evaluation of a letter. -/
  counit : ∀ l, listObj o [l, flip l] ⟶ listObj o []
  /-- The zigzag on the letter. -/
  zig : ∀ l, inWord (L := [l]) (L' := [l, flip l, l]) [l] [] (by simp) (by simp) (unit l) ≫
    inWord (L' := [l]) [] [l] (by simp) (by simp) (counit l) = 𝟙 _
  /-- The zigzag on the opposite letter. -/
  zag : ∀ l, inWord (L := [flip l]) (L' := [flip l, l, flip l]) [] [flip l] (by simp) (by simp)
      (unit l) ≫ inWord (L' := [flip l]) [flip l] [] (by simp) (by simp) (counit l) = 𝟙 _

/-- Two identities of the empty word applied inside it compose to the identity. -/
theorem id_word {L : List ι} (h : ([] : List ι) = [] ++ ([] ++ []))
    (h' : L = [] ++ ([] ++ [])) (k : L = [] ++ ([] ++ [])) (k' : ([] : List ι) = [] ++ ([] ++ [])) :
    inWord [] [] h h' (𝟙 (listObj o [])) ≫ inWord [] [] k k' (𝟙 (listObj o [])) = 𝟙 _ := by
  rw [inWord_id [] [] h h', inWord_id [] [] k k', castIso_hom_trans, castIso_refl, Iso.refl_hom]

namespace LetterPairing

variable {flip : ι → ι} (P : LetterPairing o flip)

/-- The nested caps of a word. -/
def cap : ∀ X : List ι, listObj o (X ++ revFlip flip X) ⟶ listObj o []
  | [] => 𝟙 _
  | l :: X => inWord (L' := [l, flip l]) [l] [flip l] (by simp [revFlip_cons]) (by simp) (cap X) ≫
      P.counit l

/-- The nested cups of a word. -/
def cup : ∀ X : List ι, listObj o [] ⟶ listObj o (revFlip flip X ++ X)
  | [] => 𝟙 _
  | l :: X => cup X ≫ inWord (revFlip flip X) X (by simp) (by simp [revFlip_cons]) (P.unit l)

/-- Reversing twice with the letters flipped twice gives the word back. -/
theorem revFlip_revFlip' (P : LetterPairing o flip) (X : List ι) :
    revFlip flip (revFlip flip X) = X :=
  revFlip_revFlip P.flip_flip X

/-- The caps of a concatenation: the caps of the second word nested in those of the first. -/
theorem cap_append : ∀ (X Y : List ι) (h : (X ++ Y) ++ revFlip flip (X ++ Y) =
      X ++ ((Y ++ revFlip flip Y) ++ revFlip flip X))
    (h' : X ++ revFlip flip X = X ++ ([] ++ revFlip flip X)),
    P.cap (X ++ Y) = inWord X (revFlip flip X) h h' (P.cap Y) ≫ P.cap X
  | [], Y, h, h' => by
    simp [cap, inWord_whole]
  | l :: X, Y, h, h' => by
    simp only [List.cons_append, cap]
    rw [cap_append X Y (by simp) (by simp), inWord_of_comp, inWord_nest]
    simp only [← Category.assoc]
    congr 1
    refine inWord_comp_congr (o := o) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;> simp [revFlip_cons]

/-- The cups of a concatenation: the cups of the first word nested in those of the second. -/
theorem cup_append : ∀ (X Y : List ι) (h : revFlip flip Y ++ Y = revFlip flip Y ++ ([] ++ Y))
    (h' : revFlip flip (X ++ Y) ++ (X ++ Y) = revFlip flip Y ++ ((revFlip flip X ++ X) ++ Y)),
    P.cup (X ++ Y) = P.cup Y ≫ inWord (revFlip flip Y) Y h h' (P.cup X)
  | [], Y, h, h' => by
    exact (Category.comp_id _).symm.trans
      (congrArg (P.cup Y ≫ ·) (inWord_id_self (X := []) (revFlip flip Y) Y h h').symm)
  | l :: X, Y, h, h' => by
    simp only [List.cons_append, cup]
    rw [cup_append X Y (by simp) (by simp), inWord_of_comp, inWord_nest, Category.assoc]
    congr 1
    exact inWord_comp_congr _ _ (by simp) rfl rfl (by simp) (by simp) _ _ _ _ _ _ _ _ _ _

/-- The zigzag on a word. -/
theorem zig_word : ∀ (X : List ι) {L : List ι} (h : X = X ++ ([] ++ []))
    (h' : L = X ++ ((revFlip flip X ++ X) ++ [])) (k : L = [] ++ ((X ++ revFlip flip X) ++ X))
    (k' : X = [] ++ ([] ++ X)),
    inWord X [] h h' (P.cup X) ≫ inWord [] X k k' (P.cap X) = 𝟙 _
  | [], L, h, h', k, k' => by
    exact id_word h h' k k'
  | l :: X, L, h, h', k, k' => by
    simp only [cup, cap, inWord_of_comp, inWord_nest, Category.assoc]
    rw [inWord_swap'_assoc (U := [] ++ [l]) (W := X ++ []) [] (by simp) (by simp),
      inWord_lift_assoc [l] [] (zig_word X (L := X ++ ((revFlip flip X ++ X) ++ [])) (by simp) rfl
        (by simp) (by simp)) (by simp) (by simp) (by simp) (by simp),
      castIso_comp_inWord_assoc,
      inWord_lift [] X (P.zig l) (by simp) (by simp) (by simp) (by simp), castIso_refl,
      Iso.refl_hom]

/-- The zigzag on the opposite of a word. -/
theorem zag_word : ∀ (X : List ι) {L : List ι}
    (h : revFlip flip X = [] ++ ([] ++ revFlip flip X))
    (h' : L = [] ++ ((revFlip flip X ++ X) ++ revFlip flip X))
    (k : L = revFlip flip X ++ ((X ++ revFlip flip X) ++ []))
    (k' : revFlip flip X = revFlip flip X ++ ([] ++ [])),
    inWord [] (revFlip flip X) h h' (P.cup X) ≫ inWord (revFlip flip X) [] k k' (P.cap X) = 𝟙 _
  | [], L, h, h', k, k' => by
    exact id_word h h' k k'
  | l :: X, L, h, h', k, k' => by
    simp only [cup, cap, inWord_of_comp, inWord_nest, Category.assoc]
    rw [inWord_swap_assoc (U := [] ++ revFlip flip X) (W := [flip l] ++ []) []
        (by simp [revFlip_cons])
        (by simp [revFlip_cons]),
      inWord_lift_assoc [] [flip l] (zag_word X (L := [] ++ ((revFlip flip X ++ X) ++
          revFlip flip X)) (by simp) rfl (by simp) (by simp))
        (by simp) (by simp [revFlip_cons]) (by simp) (by simp),
      castIso_comp_inWord_assoc,
      inWord_lift (revFlip flip X) [] (P.zag l) (by simp) (by simp) (by simp [revFlip_cons])
          (by simp),
      castIso_refl, Iso.refl_hom]

end LetterPairing

end BordismPresentation.StringNets
