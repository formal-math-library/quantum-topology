import Canon.Lemmas.BordismPresentation.StringNet.Words.LineCalculus
import Canon.Lemmas.BordismPresentation.StringNet.Words.Slide

/-!
# Mates inside longer words and mates of bent values

The mate of a morphism inside a word is its mate inside the opposite word, and the mate of a
bent value is the turned value bent from the other side.

## Main results

* `LetterPairing.mate_inWord`, `LetterPairing.mate_bend`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι}

namespace LetterPairing

variable (P : LetterPairing o flip)

/-- The mate of a morphism on the middle of a word. -/
theorem mate_inWord {A B U W X Y : List ι} (h : A = U ++ (X ++ W)) (h' : B = U ++ (Y ++ W))
    (k : revFlip flip B = revFlip flip W ++ (revFlip flip Y ++ revFlip flip U))
    (k' : revFlip flip A = revFlip flip W ++ (revFlip flip X ++ revFlip flip U))
    (g : listObj o X ⟶ listObj o Y) :
    P.mate (inWord U W h h' g) = inWord (revFlip flip W) (revFlip flip U) k k' (P.mate g) := by
  subst h h'
  simp only [mate]
  rw [P.cup_append U (X ++ W) (by simp) (by simp), P.cup_append X W (by simp) (by simp),
    P.cap_append U (Y ++ W) (by simp) (by simp), P.cap_append Y W (by simp) (by simp)]
  simp only [inWord_of_comp, inWord_nest, Category.assoc]
  rw [inWord_swap_assoc (g := P.cap W) (f := g) (M := []) (eU := by simp) (eW := by simp),
    inWord_swap_assoc (g := P.cap W) (f := P.cup U) (M := X) (eU := by simp) (eW := by simp),
    inWord_swap_assoc (g := P.cap W) (f := P.cup X) (M := []) (eU := by simp) (eW := by simp),
    inWord_lift_assoc [] (revFlip flip Y ++ revFlip flip U)
      (P.zag_word W (L := [] ++ ((revFlip flip W ++ W) ++ revFlip flip W))
      (by simp) rfl (by simp) (by simp)) (by simp) (by simp) (by simp) (by simp),
    castIso_comp_inWord_assoc,
    inWord_swap_assoc (g := g) (f := P.cup U) (M := []) (eU := by simp) (eW := by simp),
    inWord_swap_assoc (g := P.cap Y) (f := P.cup U) (M := []) (eU := by simp) (eW := by simp),
    inWord_lift (revFlip flip W ++ revFlip flip X) []
      (P.zag_word U (L := [] ++ ((revFlip flip U ++ U) ++ revFlip flip U))
      (by simp) rfl (by simp) (by simp)) (by simp) (by simp) (by simp) (by simp),
    inWord_comp_castIso]
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))) <;> simp

variable {P}

/-- The mate of a bent value is the turned value bent from the other side. -/
theorem mate_bend (hP : P.IsCyclic) {X V L L' : List ι} (h : L = revFlip flip X ++ V)
    (h₁ : L' = V ++ revFlip flip X) (h₂ : L' = revFlip flip (revFlip flip V) ++ revFlip flip X)
    (b : listObj o [] ⟶ listObj o L) :
    P.mate (P.bend X h b) =
      P.bend (revFlip flip V) h₂ (P.turn (revFlip flip X) V h h₁ b) := by
  rw [← P.bend_turn h₂ (L' := revFlip flip X ++ revFlip flip (revFlip flip V)) rfl
    (by simp) (by simp) (by simp [P.revFlip_revFlip']) (by simp)]
  have e : P.turn (revFlip flip (revFlip flip V)) (revFlip flip X) h₂ rfl
      (P.turn (revFlip flip X) V h h₁ b) =
      b ≫ (castIso o (show L = revFlip flip X ++ revFlip flip (revFlip flip V) by
        rw [h, P.revFlip_revFlip'])).hom := by
    have key : ∀ {W M : List ι} (eW : W = V) (a : L' = W ++ revFlip flip X)
        (a' : M = revFlip flip X ++ W),
        P.turn W (revFlip flip X) a a' (P.turn (revFlip flip X) V h h₁ b) =
          b ≫ (castIso o (show L = M by rw [a', eW, h])).hom := by
      intro W M eW a a'
      subst eW
      rw [← P.turn_castIso a (show L = M by rw [h, a']) h a', hP]
    exact key (P.revFlip_revFlip' V) _ _
  rw [e]
  simp only [mate, bend, inWord_of_comp, inWord_nest, Category.assoc,
    inWord_castIso, castIso_comp_inWord]
  rw [inWord_swap_assoc (g := b) (f := P.cup X) (M := []) (eU := by simp) (eW := by simp),
    inWord_lift_assoc [] (V ++ revFlip flip V)
      (P.zag_word X (L := [] ++ ((revFlip flip X ++ X) ++ revFlip flip X))
        (by simp) rfl (by simp) (by simp)) (by simp) (by simp [h]) (by simp) (by simp),
    castIso_comp_inWord]
  have e' : ∀ {W M : List ι} (_ : W = V) (a : M = revFlip flip X ++ ((V ++ revFlip flip V) ++ []))
      (a' : revFlip flip X = revFlip flip X ++ ([] ++ []))
      (c : M = revFlip flip X ++ ((W ++ revFlip flip W) ++ [])),
      inWord (revFlip flip X) [] a a' (P.cap V) = inWord (revFlip flip X) [] c a' (P.cap W) := by
    intro W M eW a a' c
    subst eW
    rfl
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (heq_of_eq ?_))
  all_goals first | exact e' (P.revFlip_revFlip' V) _ _ _ | simp [h]

end LetterPairing

end BordismPresentation.StringNets
