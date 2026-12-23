import Canon.Lemmas.BordismPresentation.StringNet.Words.LineCalculus

/-!
# Gluing values of squares

The value of two squares side by side or one above the other is natural in the blocks of legs on
the sides away from the common one.

## Main definitions and results

* `BordismPresentation.StringNets.hGlue`, `vGlue`: the two compositions.
* `BordismPresentation.StringNets.hGlue_left_bottom` and its companions: naturality.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

variable {b₁ X t₁ l b₂ r t₂ X' b r₁ r₂ t l₁ l₂ : List (C × Bool)}

/-- The value of two squares side by side. -/
def hGlue (eX : X' = oppositeLine X) (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (X ++ (t₁ ++ l))))
    (c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ X')))) :
    𝟙_ C ⟶ lineObj ((b₁ ++ b₂) ++ (r ++ ((t₂ ++ t₁) ++ l))) :=
  c₁ ≫ inWord (o := lineLetter) b₁ (t₁ ++ l) rfl
    (show (b₁ ++ b₂) ++ (r ++ ((t₂ ++ t₁) ++ l)) =
      b₁ ++ ((b₂ ++ (r ++ t₂)) ++ (t₁ ++ l)) by simp)
    (linePairing.bend X (show X' ++ (b₂ ++ (r ++ t₂)) =
      revFlip opposite X ++ (b₂ ++ (r ++ t₂)) by rw [eX]; rfl)
      (linePairing.turn (b₂ ++ (r ++ t₂)) X' (show b₂ ++ (r ++ (t₂ ++ X')) =
        (b₂ ++ (r ++ t₂)) ++ X' by simp) rfl c₂))

/-- The value of two squares one above the other. -/
def vGlue (eX : X' = oppositeLine X) (c₁ : 𝟙_ C ⟶ lineObj (b ++ (r₁ ++ (X ++ l₁))))
    (c₂ : 𝟙_ C ⟶ lineObj (X' ++ (r₂ ++ (t ++ l₂)))) :
    𝟙_ C ⟶ lineObj (b ++ ((r₁ ++ r₂) ++ (t ++ (l₂ ++ l₁)))) :=
  c₁ ≫ inWord (o := lineLetter) (b ++ r₁) l₁ (List.append_assoc b r₁ _).symm
    (show b ++ ((r₁ ++ r₂) ++ (t ++ (l₂ ++ l₁))) =
      (b ++ r₁) ++ ((r₂ ++ (t ++ l₂)) ++ l₁) by simp)
    (linePairing.bend X (show X' ++ (r₂ ++ (t ++ l₂)) =
      revFlip opposite X ++ (r₂ ++ (t ++ l₂)) by rw [eX]; rfl) c₂)

variable {Y : List (C × Bool)}

/-- The bottom of the left square. -/
theorem hGlue_left_bottom (eX : X' = oppositeLine X) (f : lineObj b₁ ⟶ lineObj Y)
    (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (X ++ (t₁ ++ l))))
    (c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ X')))) :
    hGlue (b₁ := Y) eX (c₁ ≫ inWord (o := lineLetter) (L' := Y ++ (X ++ (t₁ ++ l))) []
        (X ++ (t₁ ++ l)) rfl rfl f) c₂ =
      hGlue eX c₁ c₂ ≫ inWord (o := lineLetter) [] (b₂ ++ (r ++ ((t₂ ++ t₁) ++ l)))
        (by simp) (by simp) f := by
  rw [hGlue, hGlue, Category.assoc, Category.assoc,
    inWord_swap [] _ [] (by simp) (by simp)]
  congr 1
  refine inWord_comp_congr (o := lineLetter) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;> simp

/-- The top of the left square. -/
theorem hGlue_left_top (eX : X' = oppositeLine X) (f : lineObj t₁ ⟶ lineObj Y)
    (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (X ++ (t₁ ++ l))))
    (c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ X')))) :
    hGlue (t₁ := Y) eX (c₁ ≫ inWord (o := lineLetter) (L' := b₁ ++ (X ++ (Y ++ l))) (b₁ ++ X) l
        (List.append_assoc b₁ X _).symm (List.append_assoc b₁ X (Y ++ l)).symm f) c₂ =
      hGlue eX c₁ c₂ ≫ inWord (o := lineLetter) ((b₁ ++ b₂) ++ (r ++ t₂)) l
        (by simp) (by simp) f := by
  rw [hGlue, hGlue, Category.assoc, Category.assoc,
    inWord_swap' b₁ _ [] (by simp) (by simp)]
  congr 1
  refine inWord_comp_congr (o := lineLetter) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;> simp

/-- The bottom of the right square. -/
theorem hGlue_right_bottom (eX : X' = oppositeLine X) (f : lineObj b₂ ⟶ lineObj Y)
    (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (X ++ (t₁ ++ l))))
    (c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ X')))) :
    hGlue (b₂ := Y) eX c₁ (c₂ ≫ inWord (o := lineLetter) (L' := Y ++ (r ++ (t₂ ++ X'))) []
        (r ++ (t₂ ++ X')) rfl rfl f) =
      hGlue eX c₁ c₂ ≫ inWord (o := lineLetter) b₁ (r ++ ((t₂ ++ t₁) ++ l))
        (by simp) (by simp) f := by
  have e₁ : linePairing.turn (Y ++ (r ++ t₂)) X'
      (show Y ++ (r ++ (t₂ ++ X')) = (Y ++ (r ++ t₂)) ++ X' by simp) rfl
      (c₂ ≫ inWord (o := lineLetter) (L' := Y ++ (r ++ (t₂ ++ X'))) [] (r ++ (t₂ ++ X')) rfl rfl
        f) =
      linePairing.turn (b₂ ++ (r ++ t₂)) X'
        (show b₂ ++ (r ++ (t₂ ++ X')) = (b₂ ++ (r ++ t₂)) ++ X' by simp) rfl c₂ ≫
        inWord (o := lineLetter) X' (r ++ t₂) rfl rfl f := by
    refine Eq.trans ?_ ((LetterPairing.turn_comp_left linePairing_isCyclic (A := [])
      (S := r ++ t₂) (Y := b₂) (Y' := Y)
      (show b₂ ++ (r ++ (t₂ ++ X')) = ([] ++ (b₂ ++ (r ++ t₂))) ++ X' by simp) rfl
      (show Y ++ (r ++ (t₂ ++ X')) = ([] ++ (Y ++ (r ++ t₂))) ++ X' by simp) rfl
      (by simp) (by simp) rfl (by simp) (by simp) rfl rfl rfl c₂ f).trans (congrArg (_ ≫ ·)
        (eq_of_heq (inWord_heq _ _ rfl rfl (List.append_nil _) rfl _ _ _ _ _))))
    refine congrArg (linePairing.turn _ _ _ _) (congrArg (c₂ ≫ ·)
      (eq_of_heq (inWord_heq _ _ rfl rfl rfl (List.append_assoc r t₂ X').symm _ _ _ _ _)))
  have hX : X' = revFlip opposite X ++ [] := by rw [List.append_nil, eX]; rfl
  simp only [hGlue, Category.assoc]
  refine congrArg (c₁ ≫ ·) ?_
  rw [e₁, linePairing.bend_comp (U := []) (A := X') (W := r ++ t₂) (by rw [eX]; rfl)
    (by rw [eX]; rfl) hX rfl rfl rfl rfl, inWord_of_comp, inWord_nest]
  refine inWord_comp_congr (o := lineLetter) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;> simp

/-- The top of the right square. -/
theorem hGlue_right_top (eX : X' = oppositeLine X) (f : lineObj t₂ ⟶ lineObj Y)
    (c₁ : 𝟙_ C ⟶ lineObj (b₁ ++ (X ++ (t₁ ++ l))))
    (c₂ : 𝟙_ C ⟶ lineObj (b₂ ++ (r ++ (t₂ ++ X')))) :
    hGlue (t₂ := Y) eX c₁ (c₂ ≫ inWord (o := lineLetter) (L' := b₂ ++ (r ++ (Y ++ X'))) (b₂ ++ r)
        X' (List.append_assoc b₂ r _).symm (List.append_assoc b₂ r _).symm f) =
      hGlue eX c₁ c₂ ≫ inWord (o := lineLetter) ((b₁ ++ b₂) ++ r) (t₁ ++ l)
        (by simp) (by simp) f := by
  have e₁ : linePairing.turn (b₂ ++ (r ++ Y)) X'
      (show b₂ ++ (r ++ (Y ++ X')) = (b₂ ++ (r ++ Y)) ++ X' by simp) rfl
      (c₂ ≫ inWord (o := lineLetter) (L' := b₂ ++ (r ++ (Y ++ X'))) (b₂ ++ r)
        X' (List.append_assoc b₂ r _).symm (List.append_assoc b₂ r _).symm f) =
      linePairing.turn (b₂ ++ (r ++ t₂)) X'
        (show b₂ ++ (r ++ (t₂ ++ X')) = (b₂ ++ (r ++ t₂)) ++ X' by simp) rfl c₂ ≫
        inWord (o := lineLetter) (X' ++ (b₂ ++ r)) [] (by simp) (by simp) f :=
    LetterPairing.turn_comp_left linePairing_isCyclic (A := b₂ ++ r) (S := []) _ rfl _ rfl
      (by simp) (by simp) rfl _ _ rfl (by simp) (by simp) c₂ f
  have hX : X' ++ (b₂ ++ r) = revFlip opposite X ++ (b₂ ++ r) := by rw [eX]; rfl
  simp only [hGlue, Category.assoc]
  refine congrArg (c₁ ≫ ·) ?_
  rw [e₁, linePairing.bend_comp (U := b₂ ++ r) (W := []) (by rw [eX]; rfl) (by rw [eX]; rfl)
    hX _ _ (by simp) (by simp), inWord_of_comp, inWord_nest]
  refine inWord_comp_congr (o := lineLetter) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;> simp

/-- The bottom of the lower square. -/
theorem vGlue_bottom (eX : X' = oppositeLine X) (f : lineObj b ⟶ lineObj Y)
    (c₁ : 𝟙_ C ⟶ lineObj (b ++ (r₁ ++ (X ++ l₁))))
    (c₂ : 𝟙_ C ⟶ lineObj (X' ++ (r₂ ++ (t ++ l₂)))) :
    vGlue (b := Y) eX (c₁ ≫ inWord (o := lineLetter) (L' := Y ++ (r₁ ++ (X ++ l₁))) []
        (r₁ ++ (X ++ l₁)) rfl rfl f) c₂ =
      vGlue eX c₁ c₂ ≫ inWord (o := lineLetter) [] ((r₁ ++ r₂) ++ (t ++ (l₂ ++ l₁))) rfl rfl f := by
  rw [vGlue, vGlue, Category.assoc, Category.assoc,
    inWord_swap [] _ r₁ (by simp) (by simp)]
  congr 1
  refine inWord_comp_congr (o := lineLetter) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;> simp

/-- The top of the upper square. -/
theorem vGlue_top (eX : X' = oppositeLine X) (f : lineObj t ⟶ lineObj Y)
    (c₁ : 𝟙_ C ⟶ lineObj (b ++ (r₁ ++ (X ++ l₁))))
    (c₂ : 𝟙_ C ⟶ lineObj (X' ++ (r₂ ++ (t ++ l₂)))) :
    vGlue (t := Y) eX c₁ (c₂ ≫ inWord (o := lineLetter) (L' := X' ++ (r₂ ++ (Y ++ l₂))) (X' ++ r₂)
        l₂ (List.append_assoc X' r₂ _).symm (List.append_assoc X' r₂ _).symm f) =
      vGlue eX c₁ c₂ ≫ inWord (o := lineLetter) (b ++ (r₁ ++ r₂)) (l₂ ++ l₁)
        (by simp) (by simp) f := by
  have hX : X' ++ r₂ = revFlip opposite X ++ r₂ := by rw [eX]; rfl
  simp only [vGlue, Category.assoc]
  refine congrArg (c₁ ≫ ·) ?_
  rw [linePairing.bend_comp (U := r₂) (W := l₂) (by rw [eX]; rfl) (by rw [eX]; rfl) hX _ _ rfl rfl,
    inWord_of_comp, inWord_nest]
  refine inWord_comp_congr (o := lineLetter) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;> simp

end BordismPresentation.StringNets
