import Canon.Lemmas.BordismPresentation.StringNet.Normal.Split
import Canon.Lemmas.BordismPresentation.StringNet.Normal.WindowAlgebra

/-!
# The formulas of a window

The square over a window at a side is parallel strands followed by the mate of its bend, so the
strip of the side is a fixed value followed by a morphism on the block of the side.  The mate of
that morphism acts on the line of the band.

## Main results

* `BordismPresentation.StringNets.strip_eq`: the strip.
* `BordismPresentation.StringNets.mate_side`: the morphism on the band.
* `BordismPresentation.StringNets.band_step`: the band after the two morphisms.
* `BordismPresentation.StringNets.vGlue_two`: two strips in one frame.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {bl br bm bm' tl tr tm rr ll X₁ X₁' X₂ X₂' τ T Ω : List (C × Bool)}

/-- The morphism on the block of a side given by the square over its middle part. -/
abbrev windowMate (cp : 𝟙_ C ⟶ lineObj (oppositeLine T ++ (X₂ ++ (τ ++ X₁')))) :
    lineObj (oppositeLine (X₂ ++ (τ ++ X₁'))) ⟶ lineObj (oppositeLine T) :=
  linePairing.mate (linePairing.bend T
    (show oppositeLine T ++ (X₂ ++ (τ ++ X₁')) = revFlip opposite T ++ (X₂ ++ (τ ++ X₁')) from rfl)
    cp)

/-- A morphism on the middle of the bottom of three columns. -/
theorem hGlue_middle_bottom (e₁ : X₁' = oppositeLine X₁) (e₂ : X₂' = oppositeLine X₂)
    (cl : 𝟙_ C ⟶ lineObj (bl ++ (X₁ ++ (tl ++ ll))))
    (cm : 𝟙_ C ⟶ lineObj (bm ++ (X₂ ++ (tm ++ X₁'))))
    (cr : 𝟙_ C ⟶ lineObj (br ++ (rr ++ (tr ++ X₂')))) (g : lineObj bm ⟶ lineObj bm') :
    hGlue (b₂ := bm' ++ br) e₁ cl (hGlue (b₁ := bm') e₂
        (cm ≫ inWord (o := lineLetter) (L' := bm' ++ (X₂ ++ (tm ++ X₁'))) [] (X₂ ++ (tm ++ X₁'))
          rfl rfl g) cr) =
      hGlue e₁ cl (hGlue e₂ cm cr) ≫
        inWord (o := lineLetter) [] (rr ++ (((tr ++ tm) ++ tl) ++ ll)) rfl rfl
          (inWord (o := lineLetter) (L' := bl ++ (bm' ++ br)) bl br rfl rfl g) := by
  have nest : ∀ (x : 𝟙_ C ⟶ lineObj ((bm ++ br) ++ (rr ++ ((tr ++ tm) ++ X₁')))) (h k),
      x ≫ inWord (o := lineLetter) (L' := (bm' ++ br) ++ (rr ++ ((tr ++ tm) ++ X₁'))) []
        (br ++ (rr ++ ((tr ++ tm) ++ X₁'))) h k g =
      x ≫ inWord (o := lineLetter) [] (rr ++ ((tr ++ tm) ++ X₁')) rfl rfl
        (inWord (o := lineLetter) [] br rfl rfl g) := fun x h k => by
    rw [inWord_nest]
    exact congrArg (x ≫ ·) (eq_of_heq (inWord_heq _ _ rfl rfl rfl rfl _ _ _ _ _))
  rw [hGlue_left_bottom, nest, hGlue_right_bottom]
  simp only [inWord_nest]
  congr 1
  refine eq_of_heq (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;> simp

/-- **The strip of a side.** -/
theorem strip_eq (e₁ : X₁' = oppositeLine X₁) (e₂ : X₂' = oppositeLine X₂)
    (cl : 𝟙_ C ⟶ lineObj (bl ++ (X₁ ++ (tl ++ ll))))
    (cp : 𝟙_ C ⟶ lineObj (oppositeLine T ++ (X₂ ++ (τ ++ X₁'))))
    (cr : 𝟙_ C ⟶ lineObj (br ++ (rr ++ (tr ++ X₂')))) :
    hGlue e₁ cl (hGlue e₂ cp cr) =
      hGlue e₁ cl (hGlue e₂ (linePairing.cup (X₂ ++ (τ ++ X₁'))) cr) ≫
        inWord (o := lineLetter) [] (rr ++ (((tr ++ τ) ++ tl) ++ ll)) rfl rfl
          (inWord (o := lineLetter) (L' := bl ++ (oppositeLine T ++ br)) bl br rfl rfl
            (windowMate cp)) :=
  (congrArg (fun x => hGlue e₁ cl (hGlue e₂ x cr))
    (eq_of_heq (value_eq_cup_mate (X := T) rfl cp))).trans
    (hGlue_middle_bottom e₁ e₂ cl (linePairing.cup (X₂ ++ (τ ++ X₁'))) cr (windowMate cp))

/-- **The mate of the morphism of a side.** -/
theorem mate_side (f : lineObj T ⟶ lineObj Ω) {A A' : List (C × Bool)}
    (hA : A = bl ++ (oppositeLine Ω ++ br)) (hA' : A' = bl ++ (oppositeLine T ++ br))
    (eL : tl = oppositeLine bl) (eR : tr = oppositeLine br) :
    HEq (linePairing.mate (inWord (o := lineLetter) bl br hA hA' (linePairing.mate f)))
      (inWord (o := lineLetter) (L := tr ++ (T ++ tl)) (L' := tr ++ (Ω ++ tl))
        tr tl rfl rfl f) := by
  subst hA hA' eL eR
  have hT : oppositeLine (oppositeLine T) = T := linePairing.revFlip_revFlip' T
  have hΩ : oppositeLine (oppositeLine Ω) = Ω := linePairing.revFlip_revFlip' Ω
  refine HEq.trans (heq_of_eq (linePairing.mate_inWord (o := lineLetter) _ _
    (show revFlip opposite (bl ++ (oppositeLine T ++ br)) = revFlip opposite br ++
      (revFlip opposite (oppositeLine T) ++ revFlip opposite bl) by simp [revFlip])
    (show revFlip opposite (bl ++ (oppositeLine Ω ++ br)) = revFlip opposite br ++
      (revFlip opposite (oppositeLine Ω) ++ revFlip opposite bl) by simp [revFlip]) _)) ?_
  have key : ∀ {L L' M M' X Y X' Y' U W : List (C × Bool)} (eX : X = X') (eY : Y = Y')
      (eL : L = M) (eL' : L' = M') (h : L = U ++ (X ++ W)) (h' : L' = U ++ (Y ++ W))
      (k : M = U ++ (X' ++ W)) (k' : M' = U ++ (Y' ++ W)) (g : lineObj X ⟶ lineObj Y)
      (g' : lineObj X' ⟶ lineObj Y'), HEq g g' →
      HEq (inWord (o := lineLetter) U W h h' g) (inWord (o := lineLetter) U W k k' g') := by
    intro L L' M M' X Y X' Y' U W eX eY eL eL' h h' k k' g g' hg
    subst eX eY eL eL'
    obtain rfl := eq_of_heq hg
    rfl
  exact key hT hΩ (by simp [revFlip, oppositeLine, Function.comp_def, opposite_opposite])
    (by simp [revFlip, oppositeLine, Function.comp_def, opposite_opposite]) _ _ _ _ _ _
    (LetterPairing.mate_mate linePairing_isCyclic f)

/-- **The band after the two morphisms.** -/
theorem band_step {B B' Tl Tl' bm₀ tm₀ X₀ X₀' : List (C × Bool)} (e₁ : X₁' = oppositeLine X₁)
    (e₂ : X₀' = oppositeLine X₀)
    (c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine Tl))
    (FB : lineObj (oppositeLine B) ⟶ lineObj (oppositeLine B'))
    (FT : lineObj (oppositeLine Tl) ⟶ lineObj (oppositeLine Tl'))
    (Hp : lineObj tm₀ ⟶ lineObj tm) (Hq : lineObj bm₀ ⟶ lineObj bm)
    (cl : 𝟙_ C ⟶ lineObj (bl ++ (X₁ ++ (tl ++ []))))
    (cm : 𝟙_ C ⟶ lineObj (bm₀ ++ (X₀ ++ (tm₀ ++ X₁'))))
    (cr : 𝟙_ C ⟶ lineObj (br ++ ([] ++ (tr ++ X₀'))))
    (hB : oppositeLine B = bl ++ (bm₀ ++ br)) (hB' : oppositeLine B' = bl ++ (bm ++ br))
    (hT : oppositeLine Tl = tr ++ (tm₀ ++ tl)) (hT' : oppositeLine Tl' = tr ++ (tm ++ tl))
    (hFB : HEq FB (inWord (o := lineLetter) (L := bl ++ (bm₀ ++ br)) (L' := bl ++ (bm ++ br)) bl br
      rfl rfl Hq))
    (hFT : HEq FT (inWord (o := lineLetter) (L := tr ++ (tm₀ ++ tl)) (L' := tr ++ (tm ++ tl)) tr tl
      rfl rfl Hp))
    (hc : HEq c (hGlue e₁ cl (hGlue e₂ cm cr))) :
    HEq ((c ≫ inWord (o := lineLetter) [] (oppositeLine Tl) (by simp) rfl FB) ≫
        inWord (o := lineLetter) (oppositeLine B') [] (by simp)
          (show oppositeLine B' ++ oppositeLine Tl' = oppositeLine B' ++ (oppositeLine Tl' ++ [])
            by simp) FT)
      (hGlue (b₂ := bm ++ br) (t₂ := tr ++ tm) e₁ cl (hGlue (b₁ := bm) (t₁ := tm) e₂
        ((cm ≫ inWord (o := lineLetter) (bm₀ ++ X₀) X₁' (List.append_assoc bm₀ X₀ _).symm
            (show bm₀ ++ (X₀ ++ (tm ++ X₁')) = (bm₀ ++ X₀) ++ (tm ++ X₁') from
              (List.append_assoc bm₀ X₀ _).symm) Hp) ≫
          inWord (o := lineLetter) (L' := bm ++ (X₀ ++ (tm ++ X₁'))) [] (X₀ ++ (tm ++ X₁'))
            rfl rfl Hq) cr)) := by
  rw [hGlue_middle]
  revert c FB FT hFB hFT hc
  rw [hB, hB', hT, hT']
  intro c FB FT hFB hFT hc
  obtain rfl := eq_of_heq hFB
  obtain rfl := eq_of_heq hFT
  simp only [inWord_nest, Category.assoc]
  rw [inWord_swap _ _ (br ++ tr) (by simp) (by simp)]
  have key : ∀ {L L' : List (C × Bool)} (_ : L = L') {x : 𝟙_ C ⟶ lineObj L}
      {x' : 𝟙_ C ⟶ lineObj L'} (_ : HEq x x') {M M' : List (C × Bool)}
      {g : lineObj L ⟶ lineObj M} {g' : lineObj L' ⟶ lineObj M'} (_ : M = M') (_ : HEq g g'),
      HEq (x ≫ g) (x' ≫ g') := by
    intro L L' eL x x' hx M M' g g' eM hg
    subst eL eM
    obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hg
    rfl
  refine key ?_ hc ?_ ?_
  · simp
  · simp
  refine inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;>
    simp

variable {b b' r₁ l₁ X X' Xm Xm' rm lm d d' r₃ l₃ t : List (C × Bool)}

/-- **Two strips in one frame**, the upper one read after a half turn. -/
theorem vGlue_two (eX : X' = oppositeLine X) (em : Xm' = oppositeLine Xm)
    (sx : 𝟙_ C ⟶ lineObj (b ++ (r₁ ++ (X ++ l₁)))) (gx : lineObj b ⟶ lineObj b')
    (mid : 𝟙_ C ⟶ lineObj (X' ++ (rm ++ (Xm ++ lm))))
    (sy : 𝟙_ C ⟶ lineObj (d ++ (l₃ ++ (Xm' ++ r₃)))) (gy : lineObj d ⟶ lineObj d') :
    vGlue eX (sx ≫ inWord (o := lineLetter) (L' := b' ++ (r₁ ++ (X ++ l₁))) [] (r₁ ++ (X ++ l₁))
        rfl rfl gx)
      (vGlue (t := d') em mid (linePairing.turn (d' ++ l₃) (Xm' ++ r₃)
        (List.append_assoc d' l₃ _).symm
        (show Xm' ++ (r₃ ++ (d' ++ l₃)) = (Xm' ++ r₃) ++ (d' ++ l₃) by simp)
        (sy ≫ inWord (o := lineLetter) (L' := d' ++ (l₃ ++ (Xm' ++ r₃))) [] (l₃ ++ (Xm' ++ r₃))
          rfl rfl gy))) =
      (vGlue eX sx (vGlue (t := d) em mid (linePairing.turn (d ++ l₃) (Xm' ++ r₃)
        (List.append_assoc d l₃ _).symm
        (show Xm' ++ (r₃ ++ (d ++ l₃)) = (Xm' ++ r₃) ++ (d ++ l₃) by simp) sy)) ≫
        inWord (o := lineLetter) [] ((r₁ ++ (rm ++ r₃)) ++ (d ++ ((l₃ ++ lm) ++ l₁))) rfl rfl gx) ≫
        inWord (o := lineLetter) (b' ++ (r₁ ++ (rm ++ r₃))) ((l₃ ++ lm) ++ l₁) (by simp) (by simp)
          gy := by
  have key : linePairing.turn (d' ++ l₃) (Xm' ++ r₃) (List.append_assoc d' l₃ _).symm
      (show Xm' ++ (r₃ ++ (d' ++ l₃)) = (Xm' ++ r₃) ++ (d' ++ l₃) by simp)
      (sy ≫ inWord (o := lineLetter) (L' := d' ++ (l₃ ++ (Xm' ++ r₃))) [] (l₃ ++ (Xm' ++ r₃))
        rfl rfl gy) =
      linePairing.turn (d ++ l₃) (Xm' ++ r₃) (List.append_assoc d l₃ _).symm
        (show Xm' ++ (r₃ ++ (d ++ l₃)) = (Xm' ++ r₃) ++ (d ++ l₃) by simp) sy ≫
        inWord (o := lineLetter) (Xm' ++ r₃) l₃ (List.append_assoc Xm' r₃ _).symm
          (List.append_assoc Xm' r₃ _).symm gy :=
    LetterPairing.turn_comp_left linePairing_isCyclic (A := []) (S := l₃) (B := Xm' ++ r₃)
      (W := l₃ ++ (Xm' ++ r₃)) _ _ _ _ rfl rfl rfl _ _ (List.append_nil _).symm rfl rfl sy gy
  simp only [key, vGlue_top, vGlue_bottom, Category.assoc]

end BordismPresentation.StringNets
