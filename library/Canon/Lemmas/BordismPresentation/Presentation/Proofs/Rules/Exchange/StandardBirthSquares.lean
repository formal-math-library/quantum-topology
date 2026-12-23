/-
Squares with births for the standard pieces of a model.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.BirthSquares
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SphereCircles
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SphereValues
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Squares
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SpheresReverse

/-!
# Squares with births for the standard pieces

Every standard piece commutes with a birth when the new sphere is moved behind the components on
which it acts, and read backwards it commutes with a death.  So the standard pieces, and the
standard pieces read backwards, have squares with births.

## Main results

* `BordismPresentation.StandardPiece.hasBirthSquares_standard`: the squares, both ways.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory BordismB Opposite

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation Surgery Model
open Componentwise (swapHead)
open StandardAction (IsComponentAction componentMod)

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {J : BuildInput} (hI : J.IsCircleInput) (hA : J.data.IsAnomalyFree) {ι : J.mul.carrier → ℂ}
  (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)
  {ρ : ∀ h, componentMod (builtModel hA) h →* Aut (φ.sentence (closedComponentSentence h))}
  (H : IsComponentAction (builtModel hA) φ ρ) {cover exists_translate natural}

/-- An equation with a composed value, read with equal values. -/
theorem square_congr {D : Type*} [Category D] {X X₁ Y W Z Z₁ : D} {b : X ⟶ X₁} {S s : X₁ ⟶ Y}
    {P' : Y ⟶ W} {P : X ⟶ Z} {b' : Z ⟶ Z₁} {T t : Z₁ ⟶ W} (hS : S = s) (hT : T = t)
    (h : b ≫ s ≫ P' = P ≫ b' ≫ t) : (b ≫ S) ≫ P' = P ≫ b' ≫ T := by
  subst hS hT
  rwa [Category.assoc]

/-- An equation with a composed value on the other side, read with equal values. -/
theorem square_congr' {D : Type*} [Category D] {X Y W Z Z₁ V : D} {P' : X ⟶ Y} {T t : Y ⟶ W}
    {d : W ⟶ V} {S s : X ⟶ Z} {d' : Z ⟶ Z₁} {P : Z₁ ⟶ V} (hT : T = t) (hS : S = s)
    (h : P' ≫ t ≫ d = s ≫ d' ≫ P) : P' ≫ T ≫ d = (S ≫ d') ≫ P := by
  subst hS hT
  rwa [Category.assoc]

include hI in
/-- A standard death read backwards is the birth. -/
theorem reverse_cls_death (hs : List ℕ) :
    (Hom.reverse (Cell.cls (builtModel hA) (.death hs)) :
        standardSurface (builtModel hA) hs ⟶ standardSurface (builtModel hA) (0 :: hs)) =
      Cell.cls (builtModel hA) (.birth hs) := by
  rw [← reverse_cls_birth hI hA hs]
  exact Hom.reverse_reverse _

/-- The standard piece with a new sphere behind the components on which it acts. -/
def Cell.behind : Cell → Cell
  | .birth hs => .birth (0 :: hs)
  | .death hs => .death (0 :: hs)
  | .genus a hs => .genus a (0 :: hs)
  | .lower a hs => .lower a (0 :: hs)
  | .join a b hs => .join a b (0 :: hs)
  | .split a b hs => .split a b (0 :: hs)

include H in
/-- **The two squares of one cell**, from the two equations of values and the circles. -/
theorem hasBirthSquare_of_equations (c : Cell)
    (σ : (standardSurface (builtModel hA) (0 :: c.src)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hA) c.behind.src).carrier)
    (hσ : (standardSurface (builtModel hA) (0 :: c.src)).orientation.Preserves
      (standardSurface (builtModel hA) c.behind.src).orientation σ)
    (τ : (standardSurface (builtModel hA) (0 :: c.tgt)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hA) c.behind.tgt).carrier)
    (hτ : (standardSurface (builtModel hA) (0 :: c.tgt)).orientation.Preserves
      (standardSurface (builtModel hA) c.behind.tgt).orientation τ)
    (e : (φ.paragraph (birthPara c.src) ≫ mapValue H σ hσ) ≫ φ.paragraph c.behind.para =
      φ.paragraph c.para ≫ φ.paragraph (birthPara c.tgt) ≫ mapValue H τ hτ)
    (e' : φ.paragraph c.behind.para ≫ mapValue H τ.symm (preserves_symm τ hτ) ≫
        φ.paragraph (deathPara c.tgt) =
      (mapValue H σ.symm (preserves_symm σ hσ) ≫ φ.paragraph (deathPara c.src)) ≫
        φ.paragraph c.para)
    (hi : (pieceOf hI hA hι c.behind).index = (pieceOf hI hA hι c).index)
    (hout : Carried (Cell.cls (builtModel hA) (.birth c.tgt) ≫ Hom.ofDiffeo τ hτ)
      (pieceOf hI hA hι c).outCircle (pieceOf hI hA hι c.behind).outCircle)
    (hin : Carried (Cell.cls (builtModel hA) (.birth c.src) ≫ Hom.ofDiffeo σ hσ)
      (pieceOf hI hA hι c).inCircle (pieceOf hI hA hι c.behind).inCircle)
    (h0 : (pieceOf hI hA hι c).index = 0 → ∀ v, IsBorn (c.behind.cls (builtModel hA)) v →
      ¬IsBorn (Cell.cls (builtModel hA) (.birth c.tgt) ≫ Hom.ofDiffeo τ hτ) v)
    (h3 : (pieceOf hI hA hι c).index = 3 → ∀ v,
      IsBorn (Hom.reverse (c.behind.cls (builtModel hA)) :
        standardSurface (builtModel hA) c.behind.tgt ⟶
          standardSurface (builtModel hA) c.behind.src) v →
      ¬IsBorn (Cell.cls (builtModel hA) (.birth c.src) ≫ Hom.ofDiffeo σ hσ) v) :
    let S := standardPieces (builtModel hA) φ (fun x hx => StandardAction.map H x hx)
      (StandardAction.map_id H) (fun hx hy => StandardAction.map_comp H hx hy) (pieceOf hI hA hι)
      cover exists_translate natural
    S.HasBirthSquare (pieceOf hI hA hι c) ∧ S.op.HasBirthSquare (pieceOf hI hA hι c).reverse := by
  intro S
  have hx : IsBirth (Cell.cls (builtModel hA) (.birth c.src) ≫ Hom.ofDiffeo σ hσ) := by
    exact (isBirth_cls hI hA c.src).comp_diffeo (diffeoClasses.ofDiffeo σ hσ)
  have hy : IsBirth (Cell.cls (builtModel hA) (.birth c.tgt) ≫ Hom.ofDiffeo τ hτ) := by
    exact (isBirth_cls hI hA c.tgt).comp_diffeo (diffeoClasses.ofDiffeo τ hτ)
  refine ⟨StandardPieces.hasBirthSquare_of_values (S := S) (c := c) (c' := c.behind) hx hy hi ?_
    hout hin h0 (StandardPieces.el_zero_standard (S := S) (b := Cell.birth c.src) rfl σ hσ hx rfl)
    (StandardPieces.el_zero_standard (S := S) (b := Cell.birth c.tgt) rfl τ hτ hy rfl) e, ?_⟩
  · refine IsModelValue.eq H
      (((isModelValue_cls (.birth c.src)).comp (isModelValue_ofDiffeo H σ hσ)).comp
        (isModelValue_cls c.behind)) ?_
    exact e ▸ (isModelValue_cls c).comp
      ((isModelValue_cls (.birth c.tgt)).comp (isModelValue_ofDiffeo H τ hτ))
  have hc : c.behind.cls (builtModel hA) ≫
      CategoryStruct.comp (X := standardSurface (builtModel hA) c.behind.tgt)
        (Hom.ofDiffeo τ.symm (preserves_symm τ hτ)) (Cell.cls (builtModel hA) (.death c.tgt)) =
      CategoryStruct.comp (X := standardSurface (builtModel hA) c.behind.src)
        (Hom.ofDiffeo σ.symm (preserves_symm σ hσ))
        (Cell.cls (builtModel hA) (.death c.src)) ≫ c.cls (builtModel hA) := by
    refine IsModelValue.eq H ((isModelValue_cls c.behind).comp
      ((isModelValue_ofDiffeo H τ.symm (preserves_symm τ hτ)).comp
        (isModelValue_cls (.death c.tgt)))) ?_
    exact e' ▸ ((isModelValue_ofDiffeo H σ.symm (preserves_symm σ hσ)).comp
      (isModelValue_cls (.death c.src))).comp (isModelValue_cls c)
  have ex := StandardPieces.el_zero_standard (S := S.op) (b := Cell.death c.tgt) rfl τ hτ hy
    (congrArg (CategoryStruct.comp · _) (reverse_cls_death hI hA c.tgt).symm)
  have ey := StandardPieces.el_zero_standard (S := S.op) (b := Cell.death c.src) rfl σ hσ hx
    (congrArg (CategoryStruct.comp · _) (reverse_cls_death hI hA c.src).symm)
  refine StandardPieces.hasBirthSquare_of_values (S := S.op) (c := c) (c' := c.behind) hy hx
    ?_ ?_ ?_ ?_ (fun h => h3 ?_) (ex.trans (congrArg (CategoryStruct.comp _) (S.mapD_op τ hτ)))
    (ey.trans (congrArg (CategoryStruct.comp _) (S.mapD_op σ hσ))) ?_
  · show (pieceOf hI hA hι c.behind).reverse.index = (pieceOf hI hA hι c).reverse.index
    rw [Piece.index_reverse, Piece.index_reverse, hi]
  · exact reverse_square hc (reverse_cls_death hI hA c.tgt) (Hom.reverse_ofDiffeo _ _)
      (reverse_cls_death hI hA c.src) (Hom.reverse_ofDiffeo _ _)
  · show Carried _ (pieceOf hI hA hι c).reverse.outCircle
      (pieceOf hI hA hι c.behind).reverse.outCircle
    rw [Piece.outCircle_reverse, Piece.outCircle_reverse]
    exact hin
  · show Carried _ (pieceOf hI hA hι c).reverse.inCircle
      (pieceOf hI hA hι c.behind).reverse.inCircle
    rw [Piece.inCircle_reverse, Piece.inCircle_reverse]
    exact hout
  · change (pieceOf hI hA hι c).reverse.index = 0 at h
    rw [Piece.index_reverse] at h
    have := (pieceOf hI hA hι c).index_le_three
    omega
  · exact congrArg Quiver.Hom.op e'

include H in
/-- **The standard pieces have squares with births, also read backwards.** -/
theorem hasBirthSquares_standard :
    let S := standardPieces (builtModel hA) φ (fun x hx => StandardAction.map H x hx)
      (StandardAction.map_id H) (fun hx hy => StandardAction.map_comp H hx hy) (pieceOf hI hA hι)
      cover exists_translate natural
    S.HasBirthSquares ∧ S.op.HasBirthSquares := by
  intro S
  suffices h : ∀ c : Cell, S.HasBirthSquare (pieceOf hI hA hι c) ∧
      S.op.HasBirthSquare (pieceOf hI hA hι c).reverse from
    ⟨StandardPieces.hasBirthSquares_of_cells fun c => (h c).1,
      StandardPieces.hasBirthSquares_of_cells (S := S.op) fun c => (h c).2⟩
  have hrefl : ∀ A, mapValue H (A := A) (B := A) (Diffeomorph.refl _ _ ∞) (preserves_refl _) =
      𝟙 (φ.sentence (closedStandard A)) := fun A => S.mapD_refl _ _ fun _ => rfl
  have hrefl' : ∀ A, mapValue H (A := A) (B := A) (Diffeomorph.refl _ _ ∞).symm
      (preserves_symm _ (preserves_refl _)) = 𝟙 (φ.sentence (closedStandard A)) :=
    fun A => S.mapD_refl _ _ fun _ => rfl
  intro c
  cases c with
  | birth hs =>
    have h := exists_front H 0 0 hs
    obtain ⟨τ, hτ, eτ, eτ', hf⟩ := h
    refine hasBirthSquare_of_equations hI hA hι H (.birth hs) (Diffeomorph.refl _ _ ∞)
      (preserves_refl _) τ hτ ?_ ?_ rfl .none .none (fun _ v hv => not_isBorn_front hA τ hτ hf hv)
      (fun h => absurd h (by simp [pieceOf, Piece.index]))
    · exact square_congr (hrefl (0 :: hs)) eτ ((congrArg (CategoryStruct.comp _)
        (Category.id_comp _)).trans (birth_past_birth φ hs))
    · exact square_congr' eτ' (hrefl' (0 :: hs))
        ((death_past_birth φ hs).trans (Category.id_comp _).symm)
  | death hs =>
    have h := exists_front H 0 0 hs
    obtain ⟨σ, hσ, eσ, eσ', hf⟩ := h
    refine hasBirthSquare_of_equations hI hA hι H (.death hs) σ hσ (Diffeomorph.refl _ _ ∞)
      (preserves_refl _) ?_ ?_ rfl .none .none (fun h => absurd h (by simp [pieceOf, Piece.index]))
      (fun _ v hv => not_isBorn_front hA σ hσ hf
        (by erw [reverse_cls_death hI hA (0 :: hs)] at hv; exact hv))
    · exact square_congr eσ (hrefl (0 :: hs)) ((death_past_birth φ hs).trans
        (congrArg (CategoryStruct.comp _) (Category.comp_id _).symm))
    · exact square_congr' (hrefl' (0 :: hs)) eσ' ((congrArg (CategoryStruct.comp _)
        (Category.id_comp _)).trans (death_past_death φ hs))
  | genus a hs =>
    have h := exists_front H a 0 hs
    obtain ⟨σ, hσ, eσ, eσ', -⟩ := h
    have h := exists_front H (a + 1) 0 hs
    obtain ⟨τ, hτ, eτ, eτ', hf⟩ := h
    refine hasBirthSquare_of_equations hI hA hι H (.genus a hs) σ hσ τ hτ ?_ ?_ rfl
      (carried_front hA τ hτ hf (exists_genusFront hI hA hι a hs)
        (exists_genusFront hI hA hι a (0 :: hs))) .none
      (fun h => absurd h (by simp [pieceOf, Piece.index]))
      (fun h => absurd h (by simp [pieceOf, Piece.index]))
    · refine square_congr eσ eτ ?_
      exact birth_past_one φ (P := fun l => φ.paragraph (genusPara a l))
        (fun m => paragraph_genusPara_natural φ a m) hs
    · refine square_congr' eτ' eσ' ?_
      exact death_past_one φ (P := fun l => φ.paragraph (genusPara a l))
        (fun m => paragraph_genusPara_natural φ a m) hs
  | lower a hs =>
    have h := exists_front H (a + 1) 0 hs
    obtain ⟨σ, hσ, eσ, eσ', hf⟩ := h
    have h := exists_front H a 0 hs
    obtain ⟨τ, hτ, eτ, eτ', -⟩ := h
    refine hasBirthSquare_of_equations hI hA hι H (.lower a hs) σ hσ τ hτ ?_ ?_ rfl .none
      (carried_front hA σ hσ hf (exists_genusFront hI hA hι a hs)
        (exists_genusFront hI hA hι a (0 :: hs)))
      (fun h => absurd h (by simp [pieceOf, Piece.index]))
      (fun h => absurd h (by simp [pieceOf, Piece.index]))
    · refine square_congr eσ eτ ?_
      exact birth_past_one φ (P := fun l => φ.paragraph (lowerPara a l))
        (fun m => paragraph_lowerPara_natural φ a m) hs
    · refine square_congr' eτ' eσ' ?_
      exact death_past_one φ (P := fun l => φ.paragraph (lowerPara a l))
        (fun m => paragraph_lowerPara_natural φ a m) hs
  | join a b hs =>
    have h := exists_front_two φ H a b hs
    obtain ⟨σ, hσ, ev, ev'⟩ := h
    have h := exists_front H (b + a) 0 hs
    obtain ⟨τ, hτ, eτ, eτ', hf⟩ := h
    refine hasBirthSquare_of_equations hI hA hι H (.join a b hs) σ hσ
      τ hτ ?_ ?_ rfl
      (carried_front hA τ hτ hf (exists_joinFront hI hA a b hs)
        (exists_joinFront hI hA a b (0 :: hs))) .none
      (fun h => absurd h (by simp [pieceOf, Piece.index]))
      (fun h => absurd h (by simp [pieceOf, Piece.index]))
    · refine square_congr ev eτ ?_
      exact birth_past_join φ a b hs
    · refine square_congr' eτ' ev' ?_
      exact death_past_join φ a b hs
  | split a b hs =>
    have h := exists_front_two φ H a b hs
    obtain ⟨τ, hτ, ev, ev'⟩ := h
    have h := exists_front H (b + a) 0 hs
    obtain ⟨σ, hσ, eσ, eσ', hf⟩ := h
    refine hasBirthSquare_of_equations hI hA hι H (.split a b hs) σ hσ τ hτ ?_ ?_ rfl .none
      (carried_front hA σ hσ hf (exists_joinFront hI hA a b hs)
        (exists_joinFront hI hA a b (0 :: hs)))
      (fun h => absurd h (by simp [pieceOf, Piece.index]))
      (fun h => absurd h (by simp [pieceOf, Piece.index]))
    · refine square_congr eσ ev ?_
      exact birth_past_split φ a b hs
    · refine square_congr' ev' eσ' ?_
      exact death_past_split φ a b hs

end BordismPresentation.StandardPiece
