/-
The cells at the head of a forest commute with squares.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Basic
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CellNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Products
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.Slide

/-!
# Cells at the head commute with squares

A square between the tails of two coloured lists and squares by which its side carries their
colours give squares between the lists.  The merge, the exchange, the cup and the pair at the head
of a forest commute with these as soon as the carried squares commute with the merge, the passage
and the absorption of the colours.

## Main definitions

* `Push.Forest.stepSquare`: a square with a letter in front of it.

## Main results

* `Push.Forest.isCompatible_mergeCell`, `Push.Forest.isCompatible_exchangeHead`,
  `Push.Forest.isCompatible_exchangeCell`,
  `Push.Forest.isCompatible_unitCell`, `Push.Forest.isCompatible_pairCell`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a Y Y' X X' : M}
  {O : Y ⟶ X} {O' : Y' ⟶ X'} {g : Y ⟶ Y'} {F : X ⟶ X'}

/-- A square with a letter in front of it, carried by an action. -/
abbrev stepSquare {p : tensorObj a X ⟶ X} {p' : tensorObj a X' ⟶ X'}
    (s : BicatSquare O O' g F) (e : Carries p p' F) :
    BicatSquare (tensorHom (𝟙 a) O ≫ p) (tensorHom (𝟙 a) O' ≫ p') (tensorHom (𝟙 a) g) F :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s) e

variable {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q q' : ℕ}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom) {L L' : List PUnit.{o + 1}}
  {f : nest (letterObj a) L ⟶ nest (letterObj a) L'} {H : slots a q ⟶ slots a q'}
  {cs : NestColouring q L} {cs' : NestColouring q' L'}
  {s : BicatSquare (openForest m i q cs) (openForest m i q' cs') f H}

/-- The merge at the head of any product commutes with squares. -/
theorem isCompatible_mergeHead {p : tensorObj a X ⟶ X} {p' : tensorObj a X' ⟶ X'}
    (s : BicatSquare O O' g F) {μ : Carries (pantsHead m X) p p}
    {μ' : Carries (pantsHead m X') p' p'} (e : Carries p p' F)
    (he : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e) e)
      (BicatSquare.paste (pantsHeadNat m F) e) μ μ') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (pantsHeadNat m g) (stepSquare s e))
      (stepSquare (stepSquare s e) e)
      (Move.merge O μ).iso (Move.merge O' μ').iso := by
  dsimp only [Move.merge, stepSquare]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact he.symm
      | exact (isCompatible_pantsHeadNat_squares m s).symm
      | exact isCompatible_compTensorLeft _ _ _
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- The merge at the head commutes with squares. -/
theorem isCompatible_mergeCell {c : Fin q} {c' : Fin q'}
    (e : Carries (act m q c) (act m q' c') H)
    (he : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e) e)
      (BicatSquare.paste (pantsHeadNat m H) e) (merge m α q c) (merge m α q' c')) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (pantsHeadNat m f) (stepSquare s e))
      (stepSquare (stepSquare s e) e)
      (mergeCell α c cs) (mergeCell α c' cs') :=
  isCompatible_mergeHead s e he

/-- An exchange of two letters in front of any products commutes with squares. -/
theorem isCompatible_exchangeHead {Y Y' X X' : M} {p p₁ : tensorObj a X ⟶ X}
    {p' p₁' : tensorObj a X' ⟶ X'} {O : Y ⟶ X} {O' : Y' ⟶ X'} {g : Y ⟶ Y'} {F : X ⟶ X'}
    (s : BicatSquare O O' g F) {σ : Carries (shift p) p p₁} {σ' : Carries (shift p') p' p₁'}
    (e : Carries p p' F) (e₁ : Carries p₁ p₁' F)
    (hp : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e₁) e)
      (BicatSquare.paste e.shift e₁) σ σ') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) g) (stepSquare (stepSquare s e) e₁))
      (stepSquare (stepSquare s e₁) e)
      (Move.exchange O σ).iso (Move.exchange O' σ').iso := by
  dsimp only [Move.exchange, stepSquare]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact hp.symm
      | exact (isCompatible_swapHeadNat_squares _ _ s).symm
      | exact isCompatible_compTensorLeft _ _ _
      | exact (isCompatible_compTensorLeft _ _ _).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- The exchange at the head commutes with squares. -/
theorem isCompatible_exchangeCell {c d : Fin q} {c' d' : Fin q'}
    {p : Carries (shift (act m q c)) (act m q c) (act m q d)}
    {p' : Carries (shift (act m q' c')) (act m q' c') (act m q' d')}
    (e : Carries (act m q c) (act m q' c') H) (e' : Carries (act m q d) (act m q' d') H)
    (hp : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e') e)
      (BicatSquare.paste e.shift e') p p') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) f) (stepSquare (stepSquare s e) e'))
      (stepSquare (stepSquare s e') e)
      (exchangeCell p cs) (exchangeCell p' cs') :=
  isCompatible_exchangeHead s e e' hp

/-- The cup at the head commutes with squares. -/
theorem isCompatible_unitCell {c : Fin q} {c' : Fin q'}
    (e : Carries (act m q c) (act m q' c') H)
    (he : BicatSquare.IsCompatible (BicatSquare.paste (cupHeadNat i H) e) (BicatSquare.id H)
      (absorb m l q c) (absorb m l q' c')) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i f) (stepSquare s e)) s
      (unitCell l c cs) (unitCell l c' cs') := by
  dsimp only [unitCell, stepSquare]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact he
      | exact (isCompatible_cupHeadNat_squares i s).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact isCompatible_paste_id _

/-- The square of a pair absorbed by two colours. -/
abbrev pairSquare (k : unit ⟶ tensorObj a a) {c d : Fin q} {c' d' : Fin q'}
    (e : Carries (act m q c) (act m q' c') H) (e' : Carries (act m q d) (act m q' d') H) :
    BicatSquare (pairAct m k c d) (pairAct m k c' d') H H :=
  BicatSquare.paste (coevHeadNat k H)
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e') e)

/-- The pair at the head commutes with squares. -/
theorem isCompatible_pairCell (k : unit ⟶ tensorObj a a) {c d : Fin q} {c' d' : Fin q'}
    (e : Carries (act m q c) (act m q' c') H) (e' : Carries (act m q d) (act m q' d') H) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (coevHeadNat k f) (stepSquare (stepSquare s e') e))
      (BicatSquare.paste s (pairSquare k e e'))
      (pairCell k c d cs) (pairCell k c' d' cs') := by
  dsimp only [pairCell, stepSquare, pairSquare]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact (isCompatible_coevHeadNat_squares (obj := fun _ : PUnit.{1} => a) (a := PUnit.unit)
        (b := PUnit.unit) k s).symm
      | exact (isCompatible_compTensorLeft _ _ _).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

end BordismPresentation.Push.Forest
