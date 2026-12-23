/-
The product of the values of two families of wells beside each other.
-/
import Canon.Lemmas.CircleCore.Columns.Lifts
import Canon.Lemmas.CircleCore.Columns.PairLevels
import Canon.Lemmas.CircleCore.Columns.SingleFillings
import Canon.Lemmas.CircleCore.States.Pairings
import Canon.Lemmas.CircleCore.States.SheetValue

/-!
# Products of two families of wells beside each other

A sheet over two families of wells passes the right ones first. So its value is the product of those
of the sheets over the left wells and over the right ones.

## Main definitions and results

* `AdditionalLemmas.CircleCore.columnProduct`: the product.
* `AdditionalLemmas.CircleCore.columnProduct_face`: it does not change if a level is forgotten.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SimplexCategory (δ σ)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hR : IsStrictTarget R)

include hR in
theorem IsStrictTarget.rlp_pairs {x : (R.obj (1 : ℕ)).Obj} {a : SimplexCategory} {b : ℕ} :
    (MorphismProperty.monomorphisms _).rlp (toLabelledPairs (R := R) (x := x) (a := a) (b := b)) :=
  rlp_toLabelledPairs hR.fibrant hR.monoidal hR.segal hR.point

variable {x : (R.obj (1 : ℕ)).Obj} {B : Type*} [Category* B] [MonoidalCategory B]
  {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  (τ : (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (0 : Fin 3))) ⋙ F).prod'
    (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (2 : Fin 3))) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (1 : Fin 3))) ⋙ F) (b : ℕ)

/-- **The product of the values of two families of wells beside each other.** -/
def columnProduct : (hoCat.map labelledPairs.left ⋙ sheetValue hR F b).prod'
    (hoCat.map labelledPairs.right ⋙ sheetValue hR F b) ⋙ tensor B ≅
      hoCat.map labelledPairs.both ⋙ sheetValue hR F b :=
  spanProduct hR.rlp hR.rlp_pairs τ left_comp_toLabelledWells both_comp_toLabelledWells
    right_comp_toLabelledWells filledPairs.grid_left.symm filledPairs.grid_both.symm
      filledPairs.grid_right.symm

variable {b}

/-- The product does not change if a level is forgotten. -/
theorem columnProduct_face (i : Fin (b + 2)) {P' : ((labelledPairs (b + 1)).space x ⦋1⦌).Obj}
    {P : ((labelledPairs b).space x ⦋1⦌).Obj} (hP : objMap (labelledPairs.face i) P' = P)
    {l₁ l₂ l : ((labelledWells b).space x ⦋1⦌).Obj}
    {l₁' l₂' l' : ((labelledWells (b + 1)).space x ⦋1⦌).Obj} (h₁ : objMap labelledPairs.left P = l₁)
    (h₂ : objMap labelledPairs.right P = l₂) (h : objMap labelledPairs.both P = l)
    (h₁' : objMap labelledPairs.left P' = l₁') (h₂' : objMap labelledPairs.right P' = l₂')
    (h' : objMap labelledPairs.both P' = l') (m₁ : objMap (labelledWells.face i) l₁' = l₁)
    (m₂ : objMap (labelledWells.face i) l₂' = l₂) (m : objMap (labelledWells.face i) l' = l) :
    (faceIso hR F i l₁' m₁ ⊗ᵢ faceIso hR F i l₂' m₂) ≪≫
        productAt (columnProduct hR τ (b + 1)) P' h₁' h₂' h' =
      productAt (columnProduct hR τ b) P h₁ h₂ h ≪≫ faceIso hR F i l' m :=
  spanProduct_map hR.rlp hR.rlp_pairs τ left_comp_toLabelledWells both_comp_toLabelledWells
    right_comp_toLabelledWells filledPairs.grid_left.symm filledPairs.grid_both.symm
    filledPairs.grid_right.symm hR.rlp hR.rlp_pairs left_comp_toLabelledWells
    both_comp_toLabelledWells right_comp_toLabelledWells filledPairs.grid_left.symm
    filledPairs.grid_both.symm filledPairs.grid_right.symm (face_comp_toLabelledWells i)
    (face_comp_long i) (face_comp_toLabelledPairs i) (filledPairs.face_comp_grid i)
    (filledPairs.face_comp_left i) (filledPairs.face_comp_both i) (filledPairs.face_comp_right i) hP
    h₁ h₂ h h₁' h₂' h' m₁ m₂ m

end AdditionalLemmas.CircleCore

end
