/-
Products of sheets in a row.
-/
import Canon.Lemmas.CircleCore.States.Pairings
import Canon.Lemmas.CircleCore.States.SheetValue

/-!
# Products of sheets in a row

The value of a sheet with two columns of wells is the product of the values of its columns, if
strict grids with two columns have such products. The last column comes first.

## Main definitions and results

* `AdditionalLemmas.CircleCore.rowProduct`: the product.
* `AdditionalLemmas.CircleCore.rowProduct_face`: surfaces may be counted with the states or with the
  sheets.
* `AdditionalLemmas.CircleCore.rowProduct_assoc`: the product is associative.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SimplexCategory (δ)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {B : Type*} [Category* B] [MonoidalCategory B]
  {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hR : IsStrictTarget R) {x : (R.obj (1 : ℕ)).Obj}
  {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  (τ : (hoCat.map (strictGrids.map (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F).prod'
    (hoCat.map (strictGrids.map (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) {b : ℕ}

/-- **The value of a sheet with two columns of wells is the product of the values of its columns.**
-/
def rowProduct (b : ℕ) : (hoCat.map (ColumnSystem.restrict (δ 0)) ⋙ sheetValue hR F b).prod'
    (hoCat.map (ColumnSystem.restrict (a := ⦋2⦌) (δ 2)) ⋙ sheetValue hR F b) ⋙ tensor B ≅
      hoCat.map (ColumnSystem.restrict (δ 1)) ⋙ sheetValue hR F b :=
  spanProduct hR.rlp hR.rlp τ (restrict_comp_toLabelledWells _) (restrict_comp_toLabelledWells _)
    (restrict_comp_toLabelledWells _) (restrict_comp_long _) (restrict_comp_long _)
    (restrict_comp_long _)

/-- A surface may be counted with the states or with the sheets. -/
theorem rowProduct_face (i : Fin (b + 2)) {L' : ((labelledWells (b + 1)).space x ⦋2⦌).Obj}
    {L : ((labelledWells b).space x ⦋2⦌).Obj} (hL : objMap (labelledWells.face i) L' = L)
    {l₁ l₂ l : ((labelledWells b).space x ⦋1⦌).Obj}
    {l₁' l₂' l' : ((labelledWells (b + 1)).space x ⦋1⦌).Obj}
    (h₁ : objMap (ColumnSystem.restrict (δ 0)) L = l₁)
    (h₂ : objMap (ColumnSystem.restrict (δ 2)) L = l₂)
    (h : objMap (ColumnSystem.restrict (δ 1)) L = l)
    (h₁' : objMap (ColumnSystem.restrict (δ 0)) L' = l₁')
    (h₂' : objMap (ColumnSystem.restrict (δ 2)) L' = l₂')
    (h' : objMap (ColumnSystem.restrict (δ 1)) L' = l')
    (m₁ : objMap (labelledWells.face i) l₁' = l₁) (m₂ : objMap (labelledWells.face i) l₂' = l₂)
    (m : objMap (labelledWells.face i) l' = l) :
    (faceIso hR F i l₁' m₁ ⊗ᵢ faceIso hR F i l₂' m₂) ≪≫
        productAt (rowProduct hR τ (b + 1)) L' h₁' h₂' h' =
      productAt (rowProduct hR τ b) L h₁ h₂ h ≪≫ faceIso hR F i l' m :=
  spanProduct_map hR.rlp hR.rlp τ _ _ _ _ _ _ hR.rlp hR.rlp _ _ _ _ _ _ _ _
    (face_comp_toLabelledWells i) (face_comp_long i) (filledWells.restrict_comp_face i _).symm
    (filledWells.restrict_comp_face i _).symm (filledWells.restrict_comp_face i _).symm hL h₁ h₂ h
    h₁' h₂' h' m₁ m₂ m

/-- The columns that two faces of a triple of columns share. -/
theorem filledWells.restrict_comp_restrict_eq {i i' : Fin 3} {j j' : Fin 4}
    (h : δ i ≫ δ j = δ i' ≫ δ j') : (ColumnSystem.restrict (δ j) :
      (filledWells b).space x ⦋3⦌ ⟶ (filledWells b).space x ⦋2⦌) ≫ ColumnSystem.restrict (δ i) =
        ColumnSystem.restrict (δ j') ≫ ColumnSystem.restrict (δ i') :=
  (ColumnSystem.restrict_comp_restrict _ _).trans
    ((congrArg ColumnSystem.restrict h).trans (ColumnSystem.restrict_comp_restrict _ _).symm)

variable {τ}

/-- **The product of sheets in a row is associative** if that of strict grids is so. -/
theorem rowProduct_assoc
    (h : IsAssociative τ fun i => strictGrids.map (x := x) (δ (i : Fin 4)) (𝟙 ⦋1⦌)) :
    IsAssociative (rowProduct hR τ b) fun i => ColumnSystem.restrict (δ (i : Fin 4)) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := edges_of_faces
  exact h.spanProduct hR.rlp hR.rlp τ _ _ _ _ _ _ hR.rlp
    (fun i => restrict_comp_toLabelledWells (δ i)) (fun i => restrict_comp_long (δ i))
    (filledWells.restrict_comp_restrict_eq e₁.symm) (filledWells.restrict_comp_restrict_eq e₆.symm)
    (filledWells.restrict_comp_restrict_eq e₅.symm) (filledWells.restrict_comp_restrict_eq e₄.symm)
    (filledWells.restrict_comp_restrict_eq e₂.symm) (filledWells.restrict_comp_restrict_eq e₃.symm)

end AdditionalLemmas.CircleCore

end
