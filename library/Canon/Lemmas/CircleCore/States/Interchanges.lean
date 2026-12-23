/-
Interchange of two products of values.
-/
import Canon.Lemmas.CircleCore.Columns.PairColumns
import Canon.Lemmas.CircleCore.States.ColumnValue
import Canon.Lemmas.CircleCore.States.RowValue

/-!
# Interchange of products of sheets

A sheet over two families of wells may have two columns. Then its value is the product of four
values, in two ways: along the rows and along the columns of wells. They are compatible with the
interchange of the inner two factors if strict grids have this property.

## Main results

* `AdditionalLemmas.CircleCore.IsInterchange.spanProduct`: interchange of the products of the values of a
  span.
* `AdditionalLemmas.CircleCore.rowProduct_interchange`: interchange of the products of sheets.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SimplexCategory (δ)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]

section Spans

variable {P Y Q P₂ Y₂ Q₂ P₂' Y₂' Q₂' P₃ Y₃ Q₃ : NUpleSimplicialSpace.{0} 1} {p : P ⟶ Y} {q : P ⟶ Q}
  {p₂ : P₂ ⟶ Y₂} {q₂ : P₂ ⟶ Q₂} {p₂' : P₂' ⟶ Y₂'} {q₂' : P₂' ⟶ Q₂'} {p₃ : P₃ ⟶ Y₃} {q₃ : P₃ ⟶ Q₃}
  (hp : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p)
  (hp₂ : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p₂)
  (hp₂' : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p₂')
  (hp₃ : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p₃) {F : hoCat Q ⥤ B}
  {d₀ d₁ d₂ : Q₂ ⟶ Q} {f₀ f₁ f₂ : Y₂ ⟶ Y} {g₀ g₁ g₂ : P₂ ⟶ P}
  {τ : (hoCat.map d₀ ⋙ F).prod' (hoCat.map d₂ ⋙ F) ⋙ tensor B ≅ hoCat.map d₁ ⋙ F}
  (w₀ : g₀ ≫ p = p₂ ≫ f₀) (w₁ : g₁ ≫ p = p₂ ≫ f₁) (w₂ : g₂ ≫ p = p₂ ≫ f₂)
  (v₀ : g₀ ≫ q = q₂ ≫ d₀) (v₁ : g₁ ≫ q = q₂ ≫ d₁) (v₂ : g₂ ≫ q = q₂ ≫ d₂)
  {d₀' d₁' d₂' : Q₂' ⟶ Q} {f₀' f₁' f₂' : Y₂' ⟶ Y} {g₀' g₁' g₂' : P₂' ⟶ P}
  {τ' : (hoCat.map d₀' ⋙ F).prod' (hoCat.map d₂' ⋙ F) ⋙ tensor B ≅ hoCat.map d₁' ⋙ F}
  (w₀' : g₀' ≫ p = p₂' ≫ f₀') (w₁' : g₁' ≫ p = p₂' ≫ f₁') (w₂' : g₂' ≫ p = p₂' ≫ f₂')
  (v₀' : g₀' ≫ q = q₂' ≫ d₀') (v₁' : g₁' ≫ q = q₂' ≫ d₁') (v₂' : g₂' ≫ q = q₂' ≫ d₂')

include hp₃ in
/-- The interchange of products of the values of a span, from that of the products that they come
from. -/
theorem IsInterchange.spanProduct {e : Fin 3 → (Q₃ ⟶ Q₂)} {e' : Fin 3 → (Q₃ ⟶ Q₂')}
    (h : IsInterchange τ τ' e e') {E : Fin 3 → (Y₃ ⟶ Y₂)} {E' : Fin 3 → (Y₃ ⟶ Y₂')}
    {G : Fin 3 → (P₃ ⟶ P₂)} {G' : Fin 3 → (P₃ ⟶ P₂')} (W : ∀ i, G i ≫ p₂ = p₃ ≫ E i)
    (W' : ∀ i, G' i ≫ p₂' = p₃ ≫ E' i) (V : ∀ i, G i ≫ q₂ = q₃ ≫ e i)
    (V' : ∀ i, G' i ≫ q₂' = q₃ ≫ e' i) (r₀ : G' 0 ≫ g₀' = G 0 ≫ g₀) (r₀₁ : G' 0 ≫ g₁' = G 1 ≫ g₀)
    (r₀₂ : G' 0 ≫ g₂' = G 2 ≫ g₀) (r₁₀ : G' 1 ≫ g₀' = G 0 ≫ g₁) (r₁ : G' 1 ≫ g₁' = G 1 ≫ g₁)
    (r₁₂ : G' 1 ≫ g₂' = G 2 ≫ g₁) (r₂₀ : G' 2 ≫ g₀' = G 0 ≫ g₂) (r₂₁ : G' 2 ≫ g₁' = G 1 ≫ g₂)
    (r₂ : G' 2 ≫ g₂' = G 2 ≫ g₂) :
    IsInterchange (CircleCore.spanProduct hp hp₂ τ w₀ w₁ w₂ v₀ v₁ v₂)
      (CircleCore.spanProduct hp hp₂' τ' w₀' w₁' w₂' v₀' v₁' v₂') E E' := by
  intro L l hl l' hl' a h₀ h₁ h₂ h₀' h₁' h₂'
  obtain ⟨s, hs⟩ := exists_section hp₃
  have hz : objMap p₃ (objMap s L) = L := congrArg (fun t => objMap t L) hs
  generalize objMap s L = z at hz
  let g : Fin 3 → (P₂ ⟶ P) := ![g₀, g₁, g₂]
  let x (i j : Fin 3) : P.Obj := objMap (g i) (objMap (G j) z)
  have u (j : Fin 3) : objMap p₂ (objMap (G j) z) = l j :=
    (objMap_objMap_eq (W j) z).trans ((congrArg (objMap (E j)) hz).trans (hl j))
  have u' (i : Fin 3) : objMap p₂' (objMap (G' i) z) = l' i :=
    (objMap_objMap_eq (W' i) z).trans ((congrArg (objMap (E' i)) hz).trans (hl' i))
  have hx (i : Fin 3) : objMap g₀' (objMap (G' i) z) = x i 0 ∧
      objMap g₁' (objMap (G' i) z) = x i 1 ∧ objMap g₂' (objMap (G' i) z) = x i 2 := by
    fin_cases i
    exacts [⟨objMap_objMap_eq r₀ z, objMap_objMap_eq r₀₁ z, objMap_objMap_eq r₀₂ z⟩,
      ⟨objMap_objMap_eq r₁₀ z, objMap_objMap_eq r₁ z, objMap_objMap_eq r₁₂ z⟩,
      ⟨objMap_objMap_eq r₂₀ z, objMap_objMap_eq r₂₁ z, objMap_objMap_eq r₂ z⟩]
  have hp' (i j : Fin 3) : objMap p (x i j) = a i j := by
    fin_cases i
    exacts [(objMap_objMap_eq w₀ _).trans ((congrArg (objMap f₀) (u j)).trans (h₀ j)),
      (objMap_objMap_eq w₁ _).trans ((congrArg (objMap f₁) (u j)).trans (h₁ j)),
      (objMap_objMap_eq w₂ _).trans ((congrArg (objMap f₂) (u j)).trans (h₂ j))]
  have k (j : Fin 3) := productAt_spanProduct hp hp₂ τ w₀ w₁ w₂ v₀ v₁ v₂ _ (u j)
    (objMap_objMap_eq (V j) z) (x₁ := x 0 j) rfl (x₂ := x 2 j) rfl (x := x 1 j) rfl rfl rfl rfl
    (h₀ j) (h₂ j) (h₁ j)
  have k' (i : Fin 3) := productAt_spanProduct hp hp₂' τ' w₀' w₁' w₂' v₀' v₁' v₂' _ (u' i)
    (objMap_objMap_eq (V' i) z) (hx i).1 (hx i).2.2 (hx i).2.1 rfl rfl rfl (h₀' i) (h₂' i) (h₁' i)
  choose t₀ t₂ t₁ _ _ _ k using k
  choose t₀' t₂' t₁' _ _ _ k' using k'
  rw [k 0, k 1, k 2, k' 0, k' 1, k' 2]
  exact interchange_of_isos (fun i j => spanIso hp F (x i j) (hp' i j) rfl)
    (m := fun j => productAt τ _ (t₀ j) (t₂ j) (t₁ j))
    (n := fun i => productAt τ' _ (t₀' i) (t₂' i) (t₁' i))
    (h (objMap q₃ z) _ (fun _ => rfl) _ (fun _ => rfl) (a := fun i j => objMap q (x i j)) t₀ t₁ t₂
      t₀' t₁' t₂')

end Spans

section Sheets

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hR : IsStrictTarget R)
  {x : (R.obj (1 : ℕ)).Obj} {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  {τ : (hoCat.map (strictGrids.map (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F).prod'
    (hoCat.map (strictGrids.map (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F}
  {τ' : (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (0 : Fin 3))) ⋙ F).prod'
    (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (2 : Fin 3))) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (1 : Fin 3))) ⋙ F} {b : ℕ}

/-- The left wells, all wells and the right wells. -/
abbrev labelledPairs.part {a : SimplexCategory} (j : Fin 3) :
    (labelledPairs b).space x a ⟶ (labelledWells b).space x a :=
  match j with
  | 0 => labelledPairs.left
  | 1 => labelledPairs.both
  | 2 => labelledPairs.right

/-- The left wells, all wells and the right wells, filled. -/
abbrev filledPairs.part {a : SimplexCategory} (j : Fin 3) :
    (filledPairs b).space x a ⟶ (filledWells b).space x a :=
  match j with
  | 0 => filledPairs.left
  | 1 => filledPairs.both
  | 2 => filledPairs.right

/-- **The interchange of the products of sheets** along rows and along columns of wells. -/
theorem rowProduct_interchange
    (h : IsInterchange τ τ' (fun j => strictGrids.map (x := x) (𝟙 ⦋2⦌) (δ (j : Fin 3)))
      fun i => strictGrids.map (δ (i : Fin 3)) (𝟙 ⦋2⦌)) :
    IsInterchange (rowProduct hR τ b) (columnProduct hR τ' b) labelledPairs.part
      fun i => ColumnSystem.restrict (a := ⦋2⦌) (δ (i : Fin 3)) :=
  h.spanProduct hR.rlp hR.rlp hR.rlp_pairs hR.rlp_pairs _ _ _ _ _ _ _ _ _ _ _ _
    (G := filledPairs.part) (G' := fun i => ColumnSystem.restrict (δ i))
    (fun j => match j with
      | 0 => left_comp_toLabelledWells
      | 1 => both_comp_toLabelledWells
      | 2 => right_comp_toLabelledWells)
    (fun i => restrict_comp_toLabelledPairs (δ i))
    (fun j => match j with
      | 0 => filledPairs.grid_left.symm
      | 1 => filledPairs.grid_both.symm
      | 2 => filledPairs.grid_right.symm)
    (fun i => filledPairs.restrict_comp_grid (δ i))
    (filledPairs.restrict_comp_left _) (filledPairs.restrict_comp_both _)
    (filledPairs.restrict_comp_right _) (filledPairs.restrict_comp_left _)
    (filledPairs.restrict_comp_both _) (filledPairs.restrict_comp_right _)
    (filledPairs.restrict_comp_left _) (filledPairs.restrict_comp_both _)
    (filledPairs.restrict_comp_right _)

end Sheets

end AdditionalLemmas.CircleCore

end
