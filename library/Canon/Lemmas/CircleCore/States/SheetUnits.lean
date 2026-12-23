/-
Units of the products of sheets.
-/
import Canon.Lemmas.CircleCore.Columns.PlainLabels
import Canon.Lemmas.CircleCore.States.ColumnValue
import Canon.Lemmas.CircleCore.States.RowValue

/-!
# Units of the products of sheets

The value of a sheet without wells is the unit of the products of sheets, along rows and along
columns of wells, if that of the constant strict double loop is so.

## Main definitions and results

* `AdditionalLemmas.CircleCore.IsRightUnit.spanProduct`, `AdditionalLemmas.CircleCore.IsLeftUnit.spanProduct`:
  units of the products of the values of a span.
* `AdditionalLemmas.CircleCore.sheetUnit`: the value of the sheet without wells, with
  `AdditionalLemmas.CircleCore.isRightUnit_rowProduct` and so on.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SimplexCategory (δ σ)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {B : Type*} [Category* B] [MonoidalCategory B]

/-- A right unit is carried over by isomorphisms. -/
theorem whiskerLeft_comp_of_isos {X Y e o : B} (j : X ≅ Y) (i : e ≅ o) {u : 𝟙_ B ⟶ o}
    {m : Y ⊗ o ≅ Y} (h : Y ◁ u ≫ m.hom = (ρ_ Y).hom) :
    X ◁ (u ≫ i.inv) ≫ ((j ⊗ᵢ i) ≪≫ m ≪≫ j.symm).hom = (ρ_ X).hom := by
  have e : X ◁ (u ≫ i.inv) ≫ (j.hom ⊗ₘ i.hom) = j.hom ▷ _ ≫ Y ◁ u := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, ← MonoidalCategory.tensorHom_def]
    simp
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom]
  rw [reassoc_of% e, reassoc_of% h, rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- A left unit is carried over by isomorphisms. -/
theorem whiskerRight_comp_of_isos {X Y e o : B} (j : X ≅ Y) (i : e ≅ o) {u : 𝟙_ B ⟶ o}
    {m : o ⊗ Y ≅ Y} (h : u ▷ Y ≫ m.hom = (λ_ Y).hom) :
    (u ≫ i.inv) ▷ X ≫ ((i ⊗ᵢ j) ≪≫ m ≪≫ j.symm).hom = (λ_ X).hom := by
  have e : (u ≫ i.inv) ▷ X ≫ (i.hom ⊗ₘ j.hom) = 𝟙_ B ◁ j.hom ≫ u ▷ Y := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, ← tensorHom_def']
    simp
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom]
  rw [reassoc_of% e, reassoc_of% h, leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

section Spans

variable {P Y Q P₂ Y₂ Q₂ : NUpleSimplicialSpace.{0} 1} {p : P ⟶ Y} {q : P ⟶ Q} {p₂ : P₂ ⟶ Y₂}
  {q₂ : P₂ ⟶ Q₂} (hp : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p)
  (hp₂ : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p₂) {F : hoCat Q ⥤ B}
  {d₀ d₁ d₂ : Q₂ ⟶ Q}
  {τ : (hoCat.map d₀ ⋙ F).prod' (hoCat.map d₂ ⋙ F) ⋙ tensor B ≅ hoCat.map d₁ ⋙ F}
  {f₀ f₁ f₂ : Y₂ ⟶ Y} {g₀ g₁ g₂ : P₂ ⟶ P} (w₀ : g₀ ≫ p = p₂ ≫ f₀) (w₁ : g₁ ≫ p = p₂ ≫ f₁)
  (w₂ : g₂ ≫ p = p₂ ≫ f₂) (w₀' : g₀ ≫ q = q₂ ≫ d₀) (w₁' : g₁ ≫ q = q₂ ≫ d₁)
  (w₂' : g₂ ≫ q = q₂ ≫ d₂) {s : Q ⟶ Q₂} {o : Q.Obj} {u : 𝟙_ B ⟶ F.obj (hoCat.mk o)} {S : Y ⟶ Y₂}
  {E : P ⟶ P₂} (W : E ≫ p₂ = p ≫ S) (W' : E ≫ q₂ = q ≫ s) {e : P.Obj} {y : Y.Obj}
  (he : objMap p e = y) (he' : objMap q e = o)

include W W'

/-- Right units of the products of the values of a span. -/
theorem IsRightUnit.spanProduct (h : IsRightUnit τ s u) (r₀ : E ≫ g₀ = 𝟙 P) (r₁ : E ≫ g₁ = 𝟙 P)
    (r₂ : ∀ z, objMap g₂ (objMap E z) = e) :
    IsRightUnit (CircleCore.spanProduct hp hp₂ τ w₀ w₁ w₂ w₀' w₁' w₂') S
      (u ≫ (spanIso hp F e he he').inv) := by
  intro T t ht h₀ h₂ h₁
  obtain ⟨t', ht'⟩ := exists_section hp
  have hz : objMap p (objMap t' T) = T := congrArg (fun t => objMap t T) ht'
  generalize objMap t' T = z at hz
  obtain ⟨k₁, k₂, k, e₁, e₂, e₃, H⟩ := productAt_spanProduct hp hp₂ τ w₀ w₁ w₂ w₀' w₁' w₂'
    (objMap E z) ((objMap_objMap_eq W z).trans ((congrArg (objMap S) hz).trans ht))
    (objMap_objMap_eq W' z) (congrArg (fun t => objMap t z) r₀) (r₂ z)
    (congrArg (fun t => objMap t z) r₁) rfl he' rfl h₀ h₂ h₁
  rw [H]
  exact whiskerLeft_comp_of_isos _ _ (h _ _ rfl k₁ k₂ k)

/-- Left units of the products of the values of a span. -/
theorem IsLeftUnit.spanProduct (h : IsLeftUnit τ s u) (r₀ : ∀ z, objMap g₀ (objMap E z) = e)
    (r₁ : E ≫ g₁ = 𝟙 P) (r₂ : E ≫ g₂ = 𝟙 P) :
    IsLeftUnit (CircleCore.spanProduct hp hp₂ τ w₀ w₁ w₂ w₀' w₁' w₂') S
      (u ≫ (spanIso hp F e he he').inv) := by
  intro T t ht h₀ h₂ h₁
  obtain ⟨t', ht'⟩ := exists_section hp
  have hz : objMap p (objMap t' T) = T := congrArg (fun t => objMap t T) ht'
  generalize objMap t' T = z at hz
  obtain ⟨k₁, k₂, k, e₁, e₂, e₃, H⟩ := productAt_spanProduct hp hp₂ τ w₀ w₁ w₂ w₀' w₁' w₂'
    (objMap E z) ((objMap_objMap_eq W z).trans ((congrArg (objMap S) hz).trans ht))
    (objMap_objMap_eq W' z) (r₀ z) (congrArg (fun t => objMap t z) r₂)
    (congrArg (fun t => objMap t z) r₁) he' rfl rfl h₀ h₂ h₁
  rw [H]
  exact whiskerRight_comp_of_isos _ _ (h _ _ rfl k₁ k₂ k)

end Spans

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hR : IsStrictTarget R)
  {x : (R.obj (1 : ℕ)).Obj} {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  (u : 𝟙_ B ≅ F.obj (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋1⦌))) (b : ℕ)

/-- **The value of the sheet without wells** is the unit. -/
def sheetUnit : 𝟙_ B ≅ (sheetValue hR F b).obj (hoCat.mk (labelledWells.plainObj x ⦋1⦌ b)) :=
  u ≪≫ (fillIso hR F (filledWells.plainObj x ⦋1⦌ b) objMap_plainObj long_plainObj).symm

variable {b}

/-- It does not change if a level is forgotten. -/
theorem sheetUnit_comp_faceIso (i : Fin (b + 2)) :
    sheetUnit hR u b ≪≫ faceIso hR F i _ (labelledWells.face_plainObj i) =
      sheetUnit hR u (b + 1) := by
  obtain ⟨h₁, h₂, h⟩ : ∃ h₁ h₂, faceIso hR F i _ (labelledWells.face_plainObj i) =
      fillIso hR F (filledWells.plainObj x ⦋1⦌ b) h₁ h₂ ≪≫
        (fillIso hR F (filledWells.plainObj x ⦋1⦌ (b + 1)) objMap_plainObj long_plainObj).symm := by
    have h := faceIso_eq hR F (labelledWells.face_plainObj i) (filledWells.plainObj x ⦋1⦌ (b + 1))
      objMap_plainObj long_plainObj
    rw [filledWells.face_plainObj i] at h
    exact ⟨_, _, h objMap_plainObj long_plainObj⟩
  rw [h, sheetUnit, sheetUnit]
  simp

/-- Columns that stay as they are. -/
theorem restrict_eq_id {S : ColumnSystem} {a : SimplexCategory} {f : a ⟶ a} (h : f = 𝟙 a) :
    ColumnSystem.restrict f = 𝟙 (S.space x a) := by
  subst h
  refine ColumnSystem.hom_ext fun i => ?_
  rw [ColumnSystem.restrict_proj, Category.id_comp]
  exact (congrArg (_ ≫ ·) ((grids R).map_id _)).trans (Category.comp_id _)

theorem restrict_comp_restrict_eq_id {S : ColumnSystem} {a a' : SimplexCategory} {f : a ⟶ a'}
    {g : a' ⟶ a} (h : f ≫ g = 𝟙 a) :
    ColumnSystem.restrict g ≫ ColumnSystem.restrict f = 𝟙 (S.space x a) :=
  (ColumnSystem.restrict_comp_restrict _ _).trans (restrict_eq_id h)

/-- A column between a line and itself has no wells. -/
theorem objMap_restrict_restrict {a a' a'' : SimplexCategory} {f : a' ⟶ a} {g : a'' ⟶ a'}
    {θ : a'' ⟶ ⦋0⦌} {v : ⦋0⦌ ⟶ a} (h : θ ≫ v = g ≫ f) (z : ((filledWells b).space x a).Obj) :
    objMap (ColumnSystem.restrict g) (objMap (ColumnSystem.restrict f) z) =
      filledWells.plainObj x a'' b :=
  (congrArg (fun t => objMap t z) ((ColumnSystem.restrict_comp_restrict f g).trans
    (filledWells.restrict_eq_plain h))).trans (filledWells.objMap_plain z)

section Rows

variable {u} {τ : (hoCat.map (strictGrids.map (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F).prod'
    (hoCat.map (strictGrids.map (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F}

/-- A first column without wells changes nothing. -/
theorem isRightUnit_rowProduct (h : IsRightUnit τ (strictGrids.map (σ 0) (𝟙 _)) u.hom) :
    IsRightUnit (rowProduct hR τ b) (ColumnSystem.restrict (σ 0)) (sheetUnit hR u b).hom :=
  IsRightUnit.spanProduct hR.rlp hR.rlp _ _ _ _ _ _ (restrict_comp_toLabelledWells (σ 0))
    (restrict_comp_long (σ 0)) objMap_plainObj long_plainObj h
    (restrict_comp_restrict_eq_id (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2))))
    (restrict_comp_restrict_eq_id (SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 2)))) fun z =>
      objMap_restrict_restrict (θ := SimplexCategory.const _ _ 0)
        (v := SimplexCategory.const _ _ 0) (by ext i; fin_cases i <;> rfl) z

/-- A last column without wells changes nothing. -/
theorem isLeftUnit_rowProduct (h : IsLeftUnit τ (strictGrids.map (σ 1) (𝟙 _)) u.hom) :
    IsLeftUnit (rowProduct hR τ b) (ColumnSystem.restrict (σ 1)) (sheetUnit hR u b).hom :=
  IsLeftUnit.spanProduct hR.rlp hR.rlp _ _ _ _ _ _ (restrict_comp_toLabelledWells (σ 1))
    (restrict_comp_long (σ 1)) objMap_plainObj long_plainObj h (fun z =>
      objMap_restrict_restrict (θ := SimplexCategory.const _ _ 0)
        (v := SimplexCategory.const _ _ 1) (by ext i; fin_cases i <;> rfl) z)
    (restrict_comp_restrict_eq_id (SimplexCategory.δ_comp_σ_self (i := (1 : Fin 2))))
    (restrict_comp_restrict_eq_id (SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 2))))

end Rows

section Columns

variable {u} {τ : (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (0 : Fin 3))) ⋙ F).prod'
    (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (2 : Fin 3))) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (1 : Fin 3))) ⋙ F}

/-- No wells on the right side change nothing. -/
theorem isRightUnit_columnProduct (h : IsRightUnit τ (strictGrids.map (𝟙 _) (σ 0)) u.hom) :
    IsRightUnit (columnProduct hR τ b) labelledPairs.ofLeft (sheetUnit hR u b).hom :=
  IsRightUnit.spanProduct hR.rlp hR.rlp_pairs _ _ _ _ _ _ filledPairs.ofLeft_comp_toLabelledPairs
    filledPairs.ofLeft_comp_grid objMap_plainObj long_plainObj h filledPairs.ofLeft_comp_left
    filledPairs.ofLeft_comp_both fun z =>
      (congrArg (fun t => objMap t z) filledPairs.ofLeft_comp_right).trans
        (filledWells.objMap_plain z)

/-- No wells on the left side change nothing. -/
theorem isLeftUnit_columnProduct (h : IsLeftUnit τ (strictGrids.map (𝟙 _) (σ 1)) u.hom) :
    IsLeftUnit (columnProduct hR τ b) (labelledPairs.ofRight hR.point) (sheetUnit hR u b).hom :=
  IsLeftUnit.spanProduct hR.rlp hR.rlp_pairs _ _ _ _ _ _
    (filledPairs.ofRight_comp_toLabelledPairs hR.point) (filledPairs.ofRight_comp_grid hR.point)
    objMap_plainObj long_plainObj h (fun z =>
      (congrArg (fun t => objMap t z) (filledPairs.ofRight_comp_left hR.point)).trans
        (filledWells.objMap_plain z))
    (filledPairs.ofRight_comp_both hR.point) (filledPairs.ofRight_comp_right hR.point)

end Columns

end AdditionalLemmas.CircleCore

end
