/-
Products of two sheets in a row and beside each other.
-/
import Canon.Lemmas.CircleCore.Interchange
import Canon.Lemmas.CircleCore.States.Interchanges
import Canon.Lemmas.CircleCore.States.SheetUnits

/-!
# Two families of wells in a row and beside each other

Let a sheet over two families of wells have two columns, such that two of the four fields are empty.
If the first family is in the last column and on the left side, the products along the row and along
the columns agree; if it is in the last column and on the right side, they differ by the braiding.

## Main results

* `AdditionalLemmas.CircleCore.IsRightUnit.comp_productAt`,
  `AdditionalLemmas.CircleCore.IsLeftUnit.comp_productAt`: the product with an empty field, from a path
  to a degenerate cell.
* `AdditionalLemmas.CircleCore.whiskerLeft_comp_columnProduct`: the product of a family of wells with
  none on its right side.
* `AdditionalLemmas.CircleCore.IsInterchange.tensorHom_comp_eq`,
  `AdditionalLemmas.CircleCore.IsInterchange.tensorHom_comp_eq_braiding`: the two laws.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SimplexCategory (δ σ)

noncomputable section

namespace AdditionalLemmas.CircleCore

section Paths

variable {B : Type*} [Category* B] [MonoidalCategory B] {Y Y₂ : NUpleSimplicialSpace.{0} 1}
  {V : hoCat Y ⥤ B} {f₀ f₁ f₂ : Y₂ ⟶ Y}
  {τ : (hoCat.map f₀ ⋙ V).prod' (hoCat.map f₂ ⋙ V) ⋙ tensor B ≅ hoCat.map f₁ ⋙ V} {s : Y ⟶ Y₂}
  {o : Y.Obj} {u : 𝟙_ B ⟶ V.obj (hoCat.mk o)} {γ : Δ[1] ⟶ Y₂.obj (op (zeroIndex 1))}
  {γ₁ γ₂ γ₃ : Δ[1] ⟶ Y.obj (op (zeroIndex 1))} {L : Y₂.Obj} {T l₁ l₂ l : Y.Obj}

/-- A product with an empty second factor, from a path to a degenerate cell. -/
theorem IsRightUnit.comp_productAt (h : IsRightUnit τ s u)
    (hL : intervalVertex 0 ≫ γ = SSet.const L)
    (hL' : intervalVertex 1 ≫ γ = SSet.const (objMap s T))
    (g₁ : γ ≫ f₀.app _ = γ₁) (g₂ : γ ≫ f₂.app _ = SSet.const o) (g₃ : γ ≫ f₁.app _ = γ₃)
    {k₁ : objMap f₀ L = l₁} {k₂ : objMap f₂ L = o} {k : objMap f₁ L = l}
    (h₀ : objMap f₀ (objMap s T) = T) (h₂ : objMap f₂ (objMap s T) = o)
    (h₁ : objMap f₁ (objMap s T) = T) {e₁ : intervalVertex 0 ≫ γ₁ = SSet.const l₁}
    {e₁' : intervalVertex 1 ≫ γ₁ = SSet.const T} {e : intervalVertex 0 ≫ γ₃ = SSet.const l}
    {e' : intervalVertex 1 ≫ γ₃ = SSet.const T} {A : B} {i₁ : A ⟶ V.obj (hoCat.mk l₁)}
    {i : A ⟶ V.obj (hoCat.mk l)}
    (hi : i₁ ≫ V.map (pathHom γ₁ e₁ e₁') = i ≫ V.map (pathHom γ₃ e e')) :
    i₁ ≫ (ρ_ _).inv ≫ _ ◁ u ≫ (productAt τ L k₁ k₂ k).hom = i := by
  have H := productAt_pathHom τ g₁ g₂ g₃ hL hL' k₁ h₀ k₂ h₂ k h₁ e₁ e₁' (SSet.comp_const _ _)
    (SSet.comp_const _ _) e e'
  rw [pathHom_const, V.map_id, tensorHom_id] at H
  have := isIso_pathHom γ₃ e e'
  rw [← cancel_mono (V.map (pathHom γ₃ e e')), ← hi]
  simp only [Category.assoc]
  rw [← H, whisker_exchange_assoc, h T _ rfl h₀ h₂ h₁, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- A product with an empty first factor, from a path to a degenerate cell. -/
theorem IsLeftUnit.comp_productAt (h : IsLeftUnit τ s u)
    (hL : intervalVertex 0 ≫ γ = SSet.const L)
    (hL' : intervalVertex 1 ≫ γ = SSet.const (objMap s T))
    (g₁ : γ ≫ f₀.app _ = SSet.const o) (g₂ : γ ≫ f₂.app _ = γ₂) (g₃ : γ ≫ f₁.app _ = γ₃)
    {k₁ : objMap f₀ L = o} {k₂ : objMap f₂ L = l₂} {k : objMap f₁ L = l}
    (h₀ : objMap f₀ (objMap s T) = o) (h₂ : objMap f₂ (objMap s T) = T)
    (h₁ : objMap f₁ (objMap s T) = T) {e₂ : intervalVertex 0 ≫ γ₂ = SSet.const l₂}
    {e₂' : intervalVertex 1 ≫ γ₂ = SSet.const T} {e : intervalVertex 0 ≫ γ₃ = SSet.const l}
    {e' : intervalVertex 1 ≫ γ₃ = SSet.const T} {A : B} {i₂ : A ⟶ V.obj (hoCat.mk l₂)}
    {i : A ⟶ V.obj (hoCat.mk l)}
    (hi : i₂ ≫ V.map (pathHom γ₂ e₂ e₂') = i ≫ V.map (pathHom γ₃ e e')) :
    i₂ ≫ (λ_ _).inv ≫ u ▷ _ ≫ (productAt τ L k₁ k₂ k).hom = i := by
  have H := productAt_pathHom τ g₁ g₂ g₃ hL hL' k₁ h₀ k₂ h₂ k h₁ (SSet.comp_const _ _)
    (SSet.comp_const _ _) e₂ e₂' e e'
  rw [pathHom_const, V.map_id, id_tensorHom] at H
  have := isIso_pathHom γ₃ e e'
  rw [← cancel_mono (V.map (pathHom γ₃ e e')), ← hi]
  simp only [Category.assoc]
  rw [← H, ← whisker_exchange_assoc, h T _ rfl h₀ h₂ h₁, leftUnitor_naturality,
    Iso.inv_hom_id_assoc]

end Paths

section Levels

/-- A right unit, compared with another one. -/
theorem whiskerLeft_comp_eq_of_square {B : Type*} [Category* B] [MonoidalCategory B]
    {X Y o o' : B} {f : X ≅ Y} {g : o ≅ o'} {m : X ⊗ o ≅ X} {m' : Y ⊗ o' ≅ Y} {u : 𝟙_ B ≅ o}
    {u' : 𝟙_ B ≅ o'} (h : ((f ⊗ᵢ g) ≪≫ m').hom = (m ≪≫ f).hom) (hu : (u ≪≫ g).hom = u'.hom)
    (h' : Y ◁ u'.hom ≫ m'.hom = (ρ_ Y).hom) : X ◁ u.hom ≫ m.hom = (ρ_ X).hom := by
  simp only [Iso.trans_hom, tensorIso_hom] at h hu
  rw [← cancel_mono f.hom, Category.assoc, ← h, MonoidalCategory.tensorHom_def', Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hu, whisker_exchange_assoc, h',
    rightUnitor_naturality]

variable {B : Type*} [Category* B] [MonoidalCategory B]
  {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hR : IsStrictTarget R) {x : (R.obj (1 : ℕ)).Obj}
  {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  {u : 𝟙_ B ≅ F.obj (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋1⦌))}
  {τ : (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (0 : Fin 3))) ⋙ F).prod'
    (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (2 : Fin 3))) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (1 : Fin 3))) ⋙ F} {b : ℕ}

/-- The product of a family of wells with none on its right side, at a sheet in which a level is
forgotten. -/
theorem whiskerLeft_comp_columnProduct (h : IsRightUnit τ (strictGrids.map (𝟙 _) (σ 0)) u.hom)
    (i : Fin (b + 2)) {M : ((labelledWells (b + 1)).space x ⦋1⦌).Obj}
    {P : ((labelledPairs b).space x ⦋1⦌).Obj}
    (hP : objMap (labelledPairs.face i) (objMap labelledPairs.ofLeft M) = P)
    {l : ((labelledWells b).space x ⦋1⦌).Obj} (k₁ : objMap labelledPairs.left P = l)
    (k₂ : objMap labelledPairs.right P = labelledWells.plainObj x ⦋1⦌ b)
    (k : objMap labelledPairs.both P = l) :
    _ ◁ (sheetUnit hR u b).hom ≫ (productAt (columnProduct hR τ b) P k₁ k₂ k).hom = (ρ_ _).hom := by
  have m₀ : objMap labelledPairs.left (objMap labelledPairs.ofLeft M) = M :=
    congrArg (fun t => objMap t M) labelledPairs.ofLeft_comp_left
  have m₁ : objMap labelledPairs.both (objMap labelledPairs.ofLeft M) = M :=
    congrArg (fun t => objMap t M) labelledPairs.ofLeft_comp_both
  have m₂ : objMap labelledPairs.right (objMap labelledPairs.ofLeft M) =
      labelledWells.plainObj x ⦋1⦌ (b + 1) :=
    (congrArg (fun t => objMap t M) (labelledPairs.ofLeft_comp_right (hR₀ := hR.point))).trans
      (labelledWells.objMap_plain M)
  have m : objMap (labelledWells.face i) M = l := by
    rw [← k₁, ← hP]
    exact ((objMap_objMap_eq (labelledPairs.face_comp_left i) (objMap labelledPairs.ofLeft M)).trans
      (congrArg (objMap (labelledWells.face i)) m₀)).symm
  have H := congrArg Iso.hom (columnProduct_face hR τ i hP k₁ k₂ k m₀ m₂ m₁ m
    (labelledWells.face_plainObj i) m)
  have H' := congrArg Iso.hom (sheetUnit_comp_faceIso hR u (b := b) i)
  have e := isRightUnit_columnProduct hR h M _ rfl m₀ m₂ m₁
  exact whiskerLeft_comp_eq_of_square H H' e

end Levels

section Laws

variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  {Q Q₂ Q₂' Q₃ : NUpleSimplicialSpace.{0} 1} {d₀ d₁ d₂ : Q₂ ⟶ Q} {d₀' d₁' d₂' : Q₂' ⟶ Q}
  {F : hoCat Q ⥤ B}
  {τ : (hoCat.map d₀ ⋙ F).prod' (hoCat.map d₂ ⋙ F) ⋙ tensor B ≅ hoCat.map d₁ ⋙ F}
  {τ' : (hoCat.map d₀' ⋙ F).prod' (hoCat.map d₂' ⋙ F) ⋙ tensor B ≅ hoCat.map d₁' ⋙ F}
  {e : Fin 3 → (Q₃ ⟶ Q₂)} {e' : Fin 3 → (Q₃ ⟶ Q₂')} (h : IsInterchange τ τ' e e') {T : Q₃.Obj}
  {t₀ t₁ t₂ : Q₂.Obj} {t₀' t₁' t₂' : Q₂'.Obj} (h₀ : objMap (e 0) T = t₀) (h₁ : objMap (e 1) T = t₁)
  (h₂ : objMap (e 2) T = t₂) (h₀' : objMap (e' 0) T = t₀') (h₁' : objMap (e' 1) T = t₁')
  (h₂' : objMap (e' 2) T = t₂') {a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : Q.Obj}
  {r₀₀ : objMap d₀ t₀ = a₀₀} {r₁₀ : objMap d₁ t₀ = a₁₀} {r₂₀ : objMap d₂ t₀ = a₂₀}
  {r₀₁ : objMap d₀ t₁ = a₀₁} {r₁₁ : objMap d₁ t₁ = a₁₁} {r₂₁ : objMap d₂ t₁ = a₂₁}
  {r₀₂ : objMap d₀ t₂ = a₀₂} {r₁₂ : objMap d₁ t₂ = a₁₂} {r₂₂ : objMap d₂ t₂ = a₂₂}
  {c₀₀ : objMap d₀' t₀' = a₀₀} {c₀₁ : objMap d₁' t₀' = a₀₁} {c₀₂ : objMap d₂' t₀' = a₀₂}
  {c₁₀ : objMap d₀' t₁' = a₁₀} {c₁₁ : objMap d₁' t₁' = a₁₁} {c₁₂ : objMap d₂' t₁' = a₁₂}
  {c₂₀ : objMap d₀' t₂' = a₂₀} {c₂₁ : objMap d₁' t₂' = a₂₁} {c₂₂ : objMap d₂' t₂' = a₂₂}

include h h₀ h₁ h₂ h₀' h₁' h₂'

/-- The interchange of two products at four factors. -/
theorem IsInterchange.tensorμ_comp :
    tensorμ _ _ _ _ ≫ ((productAt τ t₀ r₀₀ r₂₀ r₁₀).hom ⊗ₘ (productAt τ t₂ r₀₂ r₂₂ r₁₂).hom) ≫
        (productAt τ' t₁' c₁₀ c₁₂ c₁₁).hom =
      ((productAt τ' t₀' c₀₀ c₀₂ c₀₁).hom ⊗ₘ (productAt τ' t₂' c₂₀ c₂₂ c₂₁).hom) ≫
        (productAt τ t₁ r₀₁ r₂₁ r₁₁).hom := by
  refine h T ![t₀, t₁, t₂] (fun i => ?_) ![t₀', t₁', t₂'] (fun i => ?_)
    (a := ![![a₀₀, a₀₁, a₀₂], ![a₁₀, a₁₁, a₁₂], ![a₂₀, a₂₁, a₂₂]]) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · fin_cases i
    exacts [h₀, h₁, h₂]
  · fin_cases i
    exacts [h₀', h₁', h₂']
  · fin_cases i
    exacts [r₀₀, r₀₁, r₀₂]
  · fin_cases i
    exacts [r₁₀, r₁₁, r₁₂]
  · fin_cases i
    exacts [r₂₀, r₂₁, r₂₂]
  · fin_cases i
    exacts [c₀₀, c₁₀, c₂₀]
  · fin_cases i
    exacts [c₀₁, c₁₁, c₂₁]
  · fin_cases i
    exacts [c₀₂, c₁₂, c₂₂]

variable {A C : B} {k₀₁ : A ⟶ F.obj (hoCat.mk a₀₁)} {k₂₁ : C ⟶ F.obj (hoCat.mk a₂₁)}

/-- **Two families in the last column on the left and in the first one on the right**: the products
along rows and along columns agree. -/
theorem IsInterchange.tensorHom_comp_eq {i : A ⟶ F.obj (hoCat.mk a₀₀)}
    {j : C ⟶ F.obj (hoCat.mk a₂₂)} {k₁₀ : A ⟶ F.obj (hoCat.mk a₁₀)}
    {k₁₂ : C ⟶ F.obj (hoCat.mk a₁₂)} {u : 𝟙_ B ⟶ F.obj (hoCat.mk a₀₂)}
    {v : 𝟙_ B ⟶ F.obj (hoCat.mk a₂₀)}
    (e₀₁ : i ≫ (ρ_ _).inv ≫ _ ◁ u ≫ (productAt τ' t₀' c₀₀ c₀₂ c₀₁).hom = k₀₁)
    (e₂₁ : j ≫ (λ_ _).inv ≫ v ▷ _ ≫ (productAt τ' t₂' c₂₀ c₂₂ c₂₁).hom = k₂₁)
    (e₁₀ : i ≫ (ρ_ _).inv ≫ _ ◁ v ≫ (productAt τ t₀ r₀₀ r₂₀ r₁₀).hom = k₁₀)
    (e₁₂ : j ≫ (λ_ _).inv ≫ u ▷ _ ≫ (productAt τ t₂ r₀₂ r₂₂ r₁₂).hom = k₁₂) :
    (k₀₁ ⊗ₘ k₂₁) ≫ (productAt τ t₁ r₀₁ r₂₁ r₁₁).hom =
      (k₁₀ ⊗ₘ k₁₂) ≫ (productAt τ' t₁' c₁₀ c₁₂ c₁₁).hom :=
  tensorHom_comp_eq_of_interchange (h.tensorμ_comp h₀ h₁ h₂ h₀' h₁' h₂') e₀₁ e₂₁ e₁₀ e₁₂

/-- **Two families in the last column on the right and in the first one on the left**: the products
along rows and along columns differ by the braiding. -/
theorem IsInterchange.tensorHom_comp_eq_braiding {i : A ⟶ F.obj (hoCat.mk a₀₂)}
    {j : C ⟶ F.obj (hoCat.mk a₂₀)} {k₁₂ : A ⟶ F.obj (hoCat.mk a₁₂)}
    {k₁₀ : C ⟶ F.obj (hoCat.mk a₁₀)} {u : 𝟙_ B ⟶ F.obj (hoCat.mk a₀₀)}
    {v : 𝟙_ B ⟶ F.obj (hoCat.mk a₂₂)}
    (e₀₁ : i ≫ (λ_ _).inv ≫ u ▷ _ ≫ (productAt τ' t₀' c₀₀ c₀₂ c₀₁).hom = k₀₁)
    (e₂₁ : j ≫ (ρ_ _).inv ≫ _ ◁ v ≫ (productAt τ' t₂' c₂₀ c₂₂ c₂₁).hom = k₂₁)
    (e₁₂ : i ≫ (ρ_ _).inv ≫ _ ◁ v ≫ (productAt τ t₂ r₀₂ r₂₂ r₁₂).hom = k₁₂)
    (e₁₀ : j ≫ (λ_ _).inv ≫ u ▷ _ ≫ (productAt τ t₀ r₀₀ r₂₀ r₁₀).hom = k₁₀) :
    (k₀₁ ⊗ₘ k₂₁) ≫ (productAt τ t₁ r₀₁ r₂₁ r₁₁).hom =
      (β_ A C).hom ≫ (k₁₀ ⊗ₘ k₁₂) ≫ (productAt τ' t₁' c₁₀ c₁₂ c₁₁).hom :=
  tensorHom_comp_eq_braiding_comp (h.tensorμ_comp h₀ h₁ h₂ h₀' h₁' h₂') e₀₁ e₂₁ e₁₂ e₁₀

end Laws

end AdditionalLemmas.CircleCore

end
