/-
Units of the products of strict double loops.
-/
import Canon.Lemmas.CircleCore.StrictGridsPush
import Canon.Lemmas.CircleCore.StrictProducts
import Canon.Lemmas.FurtherNotions.LoopUnits.Interchange

/-!
# Units of the products of strict double loops

An associative product that has an invertible value at constant cells has a unit there: the value of
the constant cell. By interchange it is the same one for the products along both directions.

## Main definitions and results

* `AdditionalLemmas.CircleCore.IsRightUnit`, `AdditionalLemmas.CircleCore.IsLeftUnit`: units at degenerate
  cells.
* `AdditionalLemmas.CircleCore.strictGrids.unit`: the constant strict grid.
* `AdditionalLemmas.CircleCore.exists_loopUnit`: its value is the unit of both products of strict double
  loops.
-/

universe u v w

open CategoryTheory Simplicial MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion SimplexCategory

noncomputable section

namespace AdditionalLemmas.CircleCore

section Algebra

variable {B : Type w} [Category.{v} B] [MonoidalCategory B] {a e : B}

/-- An object with a product that is isomorphic to the unit has a left unit. -/
theorem exists_whiskerRight_comp_eq (i : 𝟙_ B ≅ e) (k : e ⊗ e ≅ e) :
    ∃ u : 𝟙_ B ≅ e, u.hom ▷ e ≫ k.hom = (λ_ e).hom := by
  refine ⟨i ≪≫ k.symm ≪≫ whiskerLeftIso e i.symm ≪≫ ρ_ e, ?_⟩
  rw [← cancel_epi (𝟙_ B ◁ i.hom), leftUnitor_naturality, whisker_exchange_assoc]
  have h : (i ≪≫ k.symm ≪≫ whiskerLeftIso e i.symm ≪≫ ρ_ e).hom ▷ 𝟙_ B =
      (ρ_ (𝟙_ B)).hom ≫ i.hom ≫ k.inv ≫ e ◁ i.inv := by
    rw [← cancel_mono (ρ_ e).hom, rightUnitor_naturality]
    simp
  rw [h, unitors_equal]
  simp [← whiskerLeft_comp_assoc]

/-- Morphisms agree if they do so beside an object that is isomorphic to the unit. -/
theorem eq_of_whiskerRight_eq (u : 𝟙_ B ≅ e) {b : B} {f g : a ⟶ b} (h : f ▷ e = g ▷ e) :
    f = g := by
  rw [← whiskerRight_iff, ← cancel_mono (b ◁ u.hom), ← whisker_exchange, ← whisker_exchange, h]

theorem eq_of_whiskerLeft_eq (u : 𝟙_ B ≅ e) {b : B} {f g : a ⟶ b} (h : e ◁ f = e ◁ g) :
    f = g := by
  rw [← whiskerLeft_iff, ← cancel_mono (u.hom ▷ b), whisker_exchange, whisker_exchange, h]

/-- A product of two units is a unit, if it multiplies them to one. -/
theorem whiskerRight_comp_eq_of_tensorHom (u : 𝟙_ B ≅ e) {k : e ⊗ e ⟶ e}
    (h : (u.hom ⊗ₘ u.hom) ≫ k = (λ_ (𝟙_ B)).hom ≫ u.hom) : u.hom ▷ e ≫ k = (λ_ e).hom := by
  rwa [tensorHom_def', Category.assoc, ← leftUnitor_naturality, cancel_epi] at h

variable (u : 𝟙_ B ≅ e) {k : e ⊗ e ⟶ e} (hk : u.hom ▷ e ≫ k = (λ_ e).hom)

include hk

/-- A left unit of an object is a right unit. -/
theorem whiskerLeft_comp_eq : e ◁ u.hom ≫ k = (ρ_ e).hom := by
  rw [← cancel_epi (u.hom ▷ 𝟙_ B), ← whisker_exchange_assoc, hk, leftUnitor_naturality,
    unitors_equal, rightUnitor_naturality]

/-- An associative action from the right preserves the unit. -/
theorem whiskerLeft_comp_eq_of_assoc (p : a ⊗ e ≅ a)
    (h : (α_ a e e).hom ≫ a ◁ k ≫ p.hom = p.hom ▷ e ≫ p.hom) :
    a ◁ u.hom ≫ p.hom = (ρ_ a).hom := by
  refine eq_of_whiskerRight_eq u ?_
  rw [← Category.assoc, cancel_mono] at h
  rw [comp_whiskerRight, ← h, ← triangle, ← hk]
  simp

/-- An associative action from the left preserves the unit. -/
theorem whiskerRight_comp_eq_of_assoc (p : e ⊗ a ≅ a)
    (h : (α_ e e a).hom ≫ e ◁ p.hom ≫ p.hom = k ▷ a ≫ p.hom) :
    u.hom ▷ a ≫ p.hom = (λ_ a).hom := by
  refine eq_of_whiskerLeft_eq u ?_
  rw [← Category.assoc, cancel_mono] at h
  rw [← cancel_epi (α_ e (𝟙_ B) a).hom, triangle, ← whiskerLeft_comp_eq u hk, comp_whiskerRight,
    ← h]
  simp

end Algebra

section Named

variable {B : Type w} [Category.{v} B] [MonoidalCategory B] {m : ℕ}
  {Q Q₂ Q₃ : NUpleSimplicialSpace.{u} (m + 1)} {d₀ d₁ d₂ : Q₂ ⟶ Q} {F : hoCat Q ⥤ B}
  (τ : (hoCat.map d₀ ⋙ F).prod' (hoCat.map d₂ ⋙ F) ⋙ tensor B ≅ hoCat.map d₁ ⋙ F)
  (s : Q ⟶ Q₂) {o : Q.Obj} (u : 𝟙_ B ⟶ F.obj (hoCat.mk o))

/-- The value of `o` is a right unit of a product, at the cells that `s` gives. -/
def IsRightUnit : Prop :=
  ∀ (T : Q.Obj) (t : Q₂.Obj) (_ : objMap s T = t) (h₀ : objMap d₀ t = T) (h₂ : objMap d₂ t = o)
    (h₁ : objMap d₁ t = T), _ ◁ u ≫ (productAt τ t h₀ h₂ h₁).hom = (ρ_ _).hom

/-- The value of `o` is a left unit of a product, at the cells that `s` gives. -/
def IsLeftUnit : Prop :=
  ∀ (T : Q.Obj) (t : Q₂.Obj) (_ : objMap s T = t) (h₀ : objMap d₀ t = o) (h₂ : objMap d₂ t = T)
    (h₁ : objMap d₁ t = T), u ▷ _ ≫ (productAt τ t h₀ h₂ h₁).hom = (λ_ _).hom

variable {τ} {s} {e : Fin 4 → (Q₃ ⟶ Q₂)} (hτ : IsAssociative τ e) (u : 𝟙_ B ≅ F.obj (hoCat.mk o))
  {k : Q₂.Obj} (k₀ : objMap d₀ k = o) (k₂ : objMap d₂ k = o) (k₁ : objMap d₁ k = o)
  (hu : u.hom ▷ _ ≫ (productAt τ k k₀ k₂ k₁).hom = (λ_ _).hom) {r : Q ⟶ Q₃}

include hτ hu

/-- A unit at a constant cell is a right unit of an associative product. -/
theorem IsAssociative.isRightUnit (h : ∀ T, objMap (e 0) (objMap r T) = objMap s T)
    (h' : ∀ T, objMap (e 1) (objMap r T) = objMap s T)
    (h'' : ∀ T, objMap (e 2) (objMap r T) = objMap s T) (hk : ∀ T, objMap (e 3) (objMap r T) = k) :
    IsRightUnit τ s u.hom := by
  rintro T _ rfl h₀ h₂ h₁
  refine whiskerLeft_comp_eq_of_assoc u hu _ (hτ (objMap r T)
    ![objMap s T, objMap s T, objMap s T, k] (fun i => ?_) h₀ h₂ h₁ h₀ h₂ h₁ h₀ h₂ h₁ k₀ k₂ k₁)
  fin_cases i
  exacts [h T, h' T, h'' T, hk T]

/-- A unit at a constant cell is a left unit of an associative product. -/
theorem IsAssociative.isLeftUnit (hk : ∀ T, objMap (e 0) (objMap r T) = k)
    (h : ∀ T, objMap (e 1) (objMap r T) = objMap s T)
    (h' : ∀ T, objMap (e 2) (objMap r T) = objMap s T)
    (h'' : ∀ T, objMap (e 3) (objMap r T) = objMap s T) : IsLeftUnit τ s u.hom := by
  rintro T _ rfl h₀ h₂ h₁
  refine whiskerRight_comp_eq_of_assoc u hu _ (hτ (objMap r T)
    ![k, objMap s T, objMap s T, objMap s T] (fun i => ?_) k₀ k₂ k₁ h₀ h₂ h₁ h₀ h₂ h₁ h₀ h₂ h₁)
  fin_cases i
  exacts [hk T, h T, h' T, h'' T]

end Named

section Grids

variable {n : ℕ}

/-- The only strict chain of length zero is the constant one. -/
instance {Y : NUpleSimplicialSpace.{u} (n + 1)} (y : Y.Obj) (M l) :
    Subsingleton (((strictChains y ⦋0⦌).obj M).obj l) :=
  ⟨fun p q => Subtype.ext (by
    have h (p : ((strictChains y ⦋0⦌).obj M).obj l) := p.2 0
    have e : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ :=
      congrArg Quiver.Hom.op (SimplexCategory.isTerminalZero.hom_ext _ _)
    simp only [e, CategoryTheory.Functor.map_id] at h
    exact (h p).trans (h q).symm)⟩

variable {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}

namespace strictGrids

variable (x) in
/-- The constant strict grid. -/
def unit (a b : SimplexCategory) : (strictGrids x a b).Obj :=
  strictIdentities (strictIdentities x a) b

/-- Structure maps preserve the constant strict grids. -/
theorem objMap_map_unit {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) :
    objMap (strictGrids.map φ ψ) (unit x a b) = unit x a' b' :=
  (congrArg (objMap (strictChains.map ψ)) (objMap_push_strictIdentities _ _ b)).trans
    (objMap_strictChains_map _ ψ)

instance (b : SimplexCategory) : Subsingleton (strictGrids x ⦋0⦌ b).Obj :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim (α := ((strictChains x ⦋0⦌).obj _).obj _) _ _)⟩

/-- A strict grid restricted to one line of the first direction is constant. -/
theorem objMap_map_of_left {a a' b b' : SimplexCategory} {φ : a' ⟶ a} {φ' : a' ⟶ ⦋0⦌} {v : ⦋0⦌ ⟶ a}
    (h : φ' ≫ v = φ) (ψ : b' ⟶ b) (T : (strictGrids x a b).Obj) :
    objMap (strictGrids.map φ ψ) T = unit x a' b' := by
  rw [← objMap_map_map h (Category.comp_id ψ) T,
    Subsingleton.elim (objMap (strictGrids.map v (𝟙 b)) T) (unit x ⦋0⦌ b), objMap_map_unit]

/-- A strict grid restricted to one line of the second direction is constant. -/
theorem objMap_map_of_right {a a' b b' : SimplexCategory} {ψ : b' ⟶ b} {ψ' : b' ⟶ ⦋0⦌} {v : ⦋0⦌ ⟶ b}
    (h : ψ' ≫ v = ψ) (φ : a' ⟶ a) (T : (strictGrids x a b).Obj) :
    objMap (strictGrids.map φ ψ) T = unit x a' b' := by
  rw [← objMap_map_map (Category.comp_id φ) h T,
    Subsingleton.elim (α := ((strictChains (strictIdentities x a) ⦋0⦌).obj _).obj _)
      (objMap (strictGrids.map (𝟙 a) v) T) (unit x a ⦋0⦌), objMap_map_unit]

end strictGrids

variable {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  (c : LoopComparisons X x B)

/-- **The value of the constant strict double loop is the unit** of both products. -/
theorem exists_loopUnit : ∃ u : 𝟙_ B ≅ (loopValue c).obj (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋1⦌)),
    (IsRightUnit (alongProduct c) (strictGrids.map (σ 0) (𝟙 _)) u.hom ∧
      IsLeftUnit (alongProduct c) (strictGrids.map (σ 1) (𝟙 _)) u.hom) ∧
    IsRightUnit (acrossProduct c) (strictGrids.map (𝟙 _) (σ 0)) u.hom ∧
      IsLeftUnit (acrossProduct c) (strictGrids.map (𝟙 _) (σ 1)) u.hom := by
  have h₁ (i : Fin 3) := strictGrids.objMap_map_unit (x := x) (δ i) (𝟙 ⦋1⦌)
  have h₂ (i : Fin 3) := strictGrids.objMap_map_unit (x := x) (𝟙 ⦋1⦌) (δ i)
  let i : 𝟙_ B ≅ (loopValue c).obj (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋1⦌)) :=
    c.unitIso.app ((hoCat.map (toGrids ⦋1⦌ ⦋0⦌ ≫ gridColumn X x (𝟙 ⦋1⦌))).obj
      (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋0⦌))) ≪≫ eqToIso (by
        rw [← strictGrids.objMap_map_unit (b := ⦋0⦌) (𝟙 ⦋1⦌) (σ 0)]
        exact (obj_eq_of_eq_comp (map_comp_toLoops' c.realize (𝟙 ⦋1⦌) (σ (0 : Fin 1)))
          (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋0⦌))).symm)
  obtain ⟨u, hu⟩ := exists_whiskerRight_comp_eq i (productAt (alongProduct c)
    (strictGrids.unit x ⦋2⦌ ⦋1⦌) (h₁ 0) (h₁ 2) (h₁ 1))
  have hu' := whiskerRight_comp_eq_of_tensorHom u (FurtherNotions.LoopUnits.tensorHom_comp_eq_of_rows
    u u u hu.symm hu.symm hu.symm _ (product_interchange c (strictGrids.unit x ⦋2⦌ ⦋2⦌)
      (fun _ => strictGrids.unit x ⦋2⦌ ⦋1⦌) (fun _ => strictGrids.objMap_map_unit _ _)
      (fun _ => strictGrids.unit x ⦋1⦌ ⦋2⦌) (fun _ => strictGrids.objMap_map_unit _ _)
      (a := fun _ _ => strictGrids.unit x ⦋1⦌ ⦋1⦌) (fun _ => h₁ 0) (fun _ => h₁ 1) (fun _ => h₁ 2)
      (fun _ => h₂ 0) (fun _ => h₂ 1) (fun _ => h₂ 2)).symm)
  have e₀ : δ (0 : Fin 4) ≫ σ (0 : Fin 3) ≫ σ (0 : Fin 2) = σ (0 : Fin 2) ∧
      δ (1 : Fin 4) ≫ σ (0 : Fin 3) ≫ σ (0 : Fin 2) = σ (0 : Fin 2) ∧
      δ (2 : Fin 4) ≫ σ (0 : Fin 3) ≫ σ (0 : Fin 2) = σ (0 : Fin 2) ∧
      SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 =
        δ (3 : Fin 4) ≫ σ (0 : Fin 3) ≫ σ (0 : Fin 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> rfl
  have e₁ : SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 =
        δ (0 : Fin 4) ≫ σ (1 : Fin 3) ≫ σ (1 : Fin 2) ∧
      δ (1 : Fin 4) ≫ σ (1 : Fin 3) ≫ σ (1 : Fin 2) = σ (1 : Fin 2) ∧
      δ (2 : Fin 4) ≫ σ (1 : Fin 3) ≫ σ (1 : Fin 2) = σ (1 : Fin 2) ∧
      δ (3 : Fin 4) ≫ σ (1 : Fin 3) ≫ σ (1 : Fin 2) = σ (1 : Fin 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> rfl
  refine ⟨u, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (alongProduct_assoc c).isRightUnit u _ _ _ hu
      (r := strictGrids.map (σ (0 : Fin 3) ≫ σ (0 : Fin 2)) (𝟙 _))
      (strictGrids.objMap_map_map e₀.1 (Category.comp_id _))
      (strictGrids.objMap_map_map e₀.2.1 (Category.comp_id _))
      (strictGrids.objMap_map_map e₀.2.2.1 (Category.comp_id _)) fun T =>
        (strictGrids.objMap_map_map rfl rfl T).trans
          (strictGrids.objMap_map_of_left e₀.2.2.2 _ T)
  · exact (alongProduct_assoc c).isLeftUnit u _ _ _ hu
      (r := strictGrids.map (σ (1 : Fin 3) ≫ σ (1 : Fin 2)) (𝟙 _))
      (fun T => (strictGrids.objMap_map_map rfl rfl T).trans
        (strictGrids.objMap_map_of_left e₁.1 _ T))
      (strictGrids.objMap_map_map e₁.2.1 (Category.comp_id _))
      (strictGrids.objMap_map_map e₁.2.2.1 (Category.comp_id _))
      (strictGrids.objMap_map_map e₁.2.2.2 (Category.comp_id _))
  · exact (acrossProduct_assoc c).isRightUnit u _ _ _ hu'
      (r := strictGrids.map (𝟙 _) (σ (0 : Fin 3) ≫ σ (0 : Fin 2)))
      (strictGrids.objMap_map_map (Category.comp_id _) e₀.1)
      (strictGrids.objMap_map_map (Category.comp_id _) e₀.2.1)
      (strictGrids.objMap_map_map (Category.comp_id _) e₀.2.2.1) fun T =>
        (strictGrids.objMap_map_map rfl rfl T).trans
          (strictGrids.objMap_map_of_right e₀.2.2.2 _ T)
  · exact (acrossProduct_assoc c).isLeftUnit u _ _ _ hu'
      (r := strictGrids.map (𝟙 _) (σ (1 : Fin 3) ≫ σ (1 : Fin 2)))
      (fun T => (strictGrids.objMap_map_map rfl rfl T).trans
        (strictGrids.objMap_map_of_right e₁.1 _ T))
      (strictGrids.objMap_map_map (Category.comp_id _) e₁.2.1)
      (strictGrids.objMap_map_map (Category.comp_id _) e₁.2.2.1)
      (strictGrids.objMap_map_map (Category.comp_id _) e₁.2.2.2)

end Grids

end AdditionalLemmas.CircleCore
