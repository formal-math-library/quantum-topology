/-
Rows of tagged colours without their invisible entries.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.EmptyFigure
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.Erasure.Tagged
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Erasing the invisible entries of a row

A bracketed row of tagged signed colours gives a row of signed colours of `C` with the same
bracketing, in which an entry without visible factor is replaced by the empty row.  The places of
the other entries stay and the objects of the two rows are identified, naturally in rebracketings.

## Main definitions

* `FieldTheoryResults.RTDefect.Tagged.eraseRow`: the row without its invisible entries.
* `FieldTheoryResults.RTDefect.Tagged.eraseIso`: the identification of the two objects.

## Main results

* `FieldTheoryResults.RTDefect.Tagged.eraseIso_natural`: it is natural in rebracketings.
* `FieldTheoryResults.RTDefect.Tagged.eraseIso_toUnit`: a row erased completely is identified canonically.
* `FieldTheoryResults.RTDefect.Tagged.obj_eraseRow`: where nothing is erased the objects are equal.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB
open LatticeConjectures.Skein (mapRow mapSigned)

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect.Tagged

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An entry that stays, with the tags forgotten. -/
def visibleEnd (a : Tagged C × Bool) : Option (C × Bool) :=
  if a.1.visible then some (mapSigned forget a) else none

/-- An entry or, if it has no visible factor, the empty row. -/
def eraseLetter : Tagged C × Bool → FreeMonoidalCategory (C × Bool)
  | (⟨X, true, _, _⟩, b) => .of (X, b)
  | (⟨_, false, _, _⟩, _) => .unit

/-- A row without its invisible entries, with the bracketing kept. -/
def eraseRow : FreeMonoidalCategory (Tagged C × Bool) ⥤ FreeMonoidalCategory (C × Bool) :=
  FreeMonoidalCategory.project eraseLetter

/-- The entries that stay. -/
theorem ends_eraseRow : ∀ X : FreeMonoidalCategory (Tagged C × Bool),
    ends (eraseRow.obj X) = (ends X).filterMap visibleEnd
  | .of (⟨_, true, _, _⟩, _) => rfl
  | .of (⟨_, false, _, _⟩, _) => rfl
  | .unit => rfl
  | .tensor X Y => by
    change ends (eraseRow.obj X) ++ ends (eraseRow.obj Y) = _
    rw [ends, List.filterMap_append, ends_eraseRow X, ends_eraseRow Y]

/-- A row is erased completely exactly when no entry has a visible factor. -/
theorem ends_eraseRow_eq_nil {X : FreeMonoidalCategory (Tagged C × Bool)} :
    ends (eraseRow.obj X) = [] ↔ ∀ a ∈ ends X, a.1.visible = false := by
  simp [ends_eraseRow, visibleEnd]

/-- The entries that stay, at their places. -/
theorem zip_eraseRow : ∀ X : FreeMonoidalCategory (Tagged C × Bool),
    (places (eraseRow.obj X)).zip (ends (eraseRow.obj X)) =
      ((places X).zip (ends X)).filterMap fun z => (visibleEnd z.2).map (Prod.mk z.1)
  | .of (⟨_, true, _, _⟩, _) => rfl
  | .of (⟨_, false, _, _⟩, _) => rfl
  | .unit => rfl
  | .tensor X Y => by
    change ((places (eraseRow.obj X)).map _ ++ (places (eraseRow.obj Y)).map _).zip
      (ends (eraseRow.obj X) ++ ends (eraseRow.obj Y)) = _
    rw [List.zip_append (by rw [List.length_map, length_places]), List.zip_map_left,
      List.zip_map_left, zip_eraseRow X, zip_eraseRow Y, places, ends,
      List.zip_append (by rw [List.length_map, length_places]), List.filterMap_append,
      List.zip_map_left, List.zip_map_left, List.filterMap_map, List.filterMap_map,
      List.map_filterMap, List.map_filterMap]
    congr 1 <;> exact congrArg (List.filterMap · _) (funext fun z => by
      cases h : visibleEnd z.2 <;> simp [h])

variable [RightRigidCategory C]

/-- The tag of an entry is that of its colour. -/
theorem visible_signedObj : ∀ a : Tagged C × Bool, (signedObj a).visible = a.1.visible
  | (_, true) => rfl
  | (_, false) => rfl

/-- The invisible tag of an entry is that of its colour. -/
theorem invisible_signedObj : ∀ a : Tagged C × Bool, (signedObj a).invisible = a.1.invisible
  | (_, true) => rfl
  | (_, false) => rfl

/-- The object of a row has a visible factor exactly when an entry has one. -/
theorem visible_obj : ∀ X : FreeMonoidalCategory (Tagged C × Bool),
    (RibbonDiagramB.obj X).visible = (ends X).any fun a => a.1.visible
  | .of a => (visible_signedObj a).trans (Bool.or_false _).symm
  | .unit => rfl
  | .tensor X Y => by
    change ((RibbonDiagramB.obj X).visible || (RibbonDiagramB.obj Y).visible) = _
    rw [ends, List.any_append, visible_obj X, visible_obj Y]

/-- The product of the objects of the entries has a visible factor exactly when an entry has
one. -/
theorem visible_rowProduct (X : FreeMonoidalCategory (Tagged C × Bool)) :
    (RibbonGraphB.tensorList (endObjs X)).visible = (ends X).any fun a => a.1.visible := by
  rw [visible_tensorList, endObjs_eq_map, List.any_map]
  exact congrArg _ (funext visible_signedObj)

/-- The product of the objects of the entries has an invisible factor exactly when an entry has
one. -/
theorem invisible_rowProduct (X : FreeMonoidalCategory (Tagged C × Bool)) :
    (RibbonGraphB.tensorList (endObjs X)).invisible = (ends X).any fun a => a.1.invisible := by
  rw [invisible_tensorList, endObjs_eq_map, List.any_map]
  exact congrArg _ (funext invisible_signedObj)

/-- The identification at one entry: without visible factor it is that with the unit. -/
def letterIso : ∀ a : Tagged C × Bool, (signedObj a).obj ≅ RibbonDiagramB.obj (eraseLetter a)
  | (⟨X, true, _, _⟩, true) => Iso.refl X
  | (⟨X, true, _, _⟩, false) => Iso.refl Xᘁ
  | (⟨_, false, _, e⟩, true) => e rfl
  | (⟨_, false, _, e⟩, false) => dualUnitIso (e rfl)

/-- The objects of a row and of the row without its invisible entries are identified. -/
def eraseIso : ∀ X : FreeMonoidalCategory (Tagged C × Bool),
    (RibbonDiagramB.obj X).obj ≅ RibbonDiagramB.obj (eraseRow.obj X)
  | .of a => letterIso a
  | .unit => Iso.refl (𝟙_ C)
  | .tensor X Y => eraseIso X ⊗ᵢ eraseIso Y

omit [RightRigidCategory C] in
/-- A product of commutative squares commutes. -/
theorem tensorHom_comm {A A' B B' E E' F F' : C} {f : A ⟶ B} {g : A' ⟶ B'} {a : A ⟶ E}
    {a' : A' ⟶ E'} {b : B ⟶ F} {b' : B' ⟶ F'} {f' : E ⟶ F} {g' : E' ⟶ F'}
    (h : f ≫ b = a ≫ f') (h' : g ≫ b' = a' ≫ g') :
    (f ⊗ₘ g) ≫ (b ⊗ₘ b') = (a ⊗ₘ a') ≫ (f' ⊗ₘ g') := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, h, h']

/-- The identification is natural in rebracketings. -/
theorem eraseIso_natural {X Y : FreeMonoidalCategory (Tagged C × Bool)} (s : X ⟶ Y) :
    toHom ((FreeMonoidalCategory.project signedObj).map s) ≫ (eraseIso Y).hom =
      (eraseIso X).hom ≫ (FreeMonoidalCategory.project signedObj).map (eraseRow.map s) := by
  induction s using Quotient.inductionOn with
  | _ s =>
    induction s with
    | id => exact (Category.id_comp _).trans (Category.comp_id _).symm
    | α_hom X Y Z => exact (MonoidalCategory.associator_naturality _ _ _).symm
    | α_inv X Y Z => exact (MonoidalCategory.associator_inv_naturality _ _ _).symm
    | l_hom X =>
      change (λ_ _).hom ≫ _ = (𝟙 (𝟙_ C) ⊗ₘ (eraseIso X).hom) ≫ (λ_ _).hom
      rw [MonoidalCategory.id_tensorHom, MonoidalCategory.leftUnitor_naturality]
    | l_inv X =>
      change (λ_ _).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (eraseIso X).hom) = (eraseIso X).hom ≫ (λ_ _).inv
      rw [MonoidalCategory.id_tensorHom, MonoidalCategory.leftUnitor_inv_naturality]
    | ρ_hom X =>
      change (ρ_ _).hom ≫ _ = ((eraseIso X).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom
      rw [MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_naturality]
    | ρ_inv X =>
      change (ρ_ _).inv ≫ ((eraseIso X).hom ⊗ₘ 𝟙 (𝟙_ C)) = (eraseIso X).hom ≫ (ρ_ _).inv
      rw [MonoidalCategory.tensorHom_id, MonoidalCategory.rightUnitor_inv_naturality]
    | comp f g ih₁ ih₂ =>
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ih₂).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ih₁).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))))
      exact (Functor.map_comp _ _ _).symm.trans
        (congrArg _ (eraseRow.map_comp ⟦f⟧ ⟦g⟧).symm)
    | whiskerLeft Z f ih =>
      refine (congrArg (· ≫ _) (MonoidalCategory.id_tensorHom _ _).symm).trans ((tensorHom_comm
        ((Category.id_comp _).trans (Category.comp_id _).symm) ih).trans
          (congrArg (_ ≫ ·) (Eq.trans ?_ (congrArg _
            (MonoidalCategory.id_tensorHom (eraseRow.obj Z) (eraseRow.map ⟦f⟧))))))
      exact (LatticeConjectures.Skein.project_map_tensorHom signedObj (𝟙 (eraseRow.obj Z))
        (eraseRow.map ⟦f⟧)).symm
    | whiskerRight f Z ih =>
      refine (congrArg (· ≫ _) (MonoidalCategory.tensorHom_id _ _).symm).trans ((tensorHom_comm
        ih ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
          (congrArg (_ ≫ ·) (Eq.trans ?_ (congrArg _
            (MonoidalCategory.tensorHom_id (eraseRow.map ⟦f⟧) (eraseRow.obj Z))))))
      exact (LatticeConjectures.Skein.project_map_tensorHom signedObj (eraseRow.map ⟦f⟧)
        (𝟙 (eraseRow.obj Z))).symm
    | tensor f g ih₁ ih₂ =>
      exact (tensorHom_comm ih₁ ih₂).trans (congrArg (_ ≫ ·)
        (LatticeConjectures.Skein.project_map_tensorHom _ _ _).symm)

/-- A row erased completely is identified with the unit as its tags say. -/
theorem eraseIso_toUnit : ∀ (X : FreeMonoidalCategory (Tagged C × Bool))
    (hX : (RibbonDiagramB.obj X).visible = false) (he : ends (eraseRow.obj X) = []),
    (eraseIso X).hom ≫ (FreeMonoidalCategory.project signedObj).map (toUnit _ he) =
      ((RibbonDiagramB.obj X).unitIso hX).hom
  | .of (⟨_, true, _, _⟩, _), _, he => absurd he (List.cons_ne_nil _ _)
  | .of (⟨_, false, _, _⟩, true), _, _ => Category.comp_id _
  | .of (⟨_, false, _, _⟩, false), _, _ => Category.comp_id _
  | .unit, _, _ => Category.comp_id _
  | .tensor X Y, hX, he => by
    have hv := Bool.or_eq_false_iff.1 hX
    have he' := List.append_eq_nil_iff.1 he
    change ((eraseIso X).hom ⊗ₘ (eraseIso Y).hom) ≫
        (FreeMonoidalCategory.project signedObj).map
          ((toUnit _ he'.1 ⊗ₘ toUnit _ he'.2) ≫ (λ_ FreeMonoidalCategory.unit).hom) =
      (((RibbonDiagramB.obj X).unitIso hv.1).hom ⊗ₘ ((RibbonDiagramB.obj Y).unitIso hv.2).hom) ≫
        (λ_ (𝟙_ C)).hom
    rw [Functor.map_comp, LatticeConjectures.Skein.project_map_tensorHom]
    refine (MonoidalCategory.tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans ?_
    exact congrArg₂ (fun a b => (a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom) (eraseIso_toUnit X hv.1 he'.1)
      (eraseIso_toUnit Y hv.2 he'.2)

omit [RightRigidCategory C] in
/-- Where nothing is erased the row is the row with the tags forgotten. -/
theorem eraseRow_obj_eq : ∀ {X : FreeMonoidalCategory (Tagged C × Bool)},
    (∀ a ∈ ends X, a.1.visible = true) → eraseRow.obj X = (mapRow forget).obj X
  | .of (⟨_, true, _, _⟩, _), _ => rfl
  | .of (⟨_, false, _, _⟩, _), h => Bool.noConfusion (h _ (List.mem_singleton_self _))
  | .unit, _ => rfl
  | .tensor _ _, h => congrArg₂ FreeMonoidalCategory.tensor
      (eraseRow_obj_eq fun a ha => h a (List.mem_append_left _ ha))
      (eraseRow_obj_eq fun a ha => h a (List.mem_append_right _ ha))

/-- Where nothing is erased the objects are equal. -/
theorem obj_eraseRow : ∀ {X : FreeMonoidalCategory (Tagged C × Bool)},
    (∀ a ∈ ends X, a.1.visible = true) →
      RibbonDiagramB.obj (eraseRow.obj X) = (RibbonDiagramB.obj X).obj
  | .of (⟨_, true, _, _⟩, true), _ => rfl
  | .of (⟨_, true, _, _⟩, false), _ => rfl
  | .of (⟨_, false, _, _⟩, _), h => Bool.noConfusion (h _ (List.mem_singleton_self _))
  | .unit, _ => rfl
  | .tensor _ _, h => congrArg₂ (fun A B : C => A ⊗ B)
      (obj_eraseRow fun a ha => h a (List.mem_append_left _ ha))
      (obj_eraseRow fun a ha => h a (List.mem_append_right _ ha))

/-- Where nothing is erased the identification is the identity. -/
theorem eraseIso_heq : ∀ {X : FreeMonoidalCategory (Tagged C × Bool)},
    (∀ a ∈ ends X, a.1.visible = true) → (eraseIso X).hom ≍ 𝟙 (RibbonDiagramB.obj X).obj
  | .of (⟨_, true, _, _⟩, true), _ => HEq.rfl
  | .of (⟨_, true, _, _⟩, false), _ => HEq.rfl
  | .of (⟨_, false, _, _⟩, _), h => Bool.noConfusion (h _ (List.mem_singleton_self _))
  | .unit, _ => HEq.rfl
  | .tensor X Y, h => by
    change (eraseIso X).hom ⊗ₘ (eraseIso Y).hom ≍
      𝟙 ((RibbonDiagramB.obj X).obj ⊗ (RibbonDiagramB.obj Y).obj)
    rw [← MonoidalCategory.id_tensorHom_id]
    exact MonoidalCategory.tensorHom_heq rfl
      (obj_eraseRow fun a ha => h a (List.mem_append_left _ ha)) rfl
      (obj_eraseRow fun a ha => h a (List.mem_append_right _ ha))
      (eraseIso_heq fun a ha => h a (List.mem_append_left _ ha))
      (eraseIso_heq fun a ha => h a (List.mem_append_right _ ha))

omit [RightRigidCategory C] in
/-- The rebracketings respect the isomorphisms to the unit. -/
theorem respects_tensorListAppend : ∀ l m : List (Tagged C),
    Respects (tensorListAppend l m).hom
  | [], m => (respects_leftUnitor _).inv (e := λ_ _)
  | [a], [] => (respects_rightUnitor _).inv (e := ρ_ a)
  | [a], b :: m => respects_id _
  | a :: b :: l, m => by
    refine Respects.comp (Y := a ⊗ (RibbonGraphB.tensorList (b :: l) ⊗ RibbonGraphB.tensorList m))
      ?_ ((respects_associator _ _ _).inv (e := α_ _ _ _)) fun h => ?_
    · change Respects (a ◁ (tensorListAppend (b :: l) m).hom)
      rw [← MonoidalCategory.id_tensorHom]
      exact (respects_id a).tensor (respects_tensorListAppend (b :: l) m)
    · change (a.visible || (RibbonGraphB.tensorList (b :: l ++ m)).visible) = false at h
      change (a.visible || ((RibbonGraphB.tensorList (b :: l)).visible ||
        (RibbonGraphB.tensorList m).visible)) = false
      rw [visible_tensorList, List.any_append] at h
      rw [visible_tensorList, visible_tensorList]
      exact h

/-- The bracketing of a row respects them. -/
theorem respects_rowIso : ∀ X : FreeMonoidalCategory (Tagged C × Bool),
    Respects (rowIso X).hom
  | .of _ => respects_id _
  | .unit => respects_id _
  | .tensor X Y =>
    (respects_tensorListAppend _ _).comp ((respects_rowIso X).tensor (respects_rowIso Y))
      fun h => by
        change (RibbonGraphB.tensorList (endObjs X ++ endObjs Y)).visible = false at h
        rw [visible_tensorList, List.any_append] at h
        change ((RibbonGraphB.tensorList (endObjs X)).visible ||
          (RibbonGraphB.tensorList (endObjs Y)).visible) = false
        rw [visible_tensorList, visible_tensorList]
        exact h

end FieldTheoryResults.RTDefect.Tagged

end
