/-
A coherent tensorator into a categorical group makes a functor monoidal.
-/
import Canon.Lemmas.CategoricalGroup.Obstruction

/-!
# Monoidal functors from tensorators

A functor into a categorical group with natural isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` compatible
with the associators is monoidal: the unit isomorphism is forced by the left unitality at the
unit, the image of the unit being idempotent, hence the unit.

* `CategoryTheory.IsCategoricalGroup.exists_coreMonoidal`: the monoidal structure.
-/

namespace CategoryTheory.IsCategoricalGroup

open MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {G : Type*} [Category G]
  [MonoidalCategory G] [IsCategoricalGroup G]

/-- A natural associative tensorator into a categorical group extends to a monoidal structure. -/
theorem exists_coreMonoidal (F : C ⥤ G) (μ : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (hleft : ∀ {X Y : C} (f : X ⟶ Y) (Z : C),
      F.map f ▷ F.obj Z ≫ (μ Y Z).hom = (μ X Z).hom ≫ F.map (f ▷ Z))
    (hright : ∀ {X Y : C} (Z : C) (f : X ⟶ Y),
      F.obj Z ◁ F.map f ≫ (μ Z Y).hom = (μ Z X).hom ≫ F.map (Z ◁ f))
    (hassoc : ∀ X Y Z : C,
      (μ X Y).hom ▷ F.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom) :
    ∃ Φ : F.CoreMonoidal, Φ.μIso = μ := by
  let l (X : C) : (F.obj (𝟙_ C)) ⊗ F.obj X ⟶ F.obj X := (μ (𝟙_ C) X).hom ≫ F.map (λ_ X).hom
  let r (X : C) : F.obj X ⊗ (F.obj (𝟙_ C)) ⟶ F.obj X := (μ X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom
  have hmid (X Y : C) : r X ▷ F.obj Y = (α_ _ _ _).hom ≫ F.obj X ◁ l Y := by
    rw [← cancel_mono (μ X Y).hom]
    simp only [r, l, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      hleft, hright]
    rw [← reassoc_of% hassoc]
    simp only [← F.map_comp, triangle]
  let e : 𝟙_ G ⊗ (F.obj (𝟙_ C)) ≅ (F.obj (𝟙_ C)) ⊗ (F.obj (𝟙_ C)) :=
    λ_ (F.obj (𝟙_ C)) ≪≫ (μ (𝟙_ C) (𝟙_ C) ≪≫ F.mapIso (λ_ (𝟙_ C))).symm
  let ε : 𝟙_ G ≅ (F.obj (𝟙_ C)) := (tensorRight (F.obj (𝟙_ C))).preimageIso e
  have hε : ε.hom ▷ (F.obj (𝟙_ C)) ≫ l (𝟙_ C) = (λ_ (F.obj (𝟙_ C))).hom := by
    change (tensorRight (F.obj (𝟙_ C))).map ((tensorRight (F.obj (𝟙_ C))).preimageIso e).hom ≫ l (𝟙_ C) = _
    rw [Functor.preimageIso_hom, Functor.map_preimage]
    simp [e, l]
  have hl (Y : C) : ε.hom ▷ F.obj Y ≫ l Y = (λ_ (F.obj Y)).hom := by
    have h : ε.hom ▷ (F.obj (𝟙_ C)) ▷ F.obj Y ≫ l (𝟙_ C) ▷ F.obj Y = (λ_ (F.obj (𝟙_ C))).hom ▷ F.obj Y := by
      rw [← comp_whiskerRight, hε]
    have he : l (𝟙_ C) = r (𝟙_ C) := by simp only [l, r, unitors_equal]
    rw [he, hmid, associator_naturality_left_assoc, ← whisker_exchange] at h
    have h' : l Y ≫ (λ_ (F.obj Y)).inv ≫ ε.hom ▷ F.obj Y = 𝟙 _ := by
      rw [← cancel_epi (λ_ ((F.obj (𝟙_ C)) ⊗ F.obj Y)).hom, ← leftUnitor_naturality_assoc,
        Iso.hom_inv_id_assoc, Category.comp_id]
      rw [← cancel_epi (α_ (𝟙_ G) (F.obj (𝟙_ C)) (F.obj Y)).hom, h, leftUnitor_tensor_hom]
      simp
    have : IsIso (l Y) := inferInstanceAs (IsIso ((μ (𝟙_ C) Y).hom ≫ F.map (λ_ Y).hom))
    rw [← cancel_epi (λ_ (F.obj Y)).inv, ← Category.assoc, IsIso.eq_inv_of_hom_inv_id h',
      IsIso.inv_hom_id, Iso.inv_hom_id]
  have hr (X : C) : F.obj X ◁ ε.hom ≫ r X = (ρ_ (F.obj X)).hom := by
    refine (tensorRight (F.obj (𝟙_ C))).map_injective ?_
    change (F.obj X ◁ ε.hom ≫ r X) ▷ (F.obj (𝟙_ C)) = (ρ_ (F.obj X)).hom ▷ (F.obj (𝟙_ C))
    rw [comp_whiskerRight, hmid, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp, hl, triangle]
  exact ⟨{ εIso := ε
           μIso := μ
           μIso_hom_natural_left := hleft
           μIso_hom_natural_right := hright
           associativity := hassoc
           left_unitality := fun X => (hl X).symm
           right_unitality := fun X => (hr X).symm }, rfl⟩

end CategoryTheory.IsCategoricalGroup
