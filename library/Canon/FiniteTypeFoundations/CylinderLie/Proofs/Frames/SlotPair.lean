/-
Two morphisms which each go through a slot, side by side, go through two arcs in two slots.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.TwoLeaves

/-!
# Two slots side by side

A morphism goes through a slot when it is a morphism to the object `X` of the slot and further
objects, the arc of the slot, a morphism of the arc and the further objects, and a cap on `X` and
part of them.  Two such morphisms side by side are one which goes through two arcs: the braidings
which bring the slots together are those of the interchange of the tensor product.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.slotPost`: what follows the arc of a slot.

## Main results

* `FiniteTypeFoundations.LinkedRings.tensor_slots`: two slots side by side.
* `FiniteTypeFoundations.LinkedRings.twoArcs_eq_tensor`: two arcs are the two side by side.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {X Xb P Pb R Rb D Db W Wb : C}

/-- After the arc of a slot: a morphism of the arc and the rest, then the cap on the slot. -/
def slotPost (g : P ⊗ R ⟶ D ⊗ W) (δ : X ⊗ D ⟶ 𝟙_ C) : (X ⊗ P) ⊗ R ⟶ W :=
  (α_ X P R).hom ≫ X ◁ g ≫ (α_ X D W).inv ≫ δ ▷ W ≫ (λ_ W).hom

/-- An object beside a slot joins the rest. -/
theorem slot_whiskerRight {Z : C} (e : Z ⟶ X ⊗ R) (A : X ⟶ X ⊗ P) (g : P ⊗ R ⟶ D ⊗ W)
    (δ : X ⊗ D ⟶ 𝟙_ C) (L : C) :
    (e ≫ A ▷ R ≫ slotPost g δ) ▷ L =
      (e ▷ L ≫ (α_ X R L).hom) ≫ A ▷ (R ⊗ L) ≫
        slotPost ((α_ P R L).inv ≫ g ▷ L ≫ (α_ D W L).hom) δ := by
  simp only [slotPost]
  monoidal

variable [BraidedCategory C]

private theorem tensorδ_unit (W Wb : C) :
    tensorδ (𝟙_ C) W (𝟙_ C) Wb ≫ ((λ_ W).hom ⊗ₘ (λ_ Wb).hom) =
      (λ_ (𝟙_ C)).hom ▷ (W ⊗ Wb) ≫ (λ_ (W ⊗ Wb)).hom := by
  rw [leftUnitor_monoidal, tensorδ_tensorμ_assoc]

/-- The caps of two slots side by side. -/
private theorem tensor_caps (δ : X ⊗ D ⟶ 𝟙_ C) (δb : Xb ⊗ Db ⟶ 𝟙_ C) :
    tensorδ X (D ⊗ W) Xb (Db ⊗ Wb) ≫
        (((α_ X D W).inv ≫ δ ▷ W ≫ (λ_ W).hom) ⊗ₘ ((α_ Xb Db Wb).inv ≫ δb ▷ Wb ≫ (λ_ Wb).hom)) =
      (X ⊗ Xb) ◁ tensorμ D W Db Wb ≫ (α_ _ _ _).inv ≫
        (tensorδ X D Xb Db ≫ (δ ⊗ₘ δb) ≫ (λ_ (𝟙_ C)).hom) ▷ (W ⊗ Wb) ≫
          (λ_ (W ⊗ Wb)).hom := by
  have hass : tensorδ X (D ⊗ W) Xb (Db ⊗ Wb) ≫ ((α_ X D W).inv ⊗ₘ (α_ Xb Db Wb).inv) =
      (X ⊗ Xb) ◁ tensorμ D W Db Wb ≫ (α_ _ _ _).inv ≫ tensorδ X D Xb Db ▷ (W ⊗ Wb) ≫
        tensorδ (X ⊗ D) W (Xb ⊗ Db) Wb := by
    have h := associator_monoidal X D W Xb Db Wb
    calc tensorδ X (D ⊗ W) Xb (Db ⊗ Wb) ≫ ((α_ X D W).inv ⊗ₘ (α_ Xb Db Wb).inv)
        = tensorδ X (D ⊗ W) Xb (Db ⊗ Wb) ≫ ((α_ X D W).inv ⊗ₘ (α_ Xb Db Wb).inv) ≫
            ((tensorμ (X ⊗ D) W (Xb ⊗ Db) Wb ≫ tensorμ X D Xb Db ▷ (W ⊗ Wb) ≫ (α_ _ _ _).hom) ≫
              (α_ _ _ _).inv ≫ tensorδ X D Xb Db ▷ (W ⊗ Wb) ≫
                tensorδ (X ⊗ D) W (Xb ⊗ Db) Wb) := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
            tensorμ_tensorδ, id_whiskerRight, Category.id_comp, Category.comp_id]
      _ = _ := by
          rw [h]
          simp [tensorHom_comp_tensorHom_assoc]
  have hnat : tensorδ (X ⊗ D) W (Xb ⊗ Db) Wb ≫ (δ ▷ W ⊗ₘ δb ▷ Wb) =
      (δ ⊗ₘ δb) ▷ (W ⊗ Wb) ≫ tensorδ (𝟙_ C) W (𝟙_ C) Wb := by
    have h := tensorμ_natural δ (𝟙 W) δb (𝟙 Wb)
    simp only [tensorHom_id] at h
    calc _ = tensorδ (X ⊗ D) W (Xb ⊗ Db) Wb ≫
          ((δ ▷ W ⊗ₘ δb ▷ Wb) ≫ tensorμ (𝟙_ C) W (𝟙_ C) Wb) ≫ tensorδ (𝟙_ C) W (𝟙_ C) Wb := by
          simp
      _ = _ := by rw [h]; simp
  calc _ = (tensorδ X (D ⊗ W) Xb (Db ⊗ Wb) ≫ ((α_ X D W).inv ⊗ₘ (α_ Xb Db Wb).inv)) ≫
        (δ ▷ W ⊗ₘ δb ▷ Wb) ≫ ((λ_ W).hom ⊗ₘ (λ_ Wb).hom) := by
        simp [tensorHom_comp_tensorHom]
    _ = (X ⊗ Xb) ◁ tensorμ D W Db Wb ≫ (α_ _ _ _).inv ≫ tensorδ X D Xb Db ▷ (W ⊗ Wb) ≫
          (tensorδ (X ⊗ D) W (Xb ⊗ Db) Wb ≫ (δ ▷ W ⊗ₘ δb ▷ Wb)) ≫
            ((λ_ W).hom ⊗ₘ (λ_ Wb).hom) := by
        rw [hass]; simp only [Category.assoc]
    _ = _ := by
        rw [hnat, Category.assoc, tensorδ_unit]
        simp only [comp_whiskerRight, Category.assoc]

/-- **Two slots side by side.** -/
theorem tensor_slots {Z Zb : C} (e : Z ⟶ X ⊗ R) (eb : Zb ⟶ Xb ⊗ Rb) (A : X ⟶ X ⊗ P)
    (B : Xb ⟶ Xb ⊗ Pb) (g : P ⊗ R ⟶ D ⊗ W) (gb : Pb ⊗ Rb ⟶ Db ⊗ Wb) (δ : X ⊗ D ⟶ 𝟙_ C)
    (δb : Xb ⊗ Db ⟶ 𝟙_ C) :
    ((e ≫ A ▷ R ≫ slotPost g δ) ⊗ₘ (eb ≫ B ▷ Rb ≫ slotPost gb δb)) =
      ((e ⊗ₘ eb) ≫ tensorμ X R Xb Rb) ≫ ((A ⊗ₘ B) ≫ tensorμ X P Xb Pb) ▷ (R ⊗ Rb) ≫
        (α_ (X ⊗ Xb) (P ⊗ Pb) (R ⊗ Rb)).hom ≫
          (X ⊗ Xb) ◁ (tensorδ P R Pb Rb ≫ (g ⊗ₘ gb) ≫ tensorμ D W Db Wb) ≫
            (α_ (X ⊗ Xb) (D ⊗ Db) (W ⊗ Wb)).inv ≫
              (tensorδ X D Xb Db ≫ (δ ⊗ₘ δb) ≫ (λ_ (𝟙_ C)).hom) ▷ (W ⊗ Wb) ≫
                (λ_ (W ⊗ Wb)).hom := by
  have h₁ : tensorμ X R Xb Rb ≫ ((A ⊗ₘ B) ≫ tensorμ X P Xb Pb) ▷ (R ⊗ Rb) ≫
      (α_ (X ⊗ Xb) (P ⊗ Pb) (R ⊗ Rb)).hom =
      (A ▷ R ⊗ₘ B ▷ Rb) ≫ ((α_ X P R).hom ⊗ₘ (α_ Xb Pb Rb).hom) ≫
        tensorμ X (P ⊗ R) Xb (Pb ⊗ Rb) ≫ (X ⊗ Xb) ◁ tensorμ P R Pb Rb := by
    rw [← associator_monoidal]
    have h := tensorμ_natural A (𝟙 R) B (𝟙 Rb)
    simp only [tensorHom_id] at h
    rw [reassoc_of% h]
    simp
  have h₂ : tensorμ X (P ⊗ R) Xb (Pb ⊗ Rb) ≫ (X ⊗ Xb) ◁ (g ⊗ₘ gb) =
      (X ◁ g ⊗ₘ Xb ◁ gb) ≫ tensorμ X (D ⊗ W) Xb (Db ⊗ Wb) := by
    have h := tensorμ_natural (𝟙 X) g (𝟙 Xb) gb
    simp only [id_tensorHom] at h
    simpa using h.symm
  rw [MonoidalCategory.whiskerLeft_comp (X ⊗ Xb), MonoidalCategory.whiskerLeft_comp (X ⊗ Xb)]
  simp only [Category.assoc]
  rw [← tensor_caps]
  calc _ = (e ⊗ₘ eb) ≫ (A ▷ R ⊗ₘ B ▷ Rb) ≫ ((α_ X P R).hom ⊗ₘ (α_ Xb Pb Rb).hom) ≫
        (X ◁ g ⊗ₘ Xb ◁ gb) ≫ (((α_ X D W).inv ≫ δ ▷ W ≫ (λ_ W).hom) ⊗ₘ
          ((α_ Xb Db Wb).inv ≫ δb ▷ Wb ≫ (λ_ Wb).hom)) := by
        simp [slotPost, tensorHom_comp_tensorHom]
    _ = (e ⊗ₘ eb) ≫ ((A ▷ R ⊗ₘ B ▷ Rb) ≫ ((α_ X P R).hom ⊗ₘ (α_ Xb Pb Rb).hom) ≫
        tensorμ X (P ⊗ R) Xb (Pb ⊗ Rb) ≫ (X ⊗ Xb) ◁ tensorμ P R Pb Rb) ≫
          (X ⊗ Xb) ◁ tensorδ P R Pb Rb ≫ (X ⊗ Xb) ◁ (g ⊗ₘ gb) ≫
            tensorδ X (D ⊗ W) Xb (Db ⊗ Wb) ≫ (((α_ X D W).inv ≫ δ ▷ W ≫ (λ_ W).hom) ⊗ₘ
              ((α_ Xb Db Wb).inv ≫ δb ▷ Wb ≫ (λ_ Wb).hom)) := by
        simp only [Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc (X ⊗ Xb) (tensorμ P R Pb Rb),
          tensorμ_tensorδ, MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% h₂,
          tensorμ_tensorδ_assoc]
    _ = _ := by
        rw [← h₁]
        simp

/-- Two arcs are the two side by side. -/
theorem twoArcs_eq_tensor {l u m v' : C} (A : X ⟶ X ⊗ (l ⊗ u)) (B : Xb ⟶ Xb ⊗ (m ⊗ v'))
    (L : List C) (r : prodList L ⟶ R) :
    twoArcs A B L ≫ (X ⊗ Xb) ◁
        (show prodList (l :: u :: m :: v' :: L) ⟶ ((l ⊗ u) ⊗ (m ⊗ v')) ⊗ R from
          (𝟙 (l ⊗ (u ⊗ (m ⊗ (v' ⊗ prodList L)))) ⊗≫ ((l ⊗ u) ⊗ (m ⊗ v')) ◁ r)) =
      (X ⊗ Xb) ◁ r ≫ ((A ⊗ₘ B) ≫ tensorμ X (l ⊗ u) Xb (m ⊗ v')) ▷ R ≫
        (α_ (X ⊗ Xb) ((l ⊗ u) ⊗ (m ⊗ v')) R).hom := by
  have aux : ∀ {P : C} (r : P ⟶ R),
      ((A ⊗ₘ B) ▷ P ⊗≫ X ◁ (β_ (l ⊗ u) Xb).hom ▷ ((m ⊗ v') ⊗ P) ⊗≫
          𝟙 ((X ⊗ Xb) ⊗ (l ⊗ (u ⊗ (m ⊗ (v' ⊗ P)))))) ≫
        (X ⊗ Xb) ◁ (𝟙 (l ⊗ (u ⊗ (m ⊗ (v' ⊗ P)))) ⊗≫ ((l ⊗ u) ⊗ (m ⊗ v')) ◁ r) =
      (X ⊗ Xb) ◁ r ≫ ((A ⊗ₘ B) ≫ tensorμ X (l ⊗ u) Xb (m ⊗ v')) ▷ R ≫
        (α_ (X ⊗ Xb) ((l ⊗ u) ⊗ (m ⊗ v')) R).hom := by
    intro P r
    calc _ = ((A ⊗ₘ B) ≫ tensorμ X (l ⊗ u) Xb (m ⊗ v')) ▷ P ≫
          ((X ⊗ Xb) ⊗ ((l ⊗ u) ⊗ (m ⊗ v'))) ◁ r ≫
            (α_ (X ⊗ Xb) ((l ⊗ u) ⊗ (m ⊗ v')) R).hom := by
          simp only [MonoidalCategory.tensorμ]; monoidal
      _ = _ := by rw [whisker_exchange_assoc]
  exact aux r

end FiniteTypeFoundations.LinkedRings

end
