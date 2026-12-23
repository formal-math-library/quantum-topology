/-
Centralizers of braided categories.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizer
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Centralizers of braided categories

In a braided category the coend `Z(V)` is `V ⊗ Z(𝟙)`: the universal natural family
`∂_{V,Y} : V ⊗ Y ⟶ Y ⊗ Z(V)` is `∂_{𝟙,Y}` followed by the braiding of `V` and `Y`.

* `CategoryTheory.ConjCoend.exists_iso_tensor_braided`: the statement for conjugation coends.
* `CategoryTheory.Centralizer.exists_iso_tensor_braided`: the statement for centralizers.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace ConjCoend

/-- In a braided category a conjugation coend of `V` is `V ⊗ T₀` for a conjugation coend `T₀` of
the unit object, compatibly with the universal families. -/
theorem exists_iso_tensor_braided {V : C} (K : ConjCoend V) (K₀ : ConjCoend (𝟙_ C)) :
    ∃ e : K.T ≅ V ⊗ K₀.T, ∀ Z : C, K.u Z ≫ Z ◁ e.hom =
      V ◁ ((λ_ Z).inv ≫ K₀.u Z) ≫ (α_ V Z K₀.T).inv ≫ (β_ V Z).hom ▷ K₀.T ≫
        (α_ Z V K₀.T).hom := by
  let w : ∀ Z : C, Z ⟶ Z ⊗ K₀.T := fun Z => (λ_ Z).inv ≫ K₀.u Z
  have hw : ∀ {Z Z' : C} (f : Z ⟶ Z'), f ≫ w Z' = w Z ≫ f ▷ K₀.T := fun f => by
    simp only [w]
    rw [leftUnitor_inv_naturality_assoc, K₀.u_natural, Category.assoc]
  let ν : ∀ Z : C, V ⊗ Z ⟶ Z ⊗ (V ⊗ K₀.T) := fun Z =>
    V ◁ w Z ≫ (α_ V Z K₀.T).inv ≫ (β_ V Z).hom ▷ K₀.T ≫ (α_ Z V K₀.T).hom
  have hν : ∀ {Z Z' : C} (f : Z ⟶ Z'), V ◁ f ≫ ν Z' = ν Z ≫ f ▷ (V ⊗ K₀.T) := fun f => by
    simp only [ν, ← MonoidalCategory.whiskerLeft_comp_assoc, hw]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
      associator_naturality_left]
  let μ' : ∀ Z : C, ((𝟙_ C) ⊗ Z) ⊗ V ⟶ Z ⊗ K.T := fun Z =>
    (λ_ Z).hom ▷ V ≫ (β_ V Z).inv ≫ K.u Z
  obtain ⟨g, hg⟩ := K₀.exists_desc μ' fun f => by
    simp only [μ', ← comp_whiskerRight_assoc, MonoidalCategory.id_whiskerLeft, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rw [comp_whiskerRight_assoc, BraidedCategory.braiding_inv_naturality_left_assoc,
      K.u_natural]
  have hg' : ∀ Z : C, w Z ▷ V ≫ (α_ Z K₀.T V).hom ≫ Z ◁ g = (β_ V Z).inv ≫ K.u Z := fun Z => by
    simp only [w, comp_whiskerRight_assoc, hg Z, μ']
    simp
  have hb : ∀ Z : C, ν Z ≫ Z ◁ (β_ V K₀.T).hom =
      (β_ V Z).hom ≫ w Z ▷ V ≫ (α_ Z K₀.T V).hom := fun Z => by
    rw [← BraidedCategory.braiding_naturality_right_assoc]
    simp only [ν, Category.assoc]
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp
  let φ : K.T ⟶ V ⊗ K₀.T := K.desc₀ ν fun f => hν f
  have hφ : ∀ Z, K.u Z ≫ Z ◁ φ = ν Z := fun Z => K.u_desc₀ ν (fun f => hν f) Z
  refine ⟨⟨φ, (β_ V K₀.T).hom ≫ g, ?_, ?_⟩, hφ⟩
  · apply K.hom_ext₀
    intro Z
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hφ Z,
      MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hb Z, Category.assoc, Category.assoc,
      hg' Z, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  · rw [Category.assoc, ← Iso.eq_inv_comp, Category.comp_id]
    apply K₀.hom_ext
    intro Z
    rw [MonoidalCategory.whiskerLeft_comp, ← cancel_epi ((λ_ Z).inv ▷ V),
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    change w Z ▷ V ≫ (α_ Z K₀.T V).hom ≫ Z ◁ g ≫ Z ◁ φ =
      w Z ▷ V ≫ (α_ Z K₀.T V).hom ≫ Z ◁ (β_ V K₀.T).inv
    rw [reassoc_of% (hg' Z), hφ Z, ← cancel_mono (Z ◁ (β_ V K₀.T).hom), Category.assoc, hb Z,
      Iso.inv_hom_id_assoc]
    simp

end ConjCoend

namespace Centralizer

variable [RightRigidCategory C] (Z : Centralizer C)

/-- In a braided category the centralizer is `V ↦ V ⊗ Z(𝟙)`, with universal family the braiding
and that of the unit object. -/
theorem exists_iso_tensor_braided (V : C) :
    ∃ e : (Z.cowedge V).pt ≅ V ⊗ (Z.cowedge (𝟙_ C)).pt, ∀ Y : C,
      CentralMonad.bend (Z.leg V) Y ≫ Y ◁ e.hom =
        V ◁ ((λ_ Y).inv ≫ CentralMonad.bend (Z.leg (𝟙_ C)) Y) ≫ (α_ _ _ _).inv ≫
          (β_ V Y).hom ▷ _ ≫ (α_ _ _ _).hom :=
  (Z.conjCoend V).exists_iso_tensor_braided (Z.conjCoend (𝟙_ C))

end Centralizer

end CategoryTheory
