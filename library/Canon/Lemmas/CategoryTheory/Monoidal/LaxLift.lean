/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Functor.lean
  Copyright (c) 2018 Michael Jendrusch. Authors: Michael Jendrusch, Kim Morrison, Bhavik Mehta
-/
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Lax monoidal functors to a monoidal localization

Let `a : C ⥤ D` be a monoidal functor with a fully faithful right adjoint `i`, for instance the
sheafification of presheaves. A functor `R : E ⥤ D` is lax monoidal if `R ⋙ i` is.

## Main definitions

* `CategoryTheory.Functor.LaxMonoidal.ofIso`: lax monoidal structures and isomorphisms of functors.
* `CategoryTheory.Adjunction.laxMonoidalLift`: the lax monoidal structure on `R`.
-/

open CategoryTheory MonoidalCategory Functor LaxMonoidal OplaxMonoidal

noncomputable section

namespace CategoryTheory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E]

/-- A functor that is isomorphic to a lax monoidal functor is lax monoidal. -/
@[implicit_reducible]
def Functor.LaxMonoidal.ofIso {F G : C ⥤ D} [F.LaxMonoidal] (i : F ≅ G) : G.LaxMonoidal where
  ε := ε F ≫ i.hom.app _
  μ X Y := (i.inv.app X ⊗ₘ i.inv.app Y) ≫ μ F X Y ≫ i.hom.app _
  μ_natural_left _ _ := by simp [NatTrans.whiskerRight_app_tensor_app_assoc]
  μ_natural_right _ _ := by simp [NatTrans.whiskerLeft_app_tensor_app_assoc]
  associativity X Y Z := by
    have h := associativity_assoc F X Y Z (i.hom.app (X ⊗ Y ⊗ Z))
    simp only [← tensorHom_id, ← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc,
      ← i.hom.naturality, Iso.hom_inv_id_app, Category.comp_id, Category.id_comp] at h ⊢
    rw [← Category.comp_id (i.inv.app Z), ← tensorHom_comp_tensorHom_assoc, h,
      associator_naturality_assoc, tensorHom_comp_tensorHom_assoc]
    simp
  left_unitality X := by
    simp only [← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom_assoc,
      Iso.hom_inv_id_app, Category.comp_id, Category.id_comp]
    rw [← i.hom.naturality, ← Category.comp_id (i.inv.app X),
      ← Category.id_comp (Functor.LaxMonoidal.ε F), ← tensorHom_comp_tensorHom]
    simp
  right_unitality X := by
    simp only [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Iso.hom_inv_id_app, Category.comp_id]
    rw [← i.hom.naturality, ← Category.comp_id (i.inv.app X),
      ← Category.id_comp (Functor.LaxMonoidal.ε F), ← tensorHom_comp_tensorHom]
    simp

variable {a : C ⥤ D} {i : D ⥤ C} (adj : a ⊣ i) [a.Monoidal] [i.LaxMonoidal] [adj.IsMonoidal]
  [IsIso adj.counit]

include adj in
/-- Maps out of a tensor product in `D` are determined on the tensor product in `C`. -/
theorem Adjunction.tensor_hom_ext {X Y Z : D} {f g : X ⊗ Y ⟶ Z}
    (h : μ i X Y ≫ i.map f = μ i X Y ≫ i.map g) : f = g := by
  have : IsIso (a.map (μ i X Y) ≫ adj.counit.app (X ⊗ Y)) :=
    adj.map_μ_comp_counit_app_tensor X Y ▸ inferInstance
  have h₁ (f : X ⊗ Y ⟶ Z) : (a.map (μ i X Y) ≫ adj.counit.app (X ⊗ Y)) ≫ f =
    a.map (μ i X Y ≫ i.map f) ≫ adj.counit.app Z := by simp
  rw [← cancel_epi (a.map (μ i X Y) ≫ adj.counit.app (X ⊗ Y)), h₁, h₁, h]

include adj in
omit [IsIso adj.counit] in
/-- Maps out of the unit of `D` are determined on the unit of `C`. -/
theorem Adjunction.unit_hom_ext {Z : D} {f g : 𝟙_ D ⟶ Z} (h : ε i ≫ i.map f = ε i ≫ i.map g) :
    f = g := by
  have : IsIso (a.map (ε i) ≫ adj.counit.app (𝟙_ D)) :=
    adj.map_ε_comp_counit_app_unit ▸ inferInstance
  have h₁ (f : 𝟙_ D ⟶ Z) : (a.map (ε i) ≫ adj.counit.app (𝟙_ D)) ≫ f =
    a.map (ε i ≫ i.map f) ≫ adj.counit.app Z := by simp
  rw [← cancel_epi (a.map (ε i) ≫ adj.counit.app (𝟙_ D)), h₁, h₁, h]

variable (R : E ⥤ D) [(R ⋙ i).LaxMonoidal]

/-- A functor `R` to `D` is lax monoidal if it is so as a functor to `C`. -/
@[implicit_reducible]
def Adjunction.laxMonoidalLift : R.LaxMonoidal :=
  .ofIso (F := (R ⋙ i) ⋙ a) (Functor.associator _ _ _ ≪≫ isoWhiskerLeft R (asIso adj.counit) ≪≫
    R.rightUnitor)

/-- The structure map of `R` for tensor products, in `C`. -/
theorem Adjunction.μ_laxMonoidalLift (X Y : E) :
    letI := adj.laxMonoidalLift R
    μ i (R.obj X) (R.obj Y) ≫ i.map (μ R X Y) = μ (R ⋙ i) X Y := by
  let := adj.laxMonoidalLift R
  have h₀ (X : E) : i.map ((inv adj.counit).app (R.obj X)) = adj.unit.app (i.obj (R.obj X)) := by
    rw [NatIso.isIso_inv_app, Functor.map_inv]
    exact IsIso.inv_eq_of_inv_hom_id (adj.right_triangle_components _)
  have h₃ : μ R X Y = ((inv adj.counit).app (R.obj X) ⊗ₘ (inv adj.counit).app (R.obj Y)) ≫
      (μ a (i.obj (R.obj X)) (i.obj (R.obj Y)) ≫ a.map (μ (R ⋙ i) X Y)) ≫
        adj.counit.app (R.obj (X ⊗ Y)) := by
    refine (congrArg₂ (fun f g ↦ (f ⊗ₘ g) ≫ _) ?_ ?_).trans (congrArg (_ ≫ _ ≫ ·) ?_) <;> simp
  rw [h₃, i.map_comp, ← μ_natural_assoc, h₀, h₀]
  refine (adj.unit_app_tensor_comp_map_δ_assoc (i.obj (R.obj X)) (i.obj (R.obj Y)) _).symm.trans ?_
  simp

/-- The structure map of `R` for the units, in `C`. -/
theorem Adjunction.ε_laxMonoidalLift :
    letI := adj.laxMonoidalLift R
    ε i ≫ i.map (ε R) = ε (R ⋙ i) := by
  let := adj.laxMonoidalLift R
  have h₁ := adj.unit_app_unit_comp_map_η
  have h₃ : ε R = (ε a ≫ a.map (ε (R ⋙ i))) ≫ adj.counit.app (R.obj (𝟙_ E)) :=
    congrArg (_ ≫ ·) (by simp)
  rw [h₃, ← h₁]
  simp

end CategoryTheory
