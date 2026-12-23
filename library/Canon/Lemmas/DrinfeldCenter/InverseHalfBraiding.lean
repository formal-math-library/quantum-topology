/-
The Drinfeld centre described by half-braidings with the central object on the right.
-/
import Canon.TensorCat.DrinfeldCenter

/-!
# Half-braidings with the central object on the right

Etingof, Gelaki, Nikshych and Ostrik describe the objects of the Drinfeld centre by isomorphisms
`γ_U : U ⊗ Z ≅ Z ⊗ U`, the inverses of the half-braidings of `TensorCat.DrinfeldCenter`.  Both
descriptions give the same monoidal category.

## Main results

* `TensorCat.DrinfeldCenter.existsUnique_symm_halfBraiding_iff`: the objects.
* `TensorCat.DrinfeldCenter.exists_forget_map_eq_iff`: the morphisms.
* `TensorCat.DrinfeldCenter.halfBraiding_tensorObj_inv`: the tensor product.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat.DrinfeldCenter

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Objects of the centre.** A family of isomorphisms `γ_U : U ⊗ Z ≅ Z ⊗ U` consists of the
inverses of a half-braiding, and of only one, if and only if it is natural and its value at
`U ⊗ V` is the composite of those at `V` and `U`. -/
theorem existsUnique_symm_halfBraiding_iff {Z : C} (γ : ∀ U : C, U ⊗ Z ≅ Z ⊗ U) :
    (∃! b : HalfBraiding Z, ∀ U, (halfBraiding (mk Z b) U).symm = γ U) ↔
      (∀ (U V : C) (f : U ⟶ V), f ▷ Z ≫ (γ V).hom = (γ U).hom ≫ Z ◁ f) ∧
      ∀ U V : C, (γ (U ⊗ V)).hom = (α_ U V Z).hom ≫ U ◁ (γ V).hom ≫ (α_ U Z V).inv ≫
        (γ U).hom ▷ V ≫ (α_ Z U V).hom := by
  constructor
  · rintro ⟨b, hb, -⟩
    have h (U : C) : (γ U).hom = (b.β U).inv := congrArg Iso.hom (hb U).symm
    refine ⟨fun U V f => ?_, fun U V => ?_⟩
    · rw [h, h, Iso.comp_inv_eq, Category.assoc, b.naturality, Iso.inv_hom_id_assoc]
    · rw [h, h, h, ← cancel_epi (b.β (U ⊗ V)).hom, Iso.hom_inv_id, b.monoidal]
      simp
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun U => (γ U).symm, fun U V => ?_, fun {U V} f => ?_⟩, fun U => rfl, fun b hb => ?_⟩
    · change (γ (U ⊗ V)).inv = _
      rw [← cancel_epi (γ (U ⊗ V)).hom, Iso.hom_inv_id, h2]
      simp
    · change Z ◁ f ≫ (γ V).inv = (γ U).inv ≫ f ▷ Z
      rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
    · obtain ⟨β, _, _⟩ := b
      obtain rfl : β = fun U => (γ U).symm := funext fun U => congrArg Iso.symm (hb U)
      rfl

/-- **Morphisms of the centre** are the morphisms that commute with the inverse half-braidings. -/
theorem exists_forget_map_eq_iff {X Y : DrinfeldCenter C}
    (f : (forget C).obj X ⟶ (forget C).obj Y) :
    (∃ g : X ⟶ Y, (forget C).map g = f) ↔
      ∀ U : C, (halfBraiding X U).inv ≫ f ▷ U = U ◁ f ≫ (halfBraiding Y U).inv := by
  have h (U : C) : (halfBraiding X U).inv ≫ f ▷ U = U ◁ f ≫ (halfBraiding Y U).inv ↔
      f ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ f := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact ⟨fun ⟨g, hg⟩ U => (h U).2 (hg ▸ halfBraiding_comm g U),
    fun hf => ⟨homMk f fun U => (h U).1 (hf U), rfl⟩⟩

/-- **Tensor products in the centre**: the inverse half-braiding of `X ⊗ Y` moves an object first
across `X` and then across `Y`. -/
theorem halfBraiding_tensorObj_inv (X Y : DrinfeldCenter C) (U : C) :
    (halfBraiding (X ⊗ Y) U).inv =
      (α_ _ _ _).inv ≫ (halfBraiding X U).inv ▷ (forget C).obj Y ≫ (α_ _ _ _).hom ≫
        (forget C).obj X ◁ (halfBraiding Y U).inv ≫ (α_ _ _ _).inv := by
  have h : halfBraiding (X ⊗ Y) U = α_ _ _ _ ≪≫
      whiskerLeftIso ((forget C).obj X) (halfBraiding Y U) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (halfBraiding X U) ((forget C).obj Y) ≪≫ α_ _ _ _ := Iso.ext rfl
  exact (congrArg Iso.inv h).trans (by simp)

end TensorCat.DrinfeldCenter
