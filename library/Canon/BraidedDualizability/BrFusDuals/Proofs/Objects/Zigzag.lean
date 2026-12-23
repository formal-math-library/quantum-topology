import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Composites
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.EvaluationRestrict
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Identities
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Labels
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Zigzags
import Canon.Lemmas.BraidedDualizability.ZigzagFixes

/-!
# Squares at unit products, and the labelled points of an object

Squares at unit products give triangles with the unit, for the zigzags of an object and its
braiding reverse; in a presented `BrFus` the point and the copoint of an object label morphisms.

* `BraidedDualizability.Objects.right_square`, `left_square`: the triangles.
* `BraidedDualizability.Objects.pointLabel`, `copointLabel`: the labels.
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.Objects

section Squares

variable {C : Type*} [Category C] [MonoidalCategory C] {v x y w z : C} (ν : 𝟙_ C ≅ v)

/-- A square at a right unit product gives a triangle with the unit. -/
theorem right_square {s : v ⟶ y} {D : x ⟶ z} {θx : x ⊗ v ≅ x} {θz : x ⊗ y ≅ z}
    (h : (𝟙 x ⊗ₘ s) ≫ θz.hom = θx.hom ≫ D) :
    x ◁ (ν.hom ≫ s) ≫ θz.hom = x ◁ ν.hom ≫ θx.hom ≫ D := by
  rw [whiskerLeft_comp, Category.assoc, ← id_tensorHom x s, h]

/-- A square at a left unit product gives a triangle with the unit. -/
theorem left_square {s : v ⟶ x} {D : y ⟶ z} {θy : v ⊗ y ≅ y} {θz : x ⊗ y ≅ z}
    (h : (s ⊗ₘ 𝟙 y) ≫ θz.hom = θy.hom ≫ D) :
    (ν.hom ≫ s) ▷ y ≫ θz.hom = ν.hom ▷ y ≫ θy.hom ≫ D := by
  rw [comp_whiskerRight, Category.assoc, ← tensorHom_id s y, h]

/-- A square at a right unit product, read backwards, gives a triangle with the counit. -/
theorem right_square_inv {t : x ⟶ v} {D : z ⟶ y} {θy : y ⊗ v ≅ y} {θz : y ⊗ x ≅ z}
    (h : (𝟙 y ⊗ₘ t) ≫ θy.hom = θz.hom ≫ D) :
    θz.inv ≫ y ◁ (t ≫ ν.inv) = D ≫ θy.inv ≫ y ◁ ν.inv := by
  rw [Iso.inv_comp_eq, ← reassoc_of% h, Iso.hom_inv_id_assoc, id_tensorHom, ← whiskerLeft_comp]

/-- A square at a left unit product, read backwards, gives a triangle with the counit. -/
theorem left_square_inv {t : y ⟶ v} {D : z ⟶ x} {θx : v ⊗ x ≅ x} {θz : y ⊗ x ≅ z}
    (h : (t ⊗ₘ 𝟙 x) ≫ θx.hom = θz.hom ≫ D) :
    θz.inv ≫ (t ≫ ν.inv) ▷ x = D ≫ θx.inv ≫ ν.inv ▷ x := by
  rw [Iso.inv_comp_eq, ← reassoc_of% h, Iso.hom_inv_id_assoc, tensorHom_id, ← comp_whiskerRight]

/-- The scalar of a product of two units. -/
abbrev unitScalar (θ : v ⊗ v ≅ v) : 𝟙_ C ≅ 𝟙_ C :=
  (ρ_ (𝟙_ C)).symm ≪≫ (ν ⊗ᵢ ν) ≪≫ θ ≪≫ ν.symm

variable {θ : v ⊗ v ≅ v}

/-- The automorphism given by a right unit product acts on the copoint by the scalar. -/
theorem copoint_right {t : x ⟶ v} {θx : x ⊗ v ≅ x}
    (h : (t ⊗ₘ 𝟙 v) ≫ θ.hom = θx.hom ≫ t) :
    x ◁ ν.hom ≫ θx.hom ≫ t ≫ ν.inv = (ρ_ x).hom ≫ (t ≫ ν.inv) ≫ (unitScalar ν θ).hom := by
  rw [← reassoc_of% h, ← rightUnitor_naturality_assoc]
  simp only [unitScalar, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Iso.hom_inv_id_assoc]
  rw [tensorHom_id, whisker_exchange_assoc, tensorHom_def, Category.assoc, comp_whiskerRight_assoc,
    inv_hom_whiskerRight_assoc]

/-- The automorphism given by a left unit product acts on the copoint by the scalar. -/
theorem copoint_left {t : y ⟶ v} {θy : v ⊗ y ≅ y}
    (h : (𝟙 v ⊗ₘ t) ≫ θ.hom = θy.hom ≫ t) :
    ν.hom ▷ y ≫ θy.hom ≫ t ≫ ν.inv = (λ_ y).hom ≫ (t ≫ ν.inv) ≫ (unitScalar ν θ).hom := by
  rw [← reassoc_of% h, id_tensorHom, ← whisker_exchange_assoc, ← leftUnitor_naturality_assoc]
  simp [unitScalar, tensorHom_def', ← unitors_inv_equal]

/-- The automorphism given by a right unit product acts on the point by the scalar. -/
theorem point_right {s : v ⟶ y} {θy : y ⊗ v ≅ y}
    (h : (s ⊗ₘ 𝟙 v) ≫ θy.hom = θ.hom ≫ s) :
    (ν.hom ≫ s) ≫ θy.inv ≫ y ◁ ν.inv =
      (unitScalar ν θ).inv ≫ (ν.hom ≫ s) ≫ (ρ_ y).inv := by
  have e : (ν.hom ≫ s) ≫ (ρ_ y).inv ≫ y ◁ ν.hom ≫ θy.hom =
      (unitScalar ν θ).hom ≫ ν.hom ≫ s := by
    rw [rightUnitor_inv_naturality_assoc, comp_whiskerRight_assoc, ← whisker_exchange_assoc,
      ← tensorHom_id s v, h]
    simp [unitScalar, tensorHom_def]
  rw [← cancel_mono (y ◁ ν.hom ≫ θy.hom)]
  simp only [Category.assoc] at e ⊢
  rw [e, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The automorphism given by a left unit product acts on the point by the scalar. -/
theorem point_left {s : v ⟶ x} {θx : v ⊗ x ≅ x}
    (h : (𝟙 v ⊗ₘ s) ≫ θx.hom = θ.hom ≫ s) :
    (ν.hom ≫ s) ≫ θx.inv ≫ ν.inv ▷ x =
      (unitScalar ν θ).inv ≫ (ν.hom ≫ s) ≫ (λ_ x).inv := by
  have e : (ν.hom ≫ s) ≫ (λ_ x).inv ≫ ν.hom ▷ x ≫ θx.hom =
      (unitScalar ν θ).hom ≫ ν.hom ≫ s := by
    rw [leftUnitor_inv_naturality_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      whisker_exchange_assoc, ← id_tensorHom v s, h]
    simp [unitScalar, tensorHom_def', unitors_inv_equal]
  rw [← cancel_mono (ν.hom ▷ x ≫ θx.hom)]
  simp only [Category.assoc] at e ⊢
  rw [e, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

end Squares

section Presented

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A) (hS : S.IsBrFus)

include hS

/-- The braiding reverse of an object of `BrFus`, as an object of it. -/
abbrev bopObj (X : S.Obj) : S.Obj :=
  ⟨X.1.bop, obj_bop_of_isBrFus hS X.2⟩

/-- The point of an object as a labelled morphism. -/
noncomputable abbrev pointLabel (X : S.Obj) :
    objLabel P ⟨BrTensCat.vect k, S.obj_vect⟩ ⟶ objLabel P X :=
  arrLabel P (X := ⟨BrTensCat.vect k, S.obj_vect⟩) ⟨algBack (point X.1), one_point hS X⟩

/-- The copoint of an object as a labelled morphism. -/
noncomputable abbrev copointLabel (X : S.Obj) :
    objLabel P X ⟶ objLabel P ⟨BrTensCat.vect k, S.obj_vect⟩ :=
  arrLabel P (Y := ⟨BrTensCat.vect k, S.obj_vect⟩) ⟨algBack (copoint X.1), one_copoint hS X⟩

end Presented

end BraidedDualizability.Objects
