/-
The two embeddings of a braided category into its Drinfeld centre, compared on one object.
-/
import Canon.TensorCat.Centralizer
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# Where the two embeddings into the Drinfeld centre agree

For a braided monoidal category `C` the objects `(X, c_{X,–})` and `(X, c_{–,X}⁻¹)` of the
Drinfeld centre, the images of `X` under `ofBraided C` and `ofReverseBraided C`, are isomorphic
exactly when `X` is transparent.

## Main results

* `TensorCat.DrinfeldCenter.nonempty_iso_iff_mugerCenter`: the two images of `X` are isomorphic
  if and only if `X` lies in the Müger centre.
* `TensorCat.objUnitTensorIso`, `TensorCat.tensorObjUnitIso`: tensoring with the image of the
  unit object under a monoidal functor does nothing.
* `TensorCat.DrinfeldCenter.mugerCenter_of_iso_tensor`: if `(X, c_{X,–}) ⊗ (𝟙, c_{–,𝟙}⁻¹)` and
  `(𝟙, c_{𝟙,–}) ⊗ (X, c_{–,X}⁻¹)` are isomorphic then `X` is transparent.
* `TensorCat.VecG.not_mugerCenter_semion`: the non-trivial object of the semion category is
  not transparent.
* `TensorCat.VecG.subsingleton_hom_single_unit`: in graded vector spaces there are no non-zero
  morphisms from the line of a degree other than `1` to the unit object.
* `TensorCat.DrinfeldCenter.nonempty_iso_tensor_of_mugerCenter`: the converse of the third
  result.
-/

universe u v

namespace TensorCat

open CategoryTheory MonoidalCategory

section UnitObject

variable {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*} [Category* D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- Tensoring on the left with the image of the unit object under a monoidal functor does
nothing. -/
noncomputable def objUnitTensorIso (Z : D) : F.obj (𝟙_ C) ⊗ Z ≅ Z :=
  whiskerRightIso (Functor.Monoidal.εIso F).symm Z ≪≫ λ_ Z

/-- Tensoring on the right with the image of the unit object under a monoidal functor does
nothing. -/
noncomputable def tensorObjUnitIso (Z : D) : Z ⊗ F.obj (𝟙_ C) ≅ Z :=
  whiskerLeftIso Z (Functor.Monoidal.εIso F).symm ≪≫ ρ_ Z

end UnitObject

namespace DrinfeldCenter

variable {C : Type v} [Category.{u} C] [MonoidalCategory C] [BraidedCategory C]

/-- If the images of `X` under the two embeddings into the Drinfeld centre are isomorphic,
then `X` is transparent: an isomorphism commutes with the half-braidings `c_{X,U}` and
`c_{U,X}⁻¹`, and it is natural for the braiding. -/
theorem mugerCenter_of_iso {X : C} (e : (ofBraided C).obj X ≅ (ofReverseBraided C).obj X) :
    mugerCenter C X := by
  intro U _
  let g : X ⟶ X := (forget C).map e.inv
  have hg : IsIso g := inferInstanceAs (IsIso ((forget C).map e.inv))
  have h1 : g ▷ U ≫ (β_ X U).hom = (β_ U X).inv ≫ U ◁ g := halfBraiding_comm e.inv U
  rw [BraidedCategory.braiding_naturality_left] at h1
  have h3 : (β_ X U).hom = (β_ U X).inv := (cancel_mono (U ◁ g)).mp h1
  change (β_ X U).hom ≫ (β_ U X).hom = 𝟙 (X ⊗ U)
  rw [h3, Iso.inv_hom_id]

/-- The images of a transparent object under the two embeddings into the Drinfeld centre are
isomorphic: the identity of the object commutes with the two half-braidings. -/
theorem nonempty_iso_of_mugerCenter {X : C} (h : mugerCenter C X) :
    Nonempty ((ofBraided C).obj X ≅ (ofReverseBraided C).obj X) := by
  have comm : ∀ U : C, 𝟙 X ▷ U ≫ (halfBraiding ((ofReverseBraided C).obj X) U).hom =
      (halfBraiding ((ofBraided C).obj X) U).hom ≫ U ◁ 𝟙 X := fun U => by
    change 𝟙 X ▷ U ≫ (β_ U X).inv = (β_ X U).hom ≫ U ◁ 𝟙 X
    rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact ((Iso.comp_hom_eq_id _).mp (h U trivial)).symm
  let f : (ofBraided C).obj X ⟶ (ofReverseBraided C).obj X :=
    homMk (X := (ofBraided C).obj X) (Y := (ofReverseBraided C).obj X) (𝟙 X) comm
  have hf : IsIso ((forget C).map f) := by
    change IsIso (𝟙 X)
    infer_instance
  have : IsIso f := isIso_of_reflects_iso f (forget C)
  exact ⟨asIso f⟩

/-- The images of `X` under the two embeddings into the Drinfeld centre are isomorphic exactly
when `X` is transparent. -/
theorem nonempty_iso_iff_mugerCenter (X : C) :
    Nonempty ((ofBraided C).obj X ≅ (ofReverseBraided C).obj X) ↔ mugerCenter C X :=
  ⟨fun ⟨e⟩ => mugerCenter_of_iso e, nonempty_iso_of_mugerCenter⟩

/-- If the objects `(X, c_{X,–}) ⊗ (𝟙, c_{–,𝟙}⁻¹)` and `(𝟙, c_{𝟙,–}) ⊗ (X, c_{–,X}⁻¹)` of the
Drinfeld centre are isomorphic, then `X` is transparent. -/
theorem mugerCenter_of_iso_tensor {X : C}
    (e : (ofBraided C).obj X ⊗ (ofReverseBraided C).obj (𝟙_ C) ≅
      (ofBraided C).obj (𝟙_ C) ⊗ (ofReverseBraided C).obj X) : mugerCenter C X :=
  mugerCenter_of_iso ((tensorObjUnitIso (ofReverseBraided C) _).symm ≪≫ e ≪≫
    objUnitTensorIso (ofBraided C) _)

/-- For a transparent object `X` the objects `(X, c_{X,–}) ⊗ (𝟙, c_{–,𝟙}⁻¹)` and
`(𝟙, c_{𝟙,–}) ⊗ (X, c_{–,X}⁻¹)` of the Drinfeld centre are isomorphic. -/
theorem nonempty_iso_tensor_of_mugerCenter {X : C} (h : mugerCenter C X) :
    Nonempty ((ofBraided C).obj X ⊗ (ofReverseBraided C).obj (𝟙_ C) ≅
      (ofBraided C).obj (𝟙_ C) ⊗ (ofReverseBraided C).obj X) := by
  obtain ⟨e⟩ := nonempty_iso_of_mugerCenter h
  exact ⟨tensorObjUnitIso (ofReverseBraided C) _ ≪≫ e ≪≫
    (objUnitTensorIso (ofBraided C) _).symm⟩

end DrinfeldCenter

namespace VecG

open groupCohomology

/-- The non-trivial object of the semion category is not transparent: its double braiding with
itself is `-1`. -/
theorem not_mugerCenter_semion :
    ¬ mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
      (single ℂ (mulAbelianCocycles₃.toCocycle semion) genTwo) := by
  rw [mugerCenter_iff]
  intro h
  have h1 := congrArg Units.val (h PUnit.unit genTwo)
  change ((semion.1.2 genTwo genTwo * semion.1.2 genTwo genTwo : ℂˣ) : ℂ) = 1 at h1
  rw [semion_braid, if_pos ⟨rfl, rfl⟩] at h1
  simp [imagUnit] at h1
  norm_num at h1

section Hom

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- In graded vector spaces there are no non-zero morphisms from the line of a degree other
than `1` to the unit object, which is the line of degree `1`. -/
theorem subsingleton_hom_single_unit {g : G} (hg : g ≠ 1) :
    Subsingleton (single k ω g ⟶ 𝟙_ (VecG k ω)) :=
  ⟨fun f f' => hom_ext fun i j =>
    (mat_eq_zero (Y := 𝟙_ (VecG k ω)) f (i := i) (j := j) hg).trans
      (mat_eq_zero (Y := 𝟙_ (VecG k ω)) f' (i := i) (j := j) hg).symm⟩

/-- The identity of the unit object of graded vector spaces over a non-trivial ring is not
zero. -/
theorem id_tensorUnit_ne_zero [Nontrivial k] : 𝟙 (𝟙_ (VecG k ω)) ≠ 0 :=
  id_single_ne_zero (k := k) (ω := ω) 1

end Hom

end VecG

end TensorCat
