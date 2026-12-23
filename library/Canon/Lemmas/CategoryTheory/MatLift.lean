/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Preadditive/Mat.lean
  Copyright (c) 2021 Kim Morrison. Authors: Kim Morrison
-/
/-
The extension of an additive functor to the additive envelope, for a target in any universes.
-/
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Extending an additive functor to the additive envelope

Mathlib's `Mat_.lift` extends an additive functor `F : C ⥤ D` into a category with finite
biproducts to the additive envelope `Mat_ C`, for `D` in the universes of `C`. A linear category
and its additive envelope need not share their universes with the target of a functor, so the
extension is made here for `D` in any universes.

* `CategoryTheory.Mat_.lift'`: the extension `Mat_ C ⥤ D`; it is `Mat_.lift` when the universes
  agree (`Mat_.lift'_eq_lift`).
* The extension is additive, faithful when `F` is and full when `F` is.
* `CategoryTheory.Mat_.embeddingLift'Iso`: the extension restricts to `F` on `C`.
-/

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Mat_

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] [HasFiniteBiproducts D]

attribute [local simp] biproduct.lift_desc in
/-- An additive functor `C ⥤ D` to a category with finite biproducts extends to the additive
envelope `Mat_ C`: a family goes to the direct sum of its images and a matrix of morphisms to
the matrix of their images. This is Mathlib's `Mat_.lift`, for `D` in any universes. -/
@[simps]
noncomputable def lift' (F : C ⥤ D) [F.Additive] : Mat_ C ⥤ D where
  obj X := ⨁ fun i => F.obj (X.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id X := by
    ext i j
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- `Mat_.lift'` is `Mat_.lift` when the universes agree. -/
theorem lift'_eq_lift {D : Type u₁} [Category.{v₁} D] [Preadditive D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] : lift' F = lift F :=
  rfl

/-- The extension `Mat_.lift' F` of an additive functor to the additive envelope is additive. -/
instance lift'_additive (F : C ⥤ D) [F.Additive] : (lift' F).Additive where
  map_add {M N f g} := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    change (biproduct.ι _ i ≫ biproduct.matrix fun i j => F.map ((f + g) i j)) ≫
        biproduct.π _ j =
      (biproduct.ι _ i ≫ ((biproduct.matrix fun i j => F.map (f i j)) +
        biproduct.matrix fun i j => F.map (g i j))) ≫ biproduct.π _ j
    rw [Preadditive.comp_add, Preadditive.add_comp, biproduct.ι_matrix, biproduct.ι_matrix,
      biproduct.ι_matrix, biproduct.lift_π, biproduct.lift_π, biproduct.lift_π]
    exact F.map_add

/-- The extension of a faithful functor to the additive envelope is faithful. -/
instance lift'_faithful (F : C ⥤ D) [F.Additive] [F.Faithful] : (lift' F).Faithful where
  map_injective {M N f g} h := by
    ext i j
    apply F.map_injective
    rw [lift'_map, lift'_map] at h
    have := congrArg (fun φ => biproduct.components φ i j) h
    simpa only [biproduct.matrix_components] using this

/-- The extension of a full functor to the additive envelope is full. -/
instance lift'_full (F : C ⥤ D) [F.Additive] [F.Full] : (lift' F).Full where
  map_surjective {M N} h := by
    let h' : (⨁ fun i => F.obj (M.X i)) ⟶ ⨁ fun j => F.obj (N.X j) := h
    refine ⟨(fun i j => F.preimage (biproduct.components h' i j) : M ⟶ N), ?_⟩
    change (biproduct.matrix fun i j => F.map (F.preimage (biproduct.components h' i j))) = h'
    simp only [Functor.map_preimage]
    exact biproduct.components_matrix h'

/-- The extension to the additive envelope restricts to the functor on the one-member
families. -/
noncomputable def embeddingLift'Iso (F : C ⥤ D) [F.Additive] : embedding C ⋙ lift' F ≅ F :=
  NatIso.ofComponents
    (fun X =>
      ({ hom := biproduct.desc fun _ => 𝟙 (F.obj X)
         inv := biproduct.lift fun _ => 𝟙 (F.obj X)
         hom_inv_id := by
           refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
           cases i
           cases j
           simp
         inv_hom_id := by
           rw [biproduct.lift_desc]
           simp } : (⨁ fun _ : PUnit.{1} => F.obj X) ≅ F.obj X))
    (fun {X Y} f => by
      change (biproduct.matrix fun (_ _ : PUnit.{1}) => F.map f) ≫
          (biproduct.desc fun _ => 𝟙 (F.obj Y)) = (biproduct.desc fun _ => 𝟙 (F.obj X)) ≫ F.map f
      refine biproduct.hom_ext' _ _ fun i => ?_
      rw [biproduct.ι_matrix_assoc, biproduct.lift_desc, biproduct.ι_desc_assoc]
      simp)

end CategoryTheory.Mat_
