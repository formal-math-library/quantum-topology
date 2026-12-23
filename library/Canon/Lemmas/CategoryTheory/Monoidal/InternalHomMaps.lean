import Canon.Lemmas.CategoryTheory.Monoidal.InternalDual

/-!
# Maps to the image of an internal Hom

Let `F` be a monoidal functor between closed monoidal categories. The comparison from the image of
an internal Hom to the internal Hom of the images is studied through the maps from an object `N`,
with a map `η` from `N` to a value of `F`.

## Main results

* `CategoryTheory.MonoidalClosed.bijective_comp_internalHomComparison`: the comparison is bijective
  on the maps from `N`, if `η` and its tensor products are universal.
* `CategoryTheory.MonoidalClosed.bijective_whiskerLeft_of_whiskerRight`: the tensor products on the
  left and on the right.
* `CategoryTheory.MonoidalClosed.nonempty_obj_dual_iso`: the image of a dual.
-/

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal

namespace CategoryTheory.MonoidalClosed

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} {K W P : C} {N : D} (η : N ⟶ F.obj P)

/-- Let the maps from `P` and from `K ⊗ P` be those from `N` and from `F K ⊗ N` to the values of a
monoidal functor `F`. Then the comparison of internal Homs is bijective on the maps from `N`. -/
theorem bijective_comp_internalHomComparison [MonoidalClosed C] [MonoidalClosed D] [F.LaxMonoidal]
    (h₁ : Function.Bijective fun g : P ⟶ (ihom K).obj W ↦ η ≫ F.map g)
    (h₂ : Function.Bijective fun t : K ⊗ P ⟶ W ↦ (F.obj K ◁ η ≫ μ F K P) ≫ F.map t) :
    Function.Bijective fun φ : N ⟶ F.obj ((ihom K).obj W) ↦
      φ ≫ (internalHomComparison F W).app (op K) := by
  have key (g : P ⟶ (ihom K).obj W) :
      (F.obj K ◁ η ≫ μ F K P) ≫ F.map (uncurry g) =
        uncurry ((η ≫ F.map g) ≫ (internalHomComparison F W).app (op K)) := by
    change _ = uncurry ((η ≫ F.map g) ≫ curry (μ F K _ ≫ F.map ((ihom.ev K).app W)))
    rw [Category.assoc, uncurry_natural_left, uncurry_curry, uncurry_eq, F.map_comp,
      MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc]
  exact (Function.Bijective.of_comp_iff _ h₁).1 ((Function.Bijective.of_comp_iff'
    ((ihom.adjunction (F.obj K)).homEquiv _ _).symm.bijective _).1
      ((congrArg Function.Bijective (funext key)).mp
        (h₂.comp ((ihom.adjunction K).homEquiv _ _).symm.bijective)))

/-- For a braided functor, the tensor products on the left and on the right are universal for the
same maps. -/
theorem bijective_whiskerLeft_of_whiskerRight [BraidedCategory C] [BraidedCategory D] [F.Braided]
    (h : Function.Bijective fun t : P ⊗ K ⟶ W ↦ (η ▷ F.obj K ≫ μ F P K) ≫ F.map t) :
    Function.Bijective fun t : K ⊗ P ⟶ W ↦ (F.obj K ◁ η ≫ μ F K P) ≫ F.map t := by
  have key (t : K ⊗ P ⟶ W) : (F.obj K ◁ η ≫ μ F K P) ≫ F.map t =
      (β_ N (F.obj K)).inv ≫ (η ▷ F.obj K ≫ μ F P K) ≫ F.map ((β_ P K).hom ≫ t) := by
    rw [F.map_comp, Category.assoc, Category.assoc, Functor.LaxBraided.braided_assoc,
      BraidedCategory.braiding_naturality_left_assoc, Iso.inv_hom_id_assoc]
  exact (congrArg Function.Bijective (funext key)).mpr
    ((β_ N (F.obj K)).homFromEquiv.bijective.comp
      (h.comp (β_ P K).symm.homFromEquiv.bijective))

/-- If the comparison of internal Homs to the unit is an isomorphism, then a monoidal functor takes
the dual of an object to the dual of its image. -/
theorem nonempty_obj_dual_iso [MonoidalClosed C] [MonoidalClosed D] [F.Monoidal]
    (h : IsIso ((internalHomComparison F (𝟙_ C)).app (op K))) :
    Nonempty (F.obj ((internalHom.flip.obj (𝟙_ C)).obj (op K)) ≅
      (internalHom.flip.obj (𝟙_ D)).obj (op (F.obj K))) :=
  ⟨asIso ((internalHomComparison F (𝟙_ C)).app (op K)) ≪≫
    (ihom _).mapIso (Functor.Monoidal.εIso F).symm⟩

end CategoryTheory.MonoidalClosed
