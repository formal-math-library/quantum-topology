import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Nilpotent shifted endomorphisms with cones in a thick subcategory

If the cone of each of two shifted maps lies in a thick subcategory, so does the cone of their
composite; if moreover such a map vanishes, both ends lie in the subcategory. Applied to a class of
degree two, this is how vanishing of singular support forces perfectness.

* `prop_of_trW_zero`: the ends of a zero morphism with cone in `P` satisfy `P`.
* `trW_shiftedHom_comp`: shifted maps with cone in `P` compose.
* `prop_of_trW_of_shiftedHom_comp_eq_zero`: composable shifted maps with cones in `P` and
  vanishing composite start at an object of `P`.
-/

open CategoryTheory Category Limits Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)
  [P.IsStableUnderRetracts]

/-- If the zero map `X ⟶ Y` has a cone in `P`, the target satisfies `P`. -/
theorem prop_target_of_trW_zero {X Y : C} (h : P.trW (0 : X ⟶ Y)) : P Y := by
  obtain ⟨Z, g, h, hT, hZ⟩ := h
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (𝟙 Y) zero_comp
  exact P.prop_of_retract { i := g, r := r, retract := hr.symm } hZ

/-- If the zero map `X ⟶ Y` has a cone in `P`, the source satisfies `P`. -/
theorem prop_of_trW_zero [P.IsStableUnderShift ℤ] {X Y : C} (h : P.trW (0 : X ⟶ Y)) : P X := by
  obtain ⟨Z, g, h, hT, hZ⟩ := h
  obtain ⟨i, hi⟩ := Triangle.coyoneda_exact₁ _ hT (𝟙 (X⟦(1 : ℤ)⟧))
    ((id_comp _).trans (Functor.map_zero _ _ _))
  exact (P.prop_shift_iff_of_isStableUnderShift X 1).1
    (P.prop_of_retract { i := i, r := h, retract := hi.symm } hZ)

variable [IsTriangulated C] [P.IsTriangulated]

omit [P.IsStableUnderRetracts] in
/-- Shifted maps whose cones satisfy `P` compose to a shifted map of the same kind. -/
theorem trW_shiftedHom_comp {X Y Z : C} {a b c : ℤ} {f : ShiftedHom X Y a}
    {g : ShiftedHom Y Z b} (hf : P.trW f) (hg : P.trW g) (h : b + a = c) :
    P.trW (f.comp g h) :=
  P.trW.comp_mem _ _ hf (P.trW.comp_mem _ _ (hg.shift a) (P.trW_of_isIso _))

/-- If shifted maps with cones in `P` have zero composite, their first object satisfies `P`. -/
theorem prop_of_trW_of_shiftedHom_comp_eq_zero {X Y Z : C} {a b c : ℤ} {f : ShiftedHom X Y a}
    {g : ShiftedHom Y Z b} (hf : P.trW f) (hg : P.trW g) (h : b + a = c)
    (h₀ : f.comp g h = 0) : P X :=
  P.prop_of_trW_zero (h₀ ▸ P.trW_shiftedHom_comp hf hg h)

end CategoryTheory.ObjectProperty
