import Canon.Lemmas.CategoryTheory.Triangulated.AlmostCompact
import Canon.Lemmas.CategoryTheory.Triangulated.FiniteValues
import Canon.Lemmas.CategoryTheory.Triangulated.SmallMaps

/-!
# Noetherian objects from maps to coproducts

Let `O` be a compact generator of a triangulated category without maps from its desuspensions, with
noetherian maps between its shifts.  An object that is compact for the class of objects bounded for
`O` has noetherian maps from the shifts of `O`, and an object without maps to objects in low degrees
is in high degrees.

## Main results

* `CategoryTheory.Triangulated.eq_zero_of_forall_degrees`
* `CategoryTheory.Triangulated.isNoetherian_of_factorsSumsIn`
-/

universe w v u

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated

open CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C] {O : C} (hO : factorsFiniteSums.{w} C O)
  (hdet : ∀ Z : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
  (hneg : ∀ n : ℤ, n < 0 → ∀ f : O⟦n⟧ ⟶ O, f = 0)

include hO hneg

/-- An object from which all maps to objects in low degrees are zero is in high degrees. -/
theorem eq_zero_of_forall_degrees {X : C} {l : ℤ}
    (hX : ∀ N : C, (∀ m ≥ l, ∀ f : O⟦m⟧ ⟶ N, f = 0) → ∀ f : X ⟶ N, f = 0) {m : ℤ} (hm : m < l)
    (f : O⟦m⟧ ⟶ X) : f = 0 := by
  obtain ⟨A, Z, a, b, c, hT, hA, hZ⟩ := exists_generated_triangle (fun _ : PUnit.{w + 1} => O⟦l⟧)
    (fun _ => (factorsFiniteSums.{w} C).le_shift l _ hO) X
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ hT f
    ((congrArg (f ≫ ·) (hX Z (orthogonalShifts_shift_iff.1 hZ) b)).trans comp_zero)
  exact (congrArg (· ≫ a) (eq_zero_of_generated hO hneg hA hm g)).trans zero_comp

variable [IsTriangulated C]

include hdet

/-- **Objects that are compact for the bounded objects** are noetherian. -/
theorem isNoetherian_of_factorsSumsIn
    (hOO : ∀ m n : ℤ, IsNoetherian (End (O⟦m⟧))ᵐᵒᵖ (O⟦m⟧ ⟶ O⟦n⟧)) {X : C}
    (hX : factorsSumsIn.{w} (fun N => ∃ b : ℤ, ∀ n, b < n → ∀ f : O⟦n⟧ ⟶ N, f = 0) X) (m : ℤ) :
    IsNoetherian (End (O⟦m⟧))ᵐᵒᵖ (O⟦m⟧ ⟶ X) := by
  have := preservesColimitsOfShape_smallMaps ((factorsFiniteSums.{w} C).le_shift m _ hO)
  let e : (O⟦m⟧ ⟶ O⟦m⟧) ≃ₗ[(End (O⟦m⟧))ᵐᵒᵖ] (End (O⟦m⟧))ᵐᵒᵖ :=
    { MulOpposite.opAddEquiv (α := End (O⟦m⟧)) with map_smul' := fun _ _ => rfl }
  have hR : IsNoetherianRing (End (O⟦m⟧))ᵐᵒᵖ :=
    have := hOO m m
    isNoetherian_of_linearEquiv e
  have : IsNoetherianRing (Shrink.{w} (End (O⟦m⟧))ᵐᵒᵖ) :=
    isNoetherianRing_of_ringEquiv _ (Shrink.ringEquiv _).symm
  have h0 {n : ℤ} (hn : m < n) : IsZero ((smallMaps.{w} (O⟦m⟧)).obj (O⟦n⟧)) :=
    have := subsingleton_of_forall_eq 0 fun f : O⟦m⟧ ⟶ O⟦n⟧ =>
      eq_zero_of_shift (hneg (m - n) (by lia)) f
    have := smallMapsEquiv.{w} (A := O⟦m⟧) (X := O⟦n⟧).toEquiv.subsingleton
    ModuleCat.isZero_of_subsingleton _
  have h : Module.Finite (End (O⟦m⟧))ᵐᵒᵖ (O⟦m⟧ ⟶ X) := finite_smallMaps_iff.1
    (finite_obj_of_factors (smallMaps.{w} (O⟦m⟧)) (fun _ : PUnit.{w + 1} => O) (fun _ => hO)
      (fun Z hZ => hdet Z (hZ ⟨⟩)) (fun _ n =>
        have := hOO m n
        finite_smallMaps_iff.2 inferInstance)
      fun Y h => hX Y ⟨m, fun n hn f => h _ (h0 hn) f⟩)
  exact isNoetherian_of_isNoetherianRing_of_finite _ _

end CategoryTheory.Triangulated
