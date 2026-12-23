import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.SingleHomology

/-!
# A line and its shift

In the homotopy category of complexes of rational vector spaces, the line `ℚ` in degree `0` is not
zero and has no maps to its shift `ℚ[1]`, other than zero.
-/

open CategoryTheory Limits

namespace ComplementaryLemmas.ShiftedLine

/-- The complex with `ℚ` in degree `0`. -/
noncomputable abbrev complex : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  (HomologicalComplex.single _ _ 0).obj (ModuleCat.of ℚ ℚ)

/-- The line `ℚ` in degree `0`, up to homotopy. -/
noncomputable abbrev line : HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient _ _).obj complex

theorem not_isZero_line : ¬ IsZero line := fun h => by
  have h₁ := ((HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (.up ℤ) 0).map_isZero h).of_iso
    (((HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} ℚ) (.up ℤ) 0).app complex).trans
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of ℚ ℚ))).symm
  exact one_ne_zero (α := ℚ) congr(($(h₁.eq_of_src (𝟙 _) 0)).hom (1 : ℚ))

theorem not_isZero_shift : ¬ IsZero (line⟦(1 : ℤ)⟧) := fun h =>
  not_isZero_line ((IsZero.iff_id_eq_zero _).2
    ((shiftFunctor _ (1 : ℤ)).map_injective (h.eq_of_src _ _)))

theorem eq_zero (f : line ⟶ line⟦(1 : ℤ)⟧) : f = 0 := by
  let e := ((HomotopyCategory.quotient (ModuleCat.{0} ℚ) (.up ℤ)).commShiftIso (1 : ℤ)).app complex
  obtain ⟨g, hg⟩ := (HomotopyCategory.quotient _ _).map_surjective (f ≫ e.inv)
  have hX : IsZero ((complex⟦(1 : ℤ)⟧).X 0) := by
    rw [CochainComplex.shiftFunctor_obj_X']
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide)
  have h : g = 0 := HomologicalComplex.from_single_hom_ext (hX.eq_of_tgt _ _)
  rw [← cancel_mono e.inv, ← hg, h, Functor.map_zero, zero_comp]

end ComplementaryLemmas.ShiftedLine
