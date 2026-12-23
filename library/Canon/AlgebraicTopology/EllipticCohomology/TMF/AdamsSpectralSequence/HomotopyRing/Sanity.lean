import Canon.AlgebraicTopology.EllipticCohomology.TMF.AdamsSpectralSequence.HomotopyRing

/-!
# The homotopy ring of a ring spectrum: examples

The unit of a ring spectrum is a left unit of its homotopy ring.
-/

namespace ComplementaryLemmas.HomotopyRingSanity

open CategoryTheory MonoidalCategory
open scoped MonObj

variable {C : Type*} [Category C] [HasShift C ℤ] [MonoidalCategory C]
  [∀ X : C, (tensorRight X).CommShift ℤ]

/-- The class of the unit `S → R` is a left unit of `π_*(R)`. -/
theorem one_homotopyProduct {R : C} [MonObj R] {n : ℤ} (y : (𝟙_ C)⟦n⟧ ⟶ R) :
    homotopyProduct (zero_add n) ((shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ η[R]) y = y := by
  rw [homotopyProduct, (tensorRight R).commShiftIso_zero ℤ]
  simp [shiftFunctorAdd'_add_zero]

end ComplementaryLemmas.HomotopyRingSanity
