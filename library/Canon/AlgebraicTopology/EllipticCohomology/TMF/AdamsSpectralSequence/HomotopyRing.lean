import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# The homotopy ring of a ring spectrum

The homotopy groups `π_n R = [Sⁿ, R]` of a ring spectrum `R` form a graded ring.

## Main definitions

* `ComplementaryLemmas.homotopyProduct`: the product of `π_* R`.
* `ComplementaryLemmas.HomotopyRingIso`: an isomorphism of `π_* R` with a given graded ring.
-/

universe u v w

open CategoryTheory MonoidalCategory
open scoped MonObj

noncomputable section

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [MonoidalCategory C]
  [∀ X : C, (tensorRight X).CommShift ℤ]

/-- The product `π_m(R) × π_n(R) → π_k(R)`, `m + n = k`, of a ring spectrum `R`. The class `x · y`
is the composite `Sᵏ = Σᵐ Sⁿ → Σᵐ R ≅ Sᵐ ⊗ R → R ⊗ R → R` of `Σᵐ y`, of `x ⊗ R` and of the
multiplication of `R`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 1.16. -/
def homotopyProduct {R : C} [MonObj R] {m n k : ℤ} (h : m + n = k) (x : (𝟙_ C)⟦m⟧ ⟶ R)
    (y : (𝟙_ C)⟦n⟧ ⟶ R) : (𝟙_ C)⟦k⟧ ⟶ R :=
  (shiftFunctorAdd' C n m k (by omega)).hom.app (𝟙_ C) ≫ y⟦m⟧' ≫ (λ_ R).inv⟦m⟧' ≫
    ((tensorRight R).commShiftIso m).inv.app (𝟙_ C) ≫ x ▷ R ≫ μ[R]

/-- An isomorphism of graded rings between the homotopy `π_*(R)` of a ring spectrum `R` and a ring
`A` with the homogeneous parts `𝒜 n`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 1.16. -/
structure HomotopyRingIso [Preadditive C] (R : C) [MonObj R] {A : Type w} [Ring A]
    (𝒜 : ℤ → AddSubgroup A) where
  /-- The isomorphism `π_n(R) ≅ Aₙ`. -/
  iso (n : ℤ) : ((𝟙_ C)⟦n⟧ ⟶ R) ≃+ 𝒜 n
  iso_one : (iso 0 ((shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ η[R]) : A) = 1
  iso_mul {m n k : ℤ} (h : m + n = k) (x : (𝟙_ C)⟦m⟧ ⟶ R) (y : (𝟙_ C)⟦n⟧ ⟶ R) :
    (iso k (homotopyProduct h x y) : A) = iso m x * iso n y

end ComplementaryLemmas

end
