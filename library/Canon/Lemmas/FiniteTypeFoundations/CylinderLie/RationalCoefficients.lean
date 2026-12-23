import Canon.FiniteTypeFoundations.CylinderLie.Homology
import Canon.Lemmas.SingularHomology.RationalRank
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Rational homology of the standard surface

`FiniteTypeFoundations.CylinderLie.RationalHomology g` is the tensor product of `ℚ` with the
integral homology of `F_g`. It is the singular homology of `F_g` with rational coefficients: the
change of coefficients identifies the two.
-/

open AlgebraicTopology CategoryTheory
open scoped TensorProduct

namespace FiniteTypeFoundations.CylinderLie

/-- The space `H_ℚ` is the singular homology of `F_g` with coefficients in `ℚ`: there is exactly
one isomorphism over `ℚ` that takes `1 ⊗ c`, for an integral class `c`, to the class of the same
cycles with rational coefficients. -/
theorem RationalHomology.existsUnique_linearEquiv_singularHomology (g : ℕ) :
    ∃! e : RationalHomology g ≃ₗ[ℚ]
        (singularHomologyB ℚ 1).obj (TopCat.of (standardSurface g)),
      ∀ c : firstHomology (standardSurface g),
        e ((1 : ℚ) ⊗ₜ[ℤ] c) = homologyIntToRat (standardSurface g) 1 c := by
  have hb := (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).1
    (isLocalizedModule_homologyIntToRat (standardSurface g) 1)
  have h1 : ∀ c, hb.equiv ((1 : ℚ) ⊗ₜ[ℤ] c) = homologyIntToRat (standardSurface g) 1 c :=
    fun c => (hb.equiv_tmul 1 c).trans (one_smul _ _)
  refine ⟨hb.equiv, h1, fun e he => LinearEquiv.toLinearMap_injective ?_⟩
  refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
  exact LinearMap.ext fun c => (he c).trans (h1 c).symm

end FiniteTypeFoundations.CylinderLie
