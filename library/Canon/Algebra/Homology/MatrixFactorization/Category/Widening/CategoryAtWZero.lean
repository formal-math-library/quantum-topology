import Canon.Algebra.Homology.MatrixFactorization.Category
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

open CategoryTheory PowerSeries

noncomputable section

namespace CategoryAtWZero

/-- `w = 0` is not a potential of `ℚ⟦x⟧`: the quotient of `ℚ⟦x⟧` by the ideal of the derivative
of `0` is not finite-dimensional over `ℚ`. Were it so, `ℚ⟦x⟧` would be an Artinian ring, in which
the non-zero-divisor `x` would be a unit; but `x` has constant coefficient `0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 18, prose).

Catalogue: qt-con-the-category-mf-all-w-of-matrix-factorizations-of-w. -/
theorem not_finite_quotient_derivative_zero :
    ¬ Module.Finite ℚ (ℚ⟦X⟧ ⧸ Ideal.span {derivative ℚ (0 : ℚ⟦X⟧)}) := fun h => by
  have e : Ideal.span {derivative ℚ (0 : ℚ⟦X⟧)} = ⊥ := by
    rw [map_zero, Ideal.span_singleton_eq_bot]
  rw [e] at h
  have : IsArtinianRing (ℚ⟦X⟧ ⧸ (⊥ : Ideal ℚ⟦X⟧)) := IsArtinianRing.of_finite ℚ _
  have : IsArtinianRing ℚ⟦X⟧ := (RingEquiv.quotientBot ℚ⟦X⟧).isArtinianRing
  have hu : IsUnit (X : ℚ⟦X⟧) :=
    IsArtinianRing.isUnit_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero X_ne_zero)
  rw [isUnit_iff_constantCoeff, constantCoeff_X] at hu
  exact not_isUnit_zero hu

/-- The factorization `ℚ⟦x⟧ --0--> ℚ⟦x⟧ --0--> ℚ⟦x⟧` of `w = 0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 19, prose).

Catalogue: qt-con-the-category-mf-all-w-of-matrix-factorizations-of-w. -/
abbrev zeroDiff : MatrixFactorization.{0} ℚ⟦X⟧ 0 :=
  ⟨{ X₀ := ModuleCat.of ℚ⟦X⟧ ℚ⟦X⟧
     X₁ := ModuleCat.of ℚ⟦X⟧ ℚ⟦X⟧
     d₀ := 0
     d₁ := 0
     d₁_comp_d₀ := by rw [zero_smul, LinearMap.zero_comp]
     d₀_comp_d₁ := by rw [zero_smul, LinearMap.zero_comp] },
    Module.Free.self ℚ⟦X⟧, Module.Free.self ℚ⟦X⟧⟩

/-- In MF^all_0 over `ℚ⟦x⟧`, the endomorphism `𝟙 + x • 𝟙` of `ℚ⟦x⟧ --0--> ℚ⟦x⟧ --0--> ℚ⟦x⟧` is not
zero: its first component sends `1` to `1 + x`; and `w = 0` is not a potential. So the preadditive
and `R`-linear category MF^all_w is defined at a `w` that the source's standing assumption excludes.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 19, prose).
Catalogue: qt-con-the-category-mf-all-w-of-matrix-factorizations-of-w. -/
theorem id_add_smul_id_ne_zero_of_not_potential :
    𝟙 zeroDiff + (X : ℚ⟦X⟧) • 𝟙 zeroDiff ≠ 0 ∧
      ¬ Module.Finite ℚ (ℚ⟦X⟧ ⧸ Ideal.span {derivative ℚ (0 : ℚ⟦X⟧)}) := by
  refine ⟨fun h => ?_, not_finite_quotient_derivative_zero⟩
  have e := congrArg (fun f : zeroDiff ⟶ zeroDiff => f.hom.f₀ (1 : ℚ⟦X⟧)) h
  change (1 : ℚ⟦X⟧) + (X : ℚ⟦X⟧) • (1 : ℚ⟦X⟧) = 0 at e
  have c := congrArg constantCoeff e
  simp at c

end CategoryAtWZero
