import Canon.Algebra.Homology.MatrixFactorization.Category
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

open CategoryTheory PowerSeries MatrixFactorization

noncomputable section

namespace HomotopyCategoryAtWZero

/-- `w = 0` is not a potential of `ℚ⟦x⟧`: the quotient of `ℚ⟦x⟧` by the ideal of the derivative
of `0` is not finite-dimensional over `ℚ`. Were it so, `ℚ⟦x⟧` would be an Artinian ring, in which
the non-zero-divisor `x` would be a unit; but `x` has constant coefficient `0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 18, prose).

Catalogue: qt-def-homotopy-category-of-matrix-factorizations. -/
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

/-- The factorization `ℚ⟦x⟧ --x--> ℚ⟦x⟧ --0--> ℚ⟦x⟧` of `w = 0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 19, prose).

Catalogue: qt-def-homotopy-category-of-matrix-factorizations. -/
abbrev xZero : MatrixFactorization.{0} ℚ⟦X⟧ 0 :=
  ⟨{ X₀ := ModuleCat.of ℚ⟦X⟧ ℚ⟦X⟧
     X₁ := ModuleCat.of ℚ⟦X⟧ ℚ⟦X⟧
     d₀ := (X : ℚ⟦X⟧) • LinearMap.id
     d₁ := 0
     d₁_comp_d₀ := by rw [zero_smul, LinearMap.zero_comp]
     d₀_comp_d₁ := by rw [zero_smul, LinearMap.comp_zero] },
    Module.Free.self ℚ⟦X⟧, Module.Free.self ℚ⟦X⟧⟩

/-- In HMF^all_0 over `ℚ⟦x⟧`: `x • 𝟙` on `ℚ⟦x⟧ --x--> ℚ⟦x⟧ --0--> ℚ⟦x⟧` is not zero in MF^all_0
but is homotopic to `0` and so has image `0`; the factorization is not a zero object (no homotopy
joins `𝟙` to `0`: at `1` it would give `1 = x h¹(1)`); and `w = 0` is not a potential. So the
homotopy relation and HMF^all_w are defined, and not trivial, at a `w` that the source's standing
assumption excludes.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 22, prose).
Catalogue: qt-def-homotopy-category-of-matrix-factorizations. -/
theorem homotopyCategory_xZero_of_not_potential :
    (X : ℚ⟦X⟧) • 𝟙 xZero ≠ 0 ∧ homotopic ((X : ℚ⟦X⟧) • 𝟙 xZero) 0 ∧
      (Quotient.functor homotopic).map ((X : ℚ⟦X⟧) • 𝟙 xZero) = 0 ∧
      ¬ Limits.IsZero ((Quotient.functor homotopic).obj xZero : HomotopyCategory ℚ⟦X⟧ 0) ∧
      ¬ Module.Finite ℚ (ℚ⟦X⟧ ⧸ Ideal.span {derivative ℚ (0 : ℚ⟦X⟧)}) := by
  have hX : homotopic ((X : ℚ⟦X⟧) • 𝟙 xZero) 0 :=
    ⟨{ h₀ := 0
       h₁ := LinearMap.id
       eq₀ := LinearMap.ext fun (a : ℚ⟦X⟧) =>
         show (X : ℚ⟦X⟧) • a - 0 = (X : ℚ⟦X⟧) • a + 0 by rw [sub_zero, add_zero]
       eq₁ := LinearMap.ext fun (a : ℚ⟦X⟧) =>
         show (X : ℚ⟦X⟧) • a - 0 = 0 + (X : ℚ⟦X⟧) • a by rw [sub_zero, zero_add] }⟩
  refine ⟨fun h => ?_, hX, ?_, ?_, not_finite_quotient_derivative_zero⟩
  · have e := congrArg (fun f : xZero ⟶ xZero => f.hom.f₀ (1 : ℚ⟦X⟧)) h
    change (X : ℚ⟦X⟧) • (1 : ℚ⟦X⟧) = 0 at e
    rw [smul_eq_mul, mul_one] at e
    exact X_ne_zero e
  · rw [← (Quotient.functor homotopic).map_zero xZero xZero]
    exact CategoryTheory.Quotient.sound _ hX
  · rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
      ← (Quotient.functor homotopic).map_zero xZero xZero, Quotient.functor_map_eq_iff]
    rintro ⟨H⟩
    let h₁ : ℚ⟦X⟧ →ₗ[ℚ⟦X⟧] ℚ⟦X⟧ := H.h₁
    have e : (1 : ℚ⟦X⟧) - 0 = h₁ ((X : ℚ⟦X⟧) • (1 : ℚ⟦X⟧)) + 0 :=
      LinearMap.congr_fun H.eq₀ (1 : ℚ⟦X⟧)
    rw [LinearMap.map_smul, smul_eq_mul, sub_zero, add_zero] at e
    have c := congrArg constantCoeff e
    simp at c

end HomotopyCategoryAtWZero
