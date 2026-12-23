import Canon.Algebra.Homology.MatrixFactorization.Category
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

open CategoryTheory PowerSeries

noncomputable section

namespace HomAtWZero

/-- `w = 0` is not a potential of `ℚ⟦x⟧`: the quotient of `ℚ⟦x⟧` by the ideal of the derivative
of `0` is not finite-dimensional over `ℚ`. Were it so, `ℚ⟦x⟧` would be an Artinian ring, in which
the non-zero-divisor `x` would be a unit; but `x` has constant coefficient `0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 18, prose).

Catalogue: qt-def-homomorphism-of-matrix-factorizations-hommf-m-n. -/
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

Catalogue: qt-def-homomorphism-of-matrix-factorizations-hommf-m-n. -/
abbrev zeroDiff : MatrixFactorization.{0} ℚ⟦X⟧ 0 :=
  ⟨{ X₀ := ModuleCat.of ℚ⟦X⟧ ℚ⟦X⟧
     X₁ := ModuleCat.of ℚ⟦X⟧ ℚ⟦X⟧
     d₀ := 0
     d₁ := 0
     d₁_comp_d₀ := by rw [zero_smul, LinearMap.zero_comp]
     d₀_comp_d₁ := by rw [zero_smul, LinearMap.zero_comp] },
    Module.Free.self ℚ⟦X⟧, Module.Free.self ℚ⟦X⟧⟩

/-- In `HomMF(M, M)` for `M = ℚ⟦x⟧ --0--> ℚ⟦x⟧ --0--> ℚ⟦x⟧`, a factorization of `0`, the pair
`(id, 0)` is a homomorphism, and `x • (id, 0)` has first component `x • id`; and `w = 0` is not a
potential. So the hom-sets are defined, with their `R`-module structure, at a factorization that
the source's standing assumption excludes.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 19, prose).
Catalogue: qt-def-homomorphism-of-matrix-factorizations-hommf-m-n. -/
theorem exists_hom_id_zero_of_not_potential :
    (∃ f : zeroDiff ⟶ zeroDiff, f.hom.f₀ = LinearMap.id ∧ f.hom.f₁ = 0 ∧
      ((X : ℚ⟦X⟧) • f).hom.f₀ = (X : ℚ⟦X⟧) • LinearMap.id) ∧
      ¬ Module.Finite ℚ (ℚ⟦X⟧ ⧸ Ideal.span {derivative ℚ (0 : ℚ⟦X⟧)}) :=
  ⟨⟨ObjectProperty.homMk ⟨LinearMap.id, 0, LinearMap.ext fun _ => rfl,
      LinearMap.ext fun _ => rfl⟩, rfl, rfl, rfl⟩,
    not_finite_quotient_derivative_zero⟩

end HomAtWZero
