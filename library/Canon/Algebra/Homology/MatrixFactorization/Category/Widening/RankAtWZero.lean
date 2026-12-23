import Canon.Algebra.Homology.MatrixFactorization.Category
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

open CategoryTheory PowerSeries

noncomputable section

namespace RankAtWZero

/-- `w = 0` is not a potential of `ℚ⟦x⟧`: the quotient of `ℚ⟦x⟧` by the ideal of the derivative
of `0` is not finite-dimensional over `ℚ`. Were it so, `ℚ⟦x⟧` would be an Artinian ring, in which
the non-zero-divisor `x` would be a unit; but `x` has constant coefficient `0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 18, prose).

Catalogue: qt-def-rank-of-a-matrix-factorization. -/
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

/-- The factorization `ℚ⟦x⟧ --0--> ℚ⟦x⟧^(ℕ) --0--> ℚ⟦x⟧` of `w = 0`: `M⁰` free of rank one,
`M¹` free of countable rank, both differentials zero.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 19, prose).

Catalogue: qt-def-rank-of-a-matrix-factorization. -/
abbrev mixed : MatrixFactorization.{0} ℚ⟦X⟧ 0 :=
  ⟨{ X₀ := ModuleCat.of ℚ⟦X⟧ ℚ⟦X⟧
     X₁ := ModuleCat.of ℚ⟦X⟧ (ℕ →₀ ℚ⟦X⟧)
     d₀ := 0
     d₁ := 0
     d₁_comp_d₀ := by rw [zero_smul, LinearMap.zero_comp]
     d₀_comp_d₁ := by rw [zero_smul, LinearMap.zero_comp] },
    Module.Free.self ℚ⟦X⟧, (inferInstance : Module.Free ℚ⟦X⟧ (ℕ →₀ ℚ⟦X⟧))⟩

/-- At `ℚ⟦x⟧ --0--> ℚ⟦x⟧^(ℕ) --0--> ℚ⟦x⟧`, a factorization of `0`, the rank is `1` while
`rk M¹ = ℵ₀`; and `w = 0` is not a potential. So `rank` is defined at a factorization that the
source's standing assumption excludes, and there `rk M⁰ ≠ rk M¹`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 19, prose).
Catalogue: qt-def-rank-of-a-matrix-factorization. -/
theorem rank_mixed_of_not_potential :
    mixed.rank = 1 ∧ Module.rank ℚ⟦X⟧ mixed.obj.X₁ = Cardinal.aleph0 ∧
      ¬ Module.Finite ℚ (ℚ⟦X⟧ ⧸ Ideal.span {derivative ℚ (0 : ℚ⟦X⟧)}) :=
  ⟨Module.rank_self ℚ⟦X⟧,
    show Module.rank ℚ⟦X⟧ (ℕ →₀ ℚ⟦X⟧) = _ from
      (rank_finsupp_self' (R := ℚ⟦X⟧)).trans Cardinal.mk_nat,
    not_finite_quotient_derivative_zero⟩

/-- Inside the source's case: the factorization `ℚ⟦x⟧ --x--> ℚ⟦x⟧ --x--> ℚ⟦x⟧` of `x²` (that `x²` is
a potential is not proved here).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 19, prose).

Catalogue: qt-def-rank-of-a-matrix-factorization. -/
abbrev square : MatrixFactorization.{0} ℚ⟦X⟧ (X * X) :=
  ⟨{ X₀ := ModuleCat.of ℚ⟦X⟧ ℚ⟦X⟧
     X₁ := ModuleCat.of ℚ⟦X⟧ ℚ⟦X⟧
     d₀ := (X : ℚ⟦X⟧) • LinearMap.id
     d₁ := (X : ℚ⟦X⟧) • LinearMap.id
     d₁_comp_d₀ := by rw [LinearMap.smul_comp, LinearMap.id_comp, smul_smul]
     d₀_comp_d₁ := by rw [LinearMap.smul_comp, LinearMap.id_comp, smul_smul] },
    Module.Free.self ℚ⟦X⟧, Module.Free.self ℚ⟦X⟧⟩

/-- Inside the source's case: `ℚ⟦x⟧ --x--> ℚ⟦x⟧ --x--> ℚ⟦x⟧`, a factorization of `x²`, has rank `1`,
and there `rk M⁰ = rk M¹`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 19, prose).
Catalogue: qt-def-rank-of-a-matrix-factorization. -/
theorem rank_square : square.rank = 1 ∧ Module.rank ℚ⟦X⟧ square.obj.X₁ = 1 :=
  ⟨Module.rank_self ℚ⟦X⟧, Module.rank_self ℚ⟦X⟧⟩

end RankAtWZero
