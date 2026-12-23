import Canon.Algebra.Homology.MatrixFactorization.Category
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

open CategoryTheory PowerSeries MatrixFactorization

noncomputable section

namespace FiniteRankAtWZero

/-- `w = 0` is not a potential of `ℚ⟦x⟧`: the quotient of `ℚ⟦x⟧` by the ideal of the derivative
of `0` is not finite-dimensional over `ℚ`. Were it so, `ℚ⟦x⟧` would be an Artinian ring, in which
the non-zero-divisor `x` would be a unit; but `x` has constant coefficient `0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 18, prose).

Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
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

Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
abbrev xZero : MatrixFactorization.{0} ℚ⟦X⟧ 0 :=
  ⟨{ X₀ := ModuleCat.of ℚ⟦X⟧ ℚ⟦X⟧
     X₁ := ModuleCat.of ℚ⟦X⟧ ℚ⟦X⟧
     d₀ := (X : ℚ⟦X⟧) • LinearMap.id
     d₁ := 0
     d₁_comp_d₀ := by rw [zero_smul, LinearMap.zero_comp]
     d₀_comp_d₁ := by rw [zero_smul, LinearMap.comp_zero] },
    Module.Free.self ℚ⟦X⟧, Module.Free.self ℚ⟦X⟧⟩

/-- The factorization `ℚ⟦x⟧ --0--> ℚ⟦x⟧^(ℕ) --0--> ℚ⟦x⟧` of `w = 0`: `M⁰` free of rank one,
`M¹` free of countable rank.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 19, prose).

Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
abbrev mixed : MatrixFactorization.{0} ℚ⟦X⟧ 0 :=
  ⟨{ X₀ := ModuleCat.of ℚ⟦X⟧ ℚ⟦X⟧
     X₁ := ModuleCat.of ℚ⟦X⟧ (ℕ →₀ ℚ⟦X⟧)
     d₀ := 0
     d₁ := 0
     d₁_comp_d₀ := by rw [zero_smul, LinearMap.zero_comp]
     d₀_comp_d₁ := by rw [zero_smul, LinearMap.zero_comp] },
    Module.Free.self ℚ⟦X⟧, (inferInstance : Module.Free ℚ⟦X⟧ (ℕ →₀ ℚ⟦X⟧))⟩

/-- Over `ℚ⟦x⟧` and at `w = 0`: `ℚ⟦x⟧ --x--> ℚ⟦x⟧ --0--> ℚ⟦x⟧` is of finite rank and, as an object
of HMF'_0, not a zero object (no homotopy joins `𝟙` to `0`: at `1` it would give `1 = x h¹(1)`);
`ℚ⟦x⟧ --0--> ℚ⟦x⟧^(ℕ) --0--> ℚ⟦x⟧` is not of finite rank although `M⁰ = ℚ⟦x⟧` is finitely
generated; and `w = 0` is not a potential. So `IsFiniteRank` and HMF'_w are defined, and not
trivial, at a `w` that the source's standing assumption excludes.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem finiteRank_xZero_of_not_potential :
    ∃ hx : IsFiniteRank xZero,
      ¬ Limits.IsZero (⟨(Quotient.functor homotopic).obj xZero, hx⟩ :
        FiniteRankHomotopyCategory ℚ⟦X⟧ 0) ∧
      ¬ IsFiniteRank mixed ∧
      ¬ Module.Finite ℚ (ℚ⟦X⟧ ⧸ Ideal.span {derivative ℚ (0 : ℚ⟦X⟧)}) := by
  refine ⟨⟨Module.Finite.self ℚ⟦X⟧, Module.Finite.self ℚ⟦X⟧⟩, fun hz => ?_, ?_,
    not_finite_quotient_derivative_zero⟩
  · have e := congrArg (fun f => f.hom) ((Limits.IsZero.iff_id_eq_zero _).1 hz)
    change 𝟙 ((Quotient.functor homotopic).obj xZero) = 0 at e
    rw [← CategoryTheory.Functor.map_id,
      ← (Quotient.functor homotopic).map_zero xZero xZero, Quotient.functor_map_eq_iff] at e
    obtain ⟨H⟩ := e
    let h₁ : ℚ⟦X⟧ →ₗ[ℚ⟦X⟧] ℚ⟦X⟧ := H.h₁
    have e' : (1 : ℚ⟦X⟧) - 0 = h₁ ((X : ℚ⟦X⟧) • (1 : ℚ⟦X⟧)) + 0 :=
      LinearMap.congr_fun H.eq₀ (1 : ℚ⟦X⟧)
    rw [LinearMap.map_smul, smul_eq_mul, sub_zero, add_zero] at e'
    have c := congrArg constantCoeff e'
    simp at c
  · rintro ⟨-, h₁⟩
    have : Module.Finite ℚ⟦X⟧ (ℕ →₀ ℚ⟦X⟧) := h₁
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ⟦X⟧) (ι := ℕ))
    exact not_finite ℕ

end FiniteRankAtWZero
