import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Inverse
import Canon.AlgebraicTopology.CharacteristicClass.FormalSum

universe u

open PowerSeries

namespace CharacteristicClassFormalSumSanity

section General

variable {A R : Type*} [CommRing A] [Ring R] [Algebra A R] (𝒜 : ℕ → Submodule A R)
  [SetLike.GradedMonoid 𝒜]

/-- Every `a ∈ Â*` with leading term `1` is a unit of `Â*` lying in the group of elements
`1 + a₁ + a₂ + ⋯`: the group is the whole set of such formal sums.
Catalogue: ht-con-the-group-of-elements-1-a-1-a-2-in. -/
theorem exists_mem_formalSumsPrincipalUnits (a : GradedAlgebra.formalSums 𝒜)
    (ha : constantCoeff (a : R⟦X⟧) = 1) :
    ∃ u ∈ GradedAlgebra.formalSumsPrincipalUnits 𝒜, (u : GradedAlgebra.formalSums 𝒜) = a := by
  have hc : constantCoeff (a : R⟦X⟧) = ((1 : Rˣ) : R) := by rw [ha, Units.val_one]
  have hψ : invOfUnit (a : R⟦X⟧) 1 ∈ GradedAlgebra.formalSums 𝒜 := by
    intro n
    refine Nat.strong_induction_on n fun n ih => ?_
    rw [coeff_invOfUnit]
    split_ifs with h
    · subst h
      simpa using SetLike.one_mem_graded 𝒜
    · simp only [inv_one, Units.val_one, neg_mul, one_mul]
      refine neg_mem (Submodule.sum_mem _ fun p hp => ?_)
      split_ifs with hlt
      · have hm := SetLike.mul_mem_graded (a.2 p.1) (ih p.2 hlt)
        rwa [Finset.mem_antidiagonal.1 hp] at hm
      · exact zero_mem _
  exact ⟨⟨a, ⟨_, hψ⟩, Subtype.ext (mul_invOfUnit _ 1 hc), Subtype.ext (invOfUnit_mul _ 1 hc)⟩,
    ha, rfl⟩

end General

section Polynomial

/-- The degree-`1` slot of a formal sum cannot hold `1 ∈ A⁰`: the series `X` is not in `Â*` for
`A* = ℚ[x]` graded by degree.
Catalogue: ht-con-the-ring-of-formal-sums-in-a-graded-a-algebra. -/
theorem X_not_mem_formalSums :
    (X : (MvPolynomial (Fin 1) ℚ)⟦X⟧) ∉
      GradedAlgebra.formalSums (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) := by
  intro h
  have h1 : coeff 1 (X : (MvPolynomial (Fin 1) ℚ)⟦X⟧) ∈
      MvPolynomial.homogeneousSubmodule (Fin 1) ℚ 1 := h 1
  rw [coeff_one_X, MvPolynomial.mem_homogeneousSubmodule] at h1
  exact one_ne_zero (h1.inj_right (MvPolynomial.isHomogeneous_one (Fin 1) ℚ) one_ne_zero)

/-- Formal sums may be infinite: `1 + x + x² + ⋯` is in `Â*` for `A* = ℚ[x]`.
Catalogue: ht-con-the-ring-of-formal-sums-in-a-graded-a-algebra. -/
theorem mk_pow_mem_formalSums :
    mk (fun n => (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ n) ∈
      GradedAlgebra.formalSums (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) := by
  intro n
  show coeff n (mk fun n => (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ n) ∈
    MvPolynomial.homogeneousSubmodule (Fin 1) ℚ n
  rw [coeff_mk, MvPolynomial.mem_homogeneousSubmodule]
  simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 1)).pow n

/-- The unit `2 = 2 + 0 + 0 + ⋯` of `Â*` (for `A* = ℚ[x]`) is not of the form `1 + a₁ + a₂ + ⋯`.
Catalogue: ht-con-the-group-of-elements-1-a-1-a-2-in. -/
theorem two_not_mem_formalSumsPrincipalUnits :
    Units.map (algebraMap ℚ (GradedAlgebra.formalSums
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ))).toMonoidHom (Units.mk0 2 two_ne_zero) ∉
      GradedAlgebra.formalSumsPrincipalUnits (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) := by
  intro h
  have h2 : constantCoeff (C (MvPolynomial.C (2 : ℚ)) : (MvPolynomial (Fin 1) ℚ)⟦X⟧) = 1 := h
  rw [constantCoeff_C, ← MvPolynomial.C_1, MvPolynomial.C_inj] at h2
  norm_num at h2

end Polynomial

end CharacteristicClassFormalSumSanity
