/-
Khovanov's graded Frobenius systems of rank two, and their degree.
-/
import Canon.Lemmas.Checks.Khovanov.GradedSystems

/-!
# The systems `F₄` and `F₅`

Khovanov's two universal systems of rank two are graded Frobenius systems of degree `2`.  They are
given here by their structure maps and the degrees of their elements.

## Main results

* `Checks.SystemDegrees.eq_two_of_counit_eq_one`: a graded system with `ε X = 1` has degree `2`.
* `Checks.SystemDegrees.exists_gradedFrobeniusSystem`: the system `F₄`.
* `Checks.SystemDegrees.universalRankTwo_apply`: the system `F₅`.
-/

open KhovanovB TensorProduct Checks.GradedSystems
open scoped QuadraticAlgebra

namespace Checks.SystemDegrees

universe u v

variable {R : Type u} [CommRing R]

/-- A graded Frobenius system with an element `X` of degree `2` for which `ε X = 1` has degree
`2`. -/
theorem eq_two_of_counit_eq_one [Nontrivial R] {d : ℤ} (F : GradedFrobeniusSystem.{u, v} R d)
    {x : F.toSystem.carrier} (hx : x ∈ F.grading 2) (h : (Coalgebra.counit x : R) = 1) :
    d = 2 := by
  have h₁ := h ▸ F.counit_mem 2 x hx
  by_contra hd
  have h₀ := (((GradedModule.isInternal_addSubgroup_iff _).1 F.ringIsInternal).1.pairwiseDisjoint
    (show (2 - d : ℤ) ≠ 0 by omega)).le_bot ⟨h₁, F.ringGraded.one_mem⟩
  exact one_ne_zero h₀

/-- The elements of `R[X] / (X² - h X - t)` are the sums `r + s X`, in one way. -/
theorem existsUnique_eq_add_smul {h t : R} (a : QuadraticAlgebra R t h) :
    ∃! p : R × R, a = p.1 • 1 + p.2 • ω := by
  refine ⟨(a.re, a.im), by ext <;> simp, fun p hp => ?_⟩
  subst hp
  ext <;> simp

/-- **The system `F₄`** of elements `a`, `c`, `e`, `f`, `h`, `t` of a graded ring `R` is a graded
Frobenius system of degree `2`. -/
theorem exists_gradedFrobeniusSystem {𝒜 : ℤ → AddSubgroup R} [SetLike.GradedMonoid 𝒜]
    (h𝒜 : DirectSum.IsInternal 𝒜) {a c e f h t : R} (ha : a ∈ 𝒜 0) (hc : c ∈ 𝒜 (-2))
    (he : e ∈ 𝒜 (-2)) (hf : f ∈ 𝒜 0) (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (h1 : a * e - c * f = 0)
    (h2 : a * f + c * h * f - c * e * t = 1) :
    ∃ F : GradedFrobeniusSystem.{u, u} R 2, F.ringGrading = 𝒜 ∧ ∃ X ∈ F.grading 2,
      X * X = h • X + t • 1 ∧ (∀ x, ∃! p : R × R, x = p.1 • 1 + p.2 • X) ∧
      Coalgebra.counit (1 : F.toSystem.carrier) = -c ∧ Coalgebra.counit X = a ∧
      (Coalgebra.comul (1 : F.toSystem.carrier) : _ ⊗[R] _) =
        (e * t - h * f) • (1 ⊗ₜ 1) + e • (X ⊗ₜ X) + f • (1 ⊗ₜ X + X ⊗ₜ 1) ∧
      (Coalgebra.comul X : _ ⊗[R] _) =
        (f * t) • (1 ⊗ₜ 1) + (e * t) • (1 ⊗ₜ X + X ⊗ₜ 1) + (f + e * h) • (X ⊗ₜ X) :=
  ⟨gradedTwisted h𝒜 ha hc he hf hh ht h1 h2, rfl, (ω : QuadraticAlgebra R t h),
    ⟨by simp, by simpa using SetLike.one_mem_graded 𝒜⟩,
    QuadraticAlgebra.omega_mul_omega_eq_add.trans (add_comm _ _), existsUnique_eq_add_smul,
    gradedTwisted_apply h𝒜 ha hc he hf hh ht h1 h2⟩

/-- **The system `F₅`** is `universalRankTwo`. -/
theorem universalRankTwo_apply :
    universalH ∈ universalRankTwo.ringGrading 2 ∧ universalT ∈ universalRankTwo.ringGrading 4 ∧
    ∃ X ∈ universalRankTwo.grading 2, X * X = universalH • X + universalT • 1 ∧
      (∀ x, ∃! p : UniversalRing × UniversalRing, x = p.1 • 1 + p.2 • X) ∧
      Coalgebra.counit (1 : universalRankTwo.toSystem.carrier) = (0 : UniversalRing) ∧
      Coalgebra.counit X = (1 : UniversalRing) ∧
      (Coalgebra.comul (1 : universalRankTwo.toSystem.carrier) : _ ⊗[UniversalRing] _) =
        1 ⊗ₜ X + X ⊗ₜ 1 - universalH • (1 ⊗ₜ 1) ∧
      (Coalgebra.comul X : _ ⊗[UniversalRing] _) = X ⊗ₜ X + universalT • (1 ⊗ₜ 1) :=
  ⟨MvPolynomial.isWeightedHomogeneous_X ℤ _ _, MvPolynomial.isWeightedHomogeneous_X ℤ _ _,
    (ω : QuadraticAlgebra UniversalRing universalT universalH),
    ⟨by simp, by simpa using SetLike.one_mem_graded universalGrading⟩,
    QuadraticAlgebra.omega_mul_omega_eq_add.trans (add_comm _ _), existsUnique_eq_add_smul, rfl,
    rfl, rankTwoComul_one _ _, rankTwoComul_omega _ _⟩

end Checks.SystemDegrees
