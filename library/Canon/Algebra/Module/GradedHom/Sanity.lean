/-
Tests for graded homomorphisms of a given degree.
-/
import Canon.Algebra.Module.GradedHom
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests for graded homomorphisms of a given degree

The ring of Laurent polynomials over `ℚ`, graded by the exponent, is a graded ring and a graded
module over itself.  Multiplication by `T ^ i` is a graded homomorphism of degree `i` and of no
other degree, and multiplication by `1 + T` is not graded of any degree.  The identity has degree
zero, degrees add under composition, the condition is an inclusion of images, and the degree of
a homomorphism of graded modules is determined wherever the homomorphism does not vanish.
-/

namespace LinearMap.GradedHomSanity

open LaurentPolynomial AddMonoidAlgebra

variable {R M N P σM σN σP : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] [SetLike σM M] [SetLike σN N] [SetLike σP P]

/-- The identity is a graded homomorphism of degree zero. -/
theorem isGradedOfDegree_id (ℳ : ℤ → σM) :
    IsGradedOfDegree ℳ ℳ 0 (LinearMap.id : M →ₗ[R] M) := by
  intro j m hm
  rw [zero_add]
  exact hm

/-- Degrees add under composition. -/
theorem isGradedOfDegree_comp {ℳ : ℤ → σM} {𝒩 : ℤ → σN} {𝒦 : ℤ → σP} {i k : ℤ}
    {β : N →ₗ[R] P} {α : M →ₗ[R] N} (hβ : IsGradedOfDegree 𝒩 𝒦 i β)
    (hα : IsGradedOfDegree ℳ 𝒩 k α) : IsGradedOfDegree ℳ 𝒦 (i + k) (β ∘ₗ α) := by
  intro j m hm
  rw [add_assoc]
  exact hβ (k + j) (α m) (hα j m hm)

/-- For components that are submodules, the condition says that the image of the component of
degree `j` is contained in the component of degree `i + j`. -/
theorem isGradedOfDegree_iff_map_le (ℳ : ℤ → Submodule R M) (𝒩 : ℤ → Submodule R N) (i : ℤ)
    (α : M →ₗ[R] N) : IsGradedOfDegree ℳ 𝒩 i α ↔ ∀ j : ℤ, (ℳ j).map α ≤ 𝒩 (i + j) := by
  constructor
  · rintro h j _ ⟨m, hm, rfl⟩
    exact h j m hm
  · intro h j m hm
    exact h j (Submodule.mem_map_of_mem hm)

/-- The sum of two graded homomorphisms of degree `i` is graded of degree `i`. -/
theorem isGradedOfDegree_add {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N} {i : ℤ}
    {α β : M →ₗ[R] N} (hα : IsGradedOfDegree ℳ 𝒩 i α) (hβ : IsGradedOfDegree ℳ 𝒩 i β) :
    IsGradedOfDegree ℳ 𝒩 i (α + β) :=
  fun j m hm => (𝒩 (i + j)).add_mem (hα j m hm) (hβ j m hm)

/-- When the components of the target are independent, as in a graded module, a homomorphism
that is graded of two different degrees vanishes on every component: the degree of a graded
homomorphism is determined wherever it does not vanish. -/
theorem apply_eq_zero_of_isGradedOfDegree_of_ne {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N}
    (h𝒩 : iSupIndep 𝒩) {i k : ℤ} (hik : i ≠ k) {α : M →ₗ[R] N} (hi : IsGradedOfDegree ℳ 𝒩 i α)
    (hk : IsGradedOfDegree ℳ 𝒩 k α) {j : ℤ} {m : M} (hm : m ∈ ℳ j) : α m = 0 := by
  have hne : i + j ≠ k + j := fun h => hik (add_right_cancel h)
  exact (Submodule.mem_bot R).mp
    ((h𝒩.pairwiseDisjoint hne).le_bot ⟨hi j m hm, hk j m hm⟩)

/-- The ring of Laurent polynomials over `ℚ` with its grading by the exponent is a graded ring,
hence a graded module over itself. -/
theorem gradedRing_laurent :
    Nonempty (GradedRing (grade ℚ : ℤ → Submodule ℚ ℚ[T;T⁻¹])) :=
  ⟨inferInstance⟩

/-- Multiplication by `T ^ i` on the Laurent polynomials is a graded homomorphism of
degree `i`. -/
theorem isGradedOfDegree_mulLeft_T : ∀ i : ℤ,
    IsGradedOfDegree (grade ℚ) (grade ℚ) i (LinearMap.mulLeft ℚ[T;T⁻¹] (T i : ℚ[T;T⁻¹])) := by
  intro i j m hm
  exact SetLike.GradedMul.mul_mem (single_mem_grade i 1) hm

/-- Multiplication by `T` on the Laurent polynomials, which is graded of degree one, is not
graded of degree zero. -/
theorem not_isGradedOfDegree_zero_mulLeft_T :
    ¬ IsGradedOfDegree (grade ℚ) (grade ℚ) 0 (LinearMap.mulLeft ℚ[T;T⁻¹] (T 1 : ℚ[T;T⁻¹])) := by
  intro h
  have h1 : (T 1 : ℚ[T;T⁻¹]) * 1 ∈ (grade ℚ : ℤ → Submodule ℚ ℚ[T;T⁻¹]) (0 + 0) :=
    h 0 1 (single_mem_grade 0 1)
  have hT : (T 1 : ℚ[T;T⁻¹]).coeff = Finsupp.single 1 1 := rfl
  rw [mul_one, zero_add, mem_grade_iff, hT, Finsupp.support_single _ one_ne_zero] at h1
  simp at h1

/-- Multiplication by `1 + T` on the Laurent polynomials is a homomorphism of modules which is
not graded of any degree. -/
theorem not_isGradedOfDegree_mulLeft_one_add_T : ∀ i : ℤ,
    ¬ IsGradedOfDegree (grade ℚ) (grade ℚ) i
      (LinearMap.mulLeft ℚ[T;T⁻¹] (1 + T 1 : ℚ[T;T⁻¹])) := by
  intro i h
  have h1 : (1 + T 1 : ℚ[T;T⁻¹]) * 1 ∈ (grade ℚ : ℤ → Submodule ℚ ℚ[T;T⁻¹]) (i + 0) :=
    h 0 1 (single_mem_grade 0 1)
  have hT : (1 + T 1 : ℚ[T;T⁻¹]).coeff = Finsupp.single 0 1 + Finsupp.single 1 1 := rfl
  rw [mul_one, add_zero, mem_grade_iff, hT] at h1
  have h2 : (0 : ℤ) ∈ ({i} : Finset ℤ) := h1 (by simp)
  have h3 : (1 : ℤ) ∈ ({i} : Finset ℤ) := h1 (by simp)
  rw [Finset.mem_singleton] at h2 h3
  omega

end LinearMap.GradedHomSanity
