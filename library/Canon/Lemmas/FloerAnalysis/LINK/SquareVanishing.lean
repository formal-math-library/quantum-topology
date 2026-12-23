/-
A square that is one multiple of the identity vanishes when the hat homology does not.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.DegenerationAlgebra
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.ZMod

/-!
# The multiple in the square

Let the square of a map of free modules over `F₂[U_1, …, U_k]` be one multiple of the identity by
a combination of the variables.  The coefficient of `U_i` in it makes the identity, times that
number, null homotopic on the complex of constant coefficients, so it is zero as soon as a cycle
of that complex is no boundary.

## Main results

* `FloerAnalysis.Link.scalar_eq_zero_of_cycle`: the multiple is zero.
-/

open MvPolynomial

noncomputable section

namespace FloerAnalysis.Link

variable {G : Type*} [Fintype G] {k : ℕ}

/-- The coefficient of a variable in a product. -/
theorem coeff_single_one_mul (p q : MvPolynomial (Fin k) (ZMod 2)) (i : Fin k) :
    coeff (Finsupp.single i 1) (p * q) =
      constantCoeff p * coeff (Finsupp.single i 1) q +
        coeff (Finsupp.single i 1) p * constantCoeff q := by
  classical
  have hanti : Finset.HasAntidiagonal.antidiagonal (Finsupp.single i 1) =
      {((0 : Fin k →₀ ℕ), Finsupp.single i 1), (Finsupp.single i 1, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · intro h
      have hi : a i + b i = 1 := by simpa using DFunLike.congr_fun h i
      have hj : ∀ j, j ≠ i → a j = 0 ∧ b j = 0 := fun j hj => by
        have := DFunLike.congr_fun h j
        simp [Finsupp.single_eq_of_ne hj] at this
        omega
      rcases (show a i = 0 ∧ b i = 1 ∨ a i = 1 ∧ b i = 0 by omega) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        constructor <;> ext j <;> by_cases hji : j = i <;> simp_all
      · right
        constructor <;> ext j <;> by_cases hji : j = i <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [coeff_mul, hanti, Finset.sum_pair]
  · simp [constantCoeff_eq]
  · intro h
    have := congrArg (fun p : (Fin k →₀ ℕ) × (Fin k →₀ ℕ) => p.1 i) h
    simp at this

/-- **The multiple is zero** when a cycle of the complex of constant coefficients is no
boundary. -/
theorem scalar_eq_zero_of_cycle
    (δ : (G →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (G →₀ MvPolynomial (Fin k) (ZMod 2)))
    {u : MvPolynomial (Fin k) (ZMod 2)}
    (hsq : ∀ x, δ (δ (Finsupp.single x 1)) = Finsupp.single x u)
    (hlin : ∀ e ∈ u.support, ∃ i, e = Finsupp.single i 1) (v : G → ZMod 2)
    (hv : ∀ y, ∑ x, v x * constantCoeff (δ (Finsupp.single x 1) y) = 0)
    (hne : ∀ b : G → ZMod 2,
      ∃ y, ∑ x, b x * constantCoeff (δ (Finsupp.single x 1) y) ≠ v y) :
    u = 0 := by
  classical
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [coeff_zero]
  by_contra he
  obtain ⟨i, rfl⟩ := hlin e (mem_support_iff.2 he)
  have hc : coeff (Finsupp.single i 1) u = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ he
  obtain ⟨y, hy⟩ := hne fun m => ∑ x, v x * coeff (Finsupp.single i 1) (δ (Finsupp.single x 1) m)
  refine hy ?_
  have key : ∀ x, ∑ m, (constantCoeff (δ (Finsupp.single x 1) m) *
        coeff (Finsupp.single i 1) (δ (Finsupp.single m 1) y) +
      coeff (Finsupp.single i 1) (δ (Finsupp.single x 1) m) *
        constantCoeff (δ (Finsupp.single m 1) y)) = if x = y then 1 else 0 := fun x => by
    simp only [← coeff_single_one_mul]
    rw [← coeff_sum, ← comp_apply_single, hsq, Finsupp.single_apply]
    split_ifs
    · exact hc
    · exact coeff_zero _
  calc _ = ∑ m, (∑ x, v x * constantCoeff (δ (Finsupp.single x 1) m)) *
        coeff (Finsupp.single i 1) (δ (Finsupp.single m 1) y) +
      ∑ m, (∑ x, v x * coeff (Finsupp.single i 1) (δ (Finsupp.single x 1) m)) *
        constantCoeff (δ (Finsupp.single m 1) y) := by
        simp [hv]
    _ = ∑ x, v x * ∑ m, (constantCoeff (δ (Finsupp.single x 1) m) *
        coeff (Finsupp.single i 1) (δ (Finsupp.single m 1) y) +
      coeff (Finsupp.single i 1) (δ (Finsupp.single x 1) m) *
        constantCoeff (δ (Finsupp.single m 1) y)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib, mul_assoc]
        rw [Finset.sum_comm]
        exact congrArg₂ _ rfl Finset.sum_comm
    _ = v y := by simp [key]

end FloerAnalysis.Link

end
