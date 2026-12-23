/-
The products with the elements of the coordinates are contractible.
-/
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Plane.StructureConstants
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Contractions of the algebra with inner translations

The combination of the elements of the coordinates with the coefficients `ξ₁`, `ξ₂` is
`ξ₁ t + (ξ₂ - i ξ₁) s`.  The derivation that takes `s` to one and the other generators to zero,
divided by `ξ₂ - i ξ₁`, contracts the product with it.

## Main definitions

* `BVTheory.InnerTranslations.contractionConst`: the derivation, times a power of `i`.

## Main results

* `BVTheory.InnerTranslations.exists_contraction`
-/

namespace BVTheory.InnerTranslations

/-- The derivation that takes the element `2` to one, on the basis elements: `0`, or `k + 1` for the
element `k` and `-(k + 1)` for its negative. -/
def contractionTable : Fin 12 → ℤ := ![0, 0, 1, -2, 0, 5, 0, 7, 0, 0, 9, -10]

/-- The component to which this derivation, times the imaginary unit to the power `r`, takes `b`, up
to sign. -/
def contractionIndex (r : Fin 2) (b : Fin 24) : Fin 24 :=
  Fin.ofNat 24 (2 * ((contractionTable (element b)).natAbs - 1) + (b.val + r.val) % 2)

/-- The sign of the value, or zero. -/
def contractionSign (r : Fin 2) (b : Fin 24) : ℤ :=
  (contractionTable (element b)).sign * if b.val % 2 = 1 ∧ r = 1 then -1 else 1

/-- The coefficient of the component `a` in the value at `b`. -/
def contractionConst (r : Fin 2) (b a : Fin 24) : ℤ :=
  if contractionIndex r b = a then contractionSign r b else 0

/-- The sum of the values of `f` over the components of the value at `b`. -/
def contractionSum (r : Fin 2) (b : Fin 24) (f : Fin 24 → ℤ) : ℤ :=
  f (contractionIndex r b) * contractionSign r b

theorem sum_mul_contractionConst (r : Fin 2) (b : Fin 24) (f : Fin 24 → ℤ) :
    ∑ c, f c * contractionConst r b c = contractionSum r b f := by
  simp [contractionConst, contractionSum]

/-- The sum of the values of `f` over the components of a product with the element of a
coordinate. -/
def linearSum (i : Fin 2) (b : Fin 24) (f : Fin 24 → ℤ) : ℤ :=
  ![f (mulIndex 2 b) * mulSign 2 b - f (mulIndex 5 b) * mulSign 5 b,
    f (mulIndex 4 b) * mulSign 4 b] i

theorem sum_mul_linearConst (i : Fin 2) (b : Fin 24) (f : Fin 24 → ℤ) :
    ∑ c, f c * linearConst i b c = linearSum i b f := by
  fin_cases i <;> simp [linearConst, linearSum, structConst, mul_sub]

/-- The map of the values with the coefficients `A b a`. -/
def constMap (A : Fin 24 → Fin 24 → ℤ) : (Fin 24 → ℝ) →ₗ[ℝ] Fin 24 → ℝ :=
  Matrix.mulVecLin (Matrix.of fun a b => (A b a : ℝ))

theorem constMap_apply (A : Fin 24 → Fin 24 → ℤ) (v : Fin 24 → ℝ) (a : Fin 24) :
    constMap A v a = ∑ b, (A b a : ℝ) * v b := rfl

/-- The anticommutator of two maps, by coefficients. -/
theorem constMap_anticommutator (A B : Fin 24 → Fin 24 → ℤ) (v : Fin 24 → ℝ) :
    constMap A (constMap B v) + constMap B (constMap A v) =
      constMap (fun b a => ∑ c, A c a * B b c + ∑ c, B c a * A b c) v := by
  funext a
  simp only [Pi.add_apply, constMap_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b c => (B b a : ℝ) * _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  exact congrArg₂ _ (Finset.sum_congr rfl fun c _ => by ring)
    (Finset.sum_congr rfl fun c _ => by ring)

/-- The identity. -/
theorem constMap_eq_self {A : Fin 24 → Fin 24 → ℤ} (h : ∀ b a, A b a = if a = b then 1 else 0)
    (v : Fin 24 → ℝ) : constMap A v = v := by
  funext a
  simp [constMap_apply, h]

/-- **The products are contractible.** -/
theorem exists_contraction {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) :
    ∃ K : (Fin 24 → ℝ) →ₗ[ℝ] Fin 24 → ℝ, ∀ v, ∑ i, ξ i • constMap (linearConst i) (K v) +
      K (∑ i, ξ i • constMap (linearConst i) v) = v := by
  have h0 : ∀ b a, contractionSum 1 b (linearConst 0 · a) +
      linearSum 0 b (contractionConst 1 · a) = if a = b then 1 else 0 := by decide +kernel
  have h1 : ∀ b a, contractionSum 0 b (linearConst 1 · a) +
      linearSum 1 b (contractionConst 0 · a) = if a = b then 1 else 0 := by decide +kernel
  have h01 : ∀ b a, contractionSum 0 b (linearConst 0 · a) +
      linearSum 0 b (contractionConst 0 · a) = -(contractionSum 1 b (linearConst 1 · a) +
        linearSum 1 b (contractionConst 1 · a)) := by decide +kernel
  simp only [← sum_mul_linearConst, ← sum_mul_contractionConst] at h0 h1 h01
  have hN : ξ 0 ^ 2 + ξ 1 ^ 2 ≠ 0 := fun h => hξ <| by
    have h' := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    funext i
    fin_cases i
    exacts [pow_eq_zero_iff two_ne_zero |>.1 h'.1, pow_eq_zero_iff two_ne_zero |>.1 h'.2]
  refine ⟨(ξ 0 ^ 2 + ξ 1 ^ 2)⁻¹ • (ξ 0 • constMap (contractionConst 1) +
    ξ 1 • constMap (contractionConst 0)), fun v => ?_⟩
  have e0 := constMap_anticommutator (linearConst 0) (contractionConst 1) v
  have e1 := constMap_anticommutator (linearConst 1) (contractionConst 0) v
  have e2 := constMap_anticommutator (linearConst 0) (contractionConst 0) v
  have e3 := constMap_anticommutator (linearConst 1) (contractionConst 1) v
  rw [constMap_eq_self h0] at e0
  rw [constMap_eq_self h1] at e1
  have e4 : constMap (linearConst 0) (constMap (contractionConst 0) v) +
      constMap (contractionConst 0) (constMap (linearConst 0) v) =
      -(constMap (linearConst 1) (constMap (contractionConst 1) v) +
      constMap (contractionConst 1) (constMap (linearConst 1) v)) := by
    rw [e2, e3]
    funext a
    rw [Pi.neg_apply, constMap_apply, constMap_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [h01, Int.cast_neg, neg_mul]
  simp only [Fin.sum_univ_two, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply]
  refine Eq.trans (b := (ξ 0 ^ 2 + ξ 1 ^ 2)⁻¹ •
    (ξ 0 ^ 2 • (constMap (linearConst 0) (constMap (contractionConst 1) v) +
      constMap (contractionConst 1) (constMap (linearConst 0) v)) +
    ξ 1 ^ 2 • (constMap (linearConst 1) (constMap (contractionConst 0) v) +
      constMap (contractionConst 0) (constMap (linearConst 1) v)) +
    (ξ 0 * ξ 1) • (constMap (linearConst 0) (constMap (contractionConst 0) v) +
      constMap (contractionConst 0) (constMap (linearConst 0) v) +
      (constMap (linearConst 1) (constMap (contractionConst 1) v) +
      constMap (contractionConst 1) (constMap (linearConst 1) v))))) (by module) ?_
  rw [e0, e1, e4, neg_add_cancel, smul_zero, add_zero, ← add_smul, smul_smul, inv_mul_cancel₀ hN,
    one_smul]

end BVTheory.InnerTranslations
