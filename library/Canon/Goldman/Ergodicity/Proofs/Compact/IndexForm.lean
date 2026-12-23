/-
The quadratic form of a handle of a product of commutators.
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The second order term of a handle

Let `V` be a real inner product space with a skew map `J`, so that `ω x y = ⟪J x, y⟫` is an
alternating form, and let a handle be a pair `B`, `E` of orthogonal maps commuting with `J`.  A
variation `(u, v)` of the handle moves the four letters of its commutator by `u`, `v`, `-B u`,
`-E v`; the sum of the four is the first order term and the sum of `ω` over their ordered pairs
the second order term.

## Main results

* `Goldman.CompactErgodicity.handleForm_line`: the second order term along moves of first order
  term zero.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Goldman.CompactErgodicity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The first order term of a variation of a handle: the sum of the four moves of the letters. -/
def handleVariation (B E : V ≃ₗᵢ[ℝ] V) (u v : V) : V := (u - B u) + (v - E v)

/-- The second order term of a variation of a handle: the sum of `⟪J ·, ·⟫` over the ordered
pairs of the four moves `u`, `v`, `-B u`, `-E v`. -/
def handleForm (J : V →ₗ[ℝ] V) (B E : V ≃ₗᵢ[ℝ] V) (u v : V) : ℝ :=
  ⟪J u, v⟫ + ⟪J u, -B u⟫ + ⟪J u, -E v⟫ + ⟪J v, -B u⟫ + ⟪J v, -E v⟫ + ⟪J (B u), E v⟫

variable {J : V →ₗ[ℝ] V} {B E : V ≃ₗᵢ[ℝ] V}

section Skew

variable (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫)
include hJ

/-- The form of a skew map is alternating. -/
theorem inner_skew_swap (x y : V) : ⟪J x, y⟫ = -⟪J y, x⟫ := by
  rw [hJ, real_inner_comm]

/-- A skew map moves every vector orthogonally. -/
theorem inner_skew_self (x : V) : ⟪J x, x⟫ = 0 := by
  linarith [inner_skew_swap hJ x x]

/-- A move by a fixed vector of the first letter adds a multiple of its pairing with the move of
the second letter. -/
theorem handleForm_fixed_left (u v : V) (t : ℝ) (hu : B u = u) :
    handleForm J B E (t • u) v = handleForm J B E 0 v + t * (2 * ⟪J u, v⟫) := by
  simp only [handleForm, map_smul, hu, map_zero, neg_zero, inner_zero_left, inner_zero_right,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right, inner_skew_self hJ,
    inner_skew_swap hJ v u]
  ring

/-- Along moves `(a, b)` of first order term zero the second order term starts from that of
`(u, 0)` with slope `2 ⟪J (B u), E b⟫`. -/
theorem handleForm_line (hB : ∀ x, J (B x) = B (J x)) (u a b : V) (t : ℝ)
    (hab : handleVariation B E a b = 0) :
    handleForm J B E (u + t • a) (t • b) =
      handleForm J B E u 0 + t * (2 * ⟪J (B u), E b⟫) + t ^ 2 * handleForm J B E a b := by
  have h1 : E b = a - B a + b := by
    rw [handleVariation] at hab
    linear_combination (norm := module) -hab
  have h2 : ⟪J (B u), B a⟫ = ⟪J u, a⟫ := by rw [hB, LinearIsometryEquiv.inner_map_map]
  have h3 : ⟪J u, E b⟫ = ⟪J u, a⟫ - ⟪J u, B a⟫ + ⟪J u, b⟫ := by
    rw [h1, inner_add_right, inner_sub_right]
  have h4 : ⟪J (B u), E b⟫ = ⟪J (B u), a⟫ - ⟪J u, a⟫ + ⟪J (B u), b⟫ := by
    rw [h1, inner_add_right, inner_sub_right, h2]
  simp only [handleForm, map_add, map_smul, map_zero, neg_zero, inner_zero_left, inner_zero_right,
    inner_neg_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  linear_combination (-t) * h3 + (-t) * h4 - t * inner_skew_swap hJ a (B u) -
    t * inner_skew_swap hJ b (B u)

end Skew

/-- A line of values with non-zero slope goes below zero. -/
theorem exists_add_mul_neg {a L : ℝ} (hL : L ≠ 0) : ∃ t : ℝ, a + t * L < 0 :=
  ⟨(-a - 1) / L, by rw [div_mul_cancel₀ _ hL]; linarith⟩

end Goldman.CompactErgodicity
