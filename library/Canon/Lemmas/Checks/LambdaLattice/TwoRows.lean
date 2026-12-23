import Canon.Lemmas.LambdaLattice.CommutingSquares

/-!
# Two rows of commuting squares

The first two rows of a λ-lattice of commuting squares, with the conditions of the λ-lattice that
speak of them alone. `TwoRows/Extension.lean` proves that they determine the λ-lattice and that any
such two rows are the first two of one.

## Main definitions

* `Checks.TwoRows`: two rows of commuting squares.
* `Checks.TwoRows.ofLattice L`: the first two rows of the λ-lattice `L`.
-/

open Module

namespace Checks

/-- Two rows of commuting squares: the algebras `A 0 j` and `A 1 j`, the expectations between them
and the Jones projections, with those conditions of a λ-lattice of commuting squares that speak of
the first two rows. -/
structure TwoRows (𝔄 : Type*) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] where
  /-- The algebra `A i j`. -/
  alg : Fin 2 → ℕ → StarSubalgebra ℂ 𝔄
  /-- The horizontal expectation of `A i (j + 1)` onto `A i j`. -/
  condR : ∀ i j, alg i (j + 1) →ₗ[ℂ] alg i j
  /-- The vertical expectation of `A 0 j` onto `A 1 j`. -/
  condL : ∀ j, alg 0 j →ₗ[ℂ] alg 1 j
  /-- The Jones projections. -/
  e : ℕ → 𝔄
  /-- The modulus. -/
  modulus : ℝ
  /-- `A i j` is the scalars when `j ≤ i`. -/
  alg_eq_bot : ∀ (i : Fin 2) j, j ≤ (i : ℕ) → alg i j = ⊥
  /-- The rows increase. -/
  alg_mono : ∀ i j l, j ≤ l → alg i j ≤ alg i l
  /-- The second row lies in the first. -/
  alg_one_le : ∀ j, alg 1 j ≤ alg 0 j
  /-- The scalars are not zero. -/
  nontrivial : Nontrivial 𝔄
  /-- Each `A i j` has finite dimension. -/
  alg_finite : ∀ i j, FiniteDimensional ℂ (alg i j)
  /-- The first row exhausts the union. -/
  exists_mem_alg : ∀ x : 𝔄, ∃ n, x ∈ alg 0 n
  /-- The horizontal expectation fixes `A i j`. -/
  condR_of_mem : ∀ i j (x : alg i (j + 1)), (x : 𝔄) ∈ alg i j → (condR i j x : 𝔄) = x
  /-- The horizontal expectation is a map of bimodules over `A i j`. -/
  condR_mul_mul : ∀ i j (a b : alg i j) (x y : alg i (j + 1)), (y : 𝔄) = a * x * b →
    (condR i j y : 𝔄) = a * condR i j x * b
  /-- The horizontal expectation is positive. -/
  condR_nonneg : ∀ i j (x : alg i (j + 1)), ∃ y : alg i j, condR i j (star x * x) = star y * y
  /-- The horizontal expectation is faithful. -/
  condR_faithful : ∀ i j (x : alg i (j + 1)), condR i j (star x * x) = 0 → x = 0
  /-- The vertical expectation fixes `A 1 j`. -/
  condL_of_mem : ∀ j (x : alg 0 j), (x : 𝔄) ∈ alg 1 j → (condL j x : 𝔄) = x
  /-- The vertical expectation is a map of bimodules over `A 1 j`. -/
  condL_mul_mul : ∀ j (a b : alg 1 j) (x y : alg 0 j), (y : 𝔄) = a * x * b →
    (condL j y : 𝔄) = a * condL j x * b
  /-- The vertical expectation is positive. -/
  condL_nonneg : ∀ j (x : alg 0 j), ∃ y : alg 1 j, condL j (star x * x) = star y * y
  /-- The vertical expectation is faithful. -/
  condL_faithful : ∀ j (x : alg 0 j), condL j (star x * x) = 0 → x = 0
  /-- The commuting squares between the rows. -/
  condL_condR : ∀ j, 1 ≤ j → ∀ x : alg 0 (j + 1),
    condL j (condR 0 j x) = condR 1 j (condL (j + 1) x)
  /-- There is no Jones projection of index `0`. -/
  e_zero : e 0 = 0
  /-- The Jones projections lie in the rows. -/
  e_mem : ∀ (i : Fin 2) j, (i : ℕ) + 1 ≤ j → e j ∈ alg i (j + 1)
  /-- Each `e j` is a self-adjoint idempotent. -/
  e_isStarProjection : ∀ j, 1 ≤ j → IsStarProjection (e j)
  /-- Jones projections whose indices differ by at least two commute. -/
  e_mul_comm : ∀ i j, 1 ≤ i → i + 2 ≤ j → e i * e j = e j * e i
  /-- The modulus is positive. -/
  modulus_pos : 0 < modulus
  /-- `e j e (j + 1) e j = d⁻² e j`. -/
  e_mul_e_succ_mul_e : ∀ j, 1 ≤ j → e j * e (j + 1) * e j = ((modulus : ℂ)⁻¹ ^ 2) • e j
  /-- `e (j + 1) e j e (j + 1) = d⁻² e (j + 1)`. -/
  e_succ_mul_e_mul_e_succ : ∀ j, 1 ≤ j →
    e (j + 1) * e j * e (j + 1) = ((modulus : ℂ)⁻¹ ^ 2) • e (j + 1)
  /-- `e (j + 1)` implements the horizontal expectation of `A i (j + 1)` onto `A i j`. -/
  e_mul_mul_e : ∀ (i : Fin 2) j, (i : ℕ) ≤ j → ∀ x : alg i (j + 1),
    e (j + 1) * x * e (j + 1) = condR i j x * e (j + 1)
  /-- Markov condition on dimensions: `dim A 0 j = dim A 1 (j + 1)`. -/
  finrank_alg_one : ∀ j, finrank ℂ (alg 0 j) = finrank ℂ (alg 1 (j + 1))
  /-- Markov condition on dimensions: `dim (A i (j + 1) * e j) = dim A i j`. -/
  finrank_alg_mul_e : ∀ (i : Fin 2) j, (i : ℕ) + 1 ≤ j →
    finrank ℂ ((alg i (j + 1)).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (e j)))
      = finrank ℂ (alg i j)
  /-- Markov condition: the horizontal expectation of `e j` in `A i j` is `d⁻²`. -/
  condR_e : ∀ (i : Fin 2) j, (i : ℕ) + 1 ≤ j → ∀ x : alg i (j + 1), (x : 𝔄) = e j →
    (condR i j x : 𝔄) = ((modulus : ℂ)⁻¹ ^ 2) • 1
  /-- Markov condition: the vertical expectation of `e 1` in `A 1 j` is `d⁻²`. -/
  condL_e : ∀ j, 2 ≤ j → ∀ x : alg 0 j, (x : 𝔄) = e 1 →
    (condL j x : 𝔄) = ((modulus : ℂ)⁻¹ ^ 2) • 1

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The first two rows of a λ-lattice of commuting squares. -/
def TwoRows.ofLattice (L : CommutingSquareLattice 𝔄) : TwoRows 𝔄 where
  alg i j := L.alg i j
  condR i j := L.condR i j
  condL j := L.condL 0 j
  e := L.e
  modulus := L.modulus
  alg_eq_bot i := L.alg_eq_bot i
  alg_mono i j l h := L.alg_mono i j i l le_rfl h
  alg_one_le j := L.alg_mono 1 j 0 j zero_le_one le_rfl
  nontrivial := L.nontrivial
  alg_finite i j := L.alg_finite i j
  exists_mem_alg := L.exists_mem_alg
  condR_of_mem i := L.condR_of_mem i
  condR_mul_mul i := L.condR_mul_mul i
  condR_nonneg i := L.condR_nonneg i
  condR_faithful i := L.condR_faithful i
  condL_of_mem := L.condL_of_mem 0
  condL_mul_mul := L.condL_mul_mul 0
  condL_nonneg := L.condL_nonneg 0
  condL_faithful := L.condL_faithful 0
  condL_condR := L.condL_condR 0
  e_zero := L.e_zero
  e_mem _ _ h := L.e_mem_alg h le_rfl
  e_isStarProjection := L.e_isStarProjection
  e_mul_comm := L.e_mul_comm
  modulus_pos := L.modulus_pos
  e_mul_e_succ_mul_e := L.e_mul_e_succ_mul_e
  e_succ_mul_e_mul_e_succ := L.e_succ_mul_e_mul_e_succ
  e_mul_mul_e i := L.e_mul_mul_e i
  finrank_alg_one j := L.finrank_alg_succ 0 j (Nat.zero_le j)
  finrank_alg_mul_e i := L.finrank_alg_mul_e i
  condR_e i := L.condR_e i
  condL_e := L.condL_e 0

end Checks
