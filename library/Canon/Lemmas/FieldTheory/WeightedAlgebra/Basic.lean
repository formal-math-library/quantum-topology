/-
Graded commutative algebras with weights and a counit, and the brackets that they define.
-/
import Canon.FieldTheory.BV.LocalLInfinity
import Canon.Lemmas.FurtherTheory.BV.PlaneDeRham
import Canon.Lemmas.FurtherNotions.BV.PolyDifferential

/-!
# Theories of densities

Let `A` be a graded commutative algebra of finite dimension whose basis elements have weights, with
elements `e_i` of degree one, one for each coordinate of `ℝⁿ`, and a counit.  Functions with values
in `A`, shifted by one, have the linear bracket `∑ e_i ∂_i`, and two of them have the bracket of
densities of their weights on a line, in the first coordinate.  With the counit of the product as
pairing they form a local L∞ algebra with invariant pairing.

## Main definitions

* `BVTheory.WeightedAlgebra`: the algebra, by its structure constants.
* `BVTheory.WeightedAlgebra.bracket`, `BVTheory.WeightedAlgebra.pairedFields`.
-/

open scoped Manifold ContDiff
open MeasureTheory FurtherNotions.PolyDifferential FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

/-- A graded commutative algebra of finite dimension with weights, elements `e_i` of degree one and
a counit, by structure constants in a basis. -/
structure WeightedAlgebra (n : ℕ) where
  /-- The dimension. -/
  size : ℕ
  /-- The degree of a basis element. -/
  degree : Fin size → ℤ
  /-- The weight of a basis element. -/
  weight : Fin size → ℝ
  /-- The coefficient `mul b c a` of `a` in the product of `b` and `c`. -/
  mul : Fin size → Fin size → Fin size → ℝ
  /-- The coordinates of the unit. -/
  one : Fin size → ℝ
  /-- The coordinates of the elements `e_i`. -/
  gen : Fin n → Fin size → ℝ
  /-- The counit of the basis elements. -/
  counit : Fin size → ℝ
  degree_mul : ∀ b c a, mul b c a ≠ 0 → degree b + degree c = degree a
  weight_mul : ∀ b c a, mul b c a ≠ 0 → weight b + weight c + 1 = weight a
  mul_swap : ∀ b c a, mul c b a = (-1 : ℝ) ^ (degree b * degree c) * mul b c a
  mul_assoc : ∀ b c d a, ∑ e, mul b c e * mul e d a = ∑ e, mul c d e * mul b e a
  one_mul : ∀ b a, ∑ g, one g * mul g b a = if a = b then 1 else 0
  degree_one : ∀ b, one b ≠ 0 → degree b = 0
  weight_one : ∀ b, one b ≠ 0 → weight b = -1
  degree_gen : ∀ i b, gen i b ≠ 0 → degree b = 1
  weight_gen : ∀ i b, gen i b ≠ 0 → weight b = -1
  degree_counit : ∀ a, counit a ≠ 0 → degree a = 3
  weight_counit : ∀ a, counit a ≠ 0 → weight a = 2
  /-- The counit of the product is a pairing for which the basis is orthonormal up to order. -/
  counit_mul : ∀ a c, ∑ b, (∑ e, mul b a e * counit e) * ∑ e, mul b c e * counit e =
    if a = c then 1 else 0
  /-- The multiplication with a combination of the `e_i` is contractible. -/
  exists_contraction : ∀ ξ : Fin n → ℝ, ξ ≠ 0 →
    ∃ K : (Fin size → ℝ) →ₗ[ℝ] Fin size → ℝ, ∀ v a,
      ∑ i, ξ i * ∑ b, (∑ g, gen i g * mul g b a) * K v b +
        K (fun c => ∑ i, ξ i * ∑ b, (∑ g, gen i g * mul g b c) * v b) a = v a

namespace WeightedAlgebra

variable {n : ℕ} (A : WeightedAlgebra n)

/-- The coefficient of the component `a` in the product of `e_i` and `b`. -/
def linearConst (i : Fin n) (b a : Fin A.size) : ℝ := ∑ g, A.gen i g * A.mul g b a

/-- The sign of a basis element of odd degree. -/
def parity (b : Fin A.size) : ℝ := (-1) ^ A.degree b

/-- The pairing: the counit of the product, with a sign. -/
def pairingConst (b c : Fin A.size) : ℝ := A.parity b * ∑ e, A.mul b c e * A.counit e

/-- The fields: functions with values in the algebra, shifted. -/
abbrev fields : FieldBundle n (Rn n) := euclideanBundle n fun b => A.degree b - 1

end WeightedAlgebra

namespace WeightedAlgebra

variable {n : ℕ} (A : WeightedAlgebra (n + 1))

/-- The unit vector in the first direction. -/
abbrev firstVector (n : ℕ) : Rn (n + 1) := EuclideanSpace.single 0 1

/-- The brackets on `ℝ^(n+1)`: the linear one, and that of two densities in the first coordinate. -/
def bracket : (k : ℕ) → MultiOp A.fields k
  | 1 => fun s x a => ∑ i, ∑ b, A.linearConst i b a *
      slotDeriv (E := A.fields) 0 (EuclideanSpace.single i 1) s (fun _ => x) fun _ => b
  | 2 => fun s x a => ∑ b, ∑ c, A.parity b * A.mul b c a *
      (A.weight c * slotDeriv (E := A.fields) 0 (firstVector n) s (fun _ => x) ![b, c] -
        A.weight b * slotDeriv (E := A.fields) 1 (firstVector n) s (fun _ => x) ![b, c])
  | _ => 0

/-- There are no brackets with three and more arguments. -/
theorem bracket_eq_zero_of_le {k : ℕ} (hk : 3 ≤ k) : A.bracket k = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- The brackets of the zero array. -/
theorem bracket_zero_array (k : ℕ) : A.bracket k 0 = 0 := by
  have h : ∀ {k} (i : Fin k) v y α, slotDeriv (E := A.fields) i v (0 : Kernel A.fields k) y α = 0 :=
    fun i v y α => by rw [slotDeriv, fderiv_zero]; rfl
  rcases k with _ | _ | _ | k
  · rfl
  · funext x a
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => by rw [h, mul_zero]
  · funext x a
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
      rw [h, h, mul_zero, mul_zero, sub_zero, mul_zero]
  · rfl

end WeightedAlgebra

end BVTheory
