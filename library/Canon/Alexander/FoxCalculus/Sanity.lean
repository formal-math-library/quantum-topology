/-
Tests for the free differential calculus and the Alexander matrix.
-/
import Canon.Alexander.FoxCalculus
import Canon.Lemmas.Alexander.FoxCrowell
import Canon.Lemmas.LaurentPolynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests: Fox derivatives and Alexander matrices

Values of the Fox derivative on generators, inverses, powers, conjugates, a commutator and
products of distinct generators; the product rule, the derivation law on the group ring,
uniqueness, the fundamental formula and the uniqueness of its coefficients, the exponent sum, the
free generation of the derivations, the description of cocycles, the chain rule and Taylor's
formula; the Alexander matrices of the standard presentations of the trefoil group, the
figure-eight group and `ℤ²`, and of a presentation of the figure-eight group with six generators
and five relators, read in `ℤ[t, t⁻¹]` along a homomorphism of the abelianised group to the
infinite cyclic group; the relation between the maximal minors over the group ring of the
abelianised group and the two maximal minors for `ℤ²`; the first elementary ideals of these
matrices, their independence of the presentation, and the orders of the Alexander module; a
presentation whose first elementary ideal is not principal.
-/

namespace Alexander.FoxCalculusSanity

open FreeGroup LaurentPolynomial

section Derivative

variable {α : Type*} [DecidableEq α]

/-- The derivative of the identity vanishes. -/
theorem foxDerivative_identity (j : α) :
    foxDerivativeB j (1 : MonoidAlgebra ℤ (FreeGroup α)) = 0 :=
  foxDerivative_one j

/-- `∂x_j/∂x_j = 1`. -/
theorem foxDerivative_generator_self (j : α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j)) = 1 := by
  rw [foxDerivative_of_of, if_pos rfl]

/-- `∂x_a/∂x_j = 0` for `a ≠ j`. -/
theorem foxDerivative_generator_other (j a : α) (h : a ≠ j) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)) = 0 := by
  rw [foxDerivative_of_of, if_neg h]

/-- `∂(x_j⁻¹)/∂x_j = -x_j⁻¹`. -/
theorem foxDerivative_generator_inv (j : α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j)⁻¹) =
      -MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j)⁻¹ := by
  rw [foxDerivative_of_inv, foxDerivative_of_of, if_pos rfl, mul_one]

/-- The product rule on group elements, `∂(u v) = ∂u + u ∂v`. -/
theorem foxDerivative_product (j : α) (u v : FreeGroup α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (u * v)) =
      foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u) +
        MonoidAlgebra.of ℤ (FreeGroup α) u * foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) v) :=
  foxDerivative_of_mul j u v

/-- The rule for inverses, `∂(u⁻¹) = -u⁻¹ ∂u`. -/
theorem foxDerivative_inverse (j : α) (u : FreeGroup α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹) =
      -(MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹ *
        foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u)) :=
  foxDerivative_of_inv j u

/-- The Fox derivative is a derivation of the group ring, the group ring acting on the left and
the sum of the coefficients `ε` on the right: `∂(u v) = ε(v) ∂u + u ∂v`. -/
theorem foxDerivative_derivation (j : α) (u v : MonoidAlgebra ℤ (FreeGroup α)) :
    foxDerivativeB j (u * v) =
      (v.coeff.sum fun _ c => c) • foxDerivativeB j u + u * foxDerivativeB j v :=
  foxDerivative_mul j u v

/-- The Fox derivative is the only linear map with the product rule on group elements and the
values `δ_{aj}` on the generators. -/
theorem foxDerivative_unique (j : α)
    (D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α))
    (hmul : ∀ u v : FreeGroup α, D (MonoidAlgebra.of ℤ (FreeGroup α) (u * v)) =
      D (MonoidAlgebra.of ℤ (FreeGroup α) u) +
        MonoidAlgebra.of ℤ (FreeGroup α) u * D (MonoidAlgebra.of ℤ (FreeGroup α) v))
    (hof : ∀ a, D (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)) = if a = j then 1 else 0) :
    D = foxDerivativeB j :=
  eq_foxDerivative_of_mul j D hmul hof

/-- The fundamental formula `u - ε(u) = ∑_j (∂u/∂x_j) (x_j - 1)` on the group ring. -/
theorem fundamental_formula [Fintype α] (u : MonoidAlgebra ℤ (FreeGroup α)) :
    u - (u.coeff.sum fun _ c => c) • (1 : MonoidAlgebra ℤ (FreeGroup α)) =
      ∑ j, foxDerivativeB j u * (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1) :=
  sub_sum_coeff_eq_sum_foxDerivative u

/-- The fundamental formula for a group element, `w - 1 = ∑_j (∂w/∂x_j) (x_j - 1)`. -/
theorem fundamental_formula_of [Fintype α] (w : FreeGroup α) :
    MonoidAlgebra.of ℤ (FreeGroup α) w - 1 =
      ∑ j, foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w) *
        (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1) :=
  of_sub_one_eq_sum_foxDerivative w

/-- The derivatives are the only coefficients for which the fundamental formula holds: if
`u - ε(u) = ∑_j c_j (x_j - 1)` then `c_j = ∂u/∂x_j`. -/
theorem fundamental_formula_unique [Fintype α] (u : MonoidAlgebra ℤ (FreeGroup α))
    (c : α → MonoidAlgebra ℤ (FreeGroup α))
    (h : u - (u.coeff.sum fun _ c => c) • (1 : MonoidAlgebra ℤ (FreeGroup α)) =
      ∑ j, c j * (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1)) (j : α) :
    c j = foxDerivativeB j u := by
  have h1 := congrArg (foxDerivativeB j) h
  rw [map_sub, map_smul, foxDerivative_one, smul_zero, sub_zero, map_sum] at h1
  have h2 : ∀ a : α, ((MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a) - 1).coeff.sum
      fun _ c => c) = 0 := by
    intro a
    rw [sum_coeff_sub, sum_coeff_of, sum_coeff_one, sub_self]
  rw [h1, Finset.sum_eq_single j]
  · rw [foxDerivative_mul, map_sub, foxDerivative_one, sub_zero, foxDerivative_of_of, if_pos rfl,
      mul_one, h2, zero_smul, zero_add]
  · intro a _ ha
    rw [foxDerivative_mul, map_sub, foxDerivative_one, sub_zero, foxDerivative_of_of, if_neg ha,
      mul_zero, h2, zero_smul, zero_add]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- `∂(x_j^n)/∂x_j = 1 + x_j + ⋯ + x_j^(n-1)`. -/
theorem foxDerivative_pow (j : α) (n : ℕ) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j ^ n)) =
      ∑ i ∈ Finset.range n, MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j ^ i) := by
  induction n with
  | zero =>
    rw [pow_zero, _root_.map_one, foxDerivative_one, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [pow_succ, foxDerivative_of_mul, ih, foxDerivative_of_of, if_pos rfl, mul_one,
      Finset.sum_range_succ]

/-- The sum of the coefficients of `∂w/∂x_j` is additive in the group element `w`. -/
theorem sum_coeff_foxDerivative_mul (j : α) (u v : FreeGroup α) :
    ((foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (u * v))).coeff.sum fun _ c => c) =
      ((foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u)).coeff.sum fun _ c => c) +
        ((foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) v)).coeff.sum fun _ c => c) := by
  rw [foxDerivative_of_mul, sum_coeff_add, sum_coeff_mul, sum_coeff_of, one_mul]

/-- The sum of the coefficients of `∂x_a/∂x_j` is `δ_{aj}`; with additivity, the sum of the
coefficients of `∂w/∂x_j` is the exponent sum of the letter `x_j` in `w`. -/
theorem sum_coeff_foxDerivative_of (j a : α) :
    ((foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a))).coeff.sum
      fun _ c => c) = if a = j then 1 else 0 := by
  rw [foxDerivative_of_of]
  by_cases h : a = j
  · rw [if_pos h, if_pos h, sum_coeff_one]
  · rw [if_neg h, if_neg h]
    rfl

/-- The sum of the coefficients of `∂w/∂x_j` is the exponent sum of the letter `x_j` in `w`: the
image of `w` under the homomorphism to the integers that sends `x_j` to `1` and every other
generator to `0`. -/
theorem sum_coeff_foxDerivative_exponentSum (j : α) (w : FreeGroup α) :
    ((foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w)).coeff.sum fun _ c => c) =
      Multiplicative.toAdd
        (FreeGroup.lift (fun a => if a = j then Multiplicative.ofAdd (1 : ℤ) else 1) w) :=
  sum_coeff_foxDerivative_of_eq j w

/-- The derivations of the group ring form a right module: a right multiple `u ↦ (∂u/∂x_j) a` of
the Fox derivative satisfies the derivation law again. -/
theorem foxDerivative_mul_right_derivation (j : α) (a u v : MonoidAlgebra ℤ (FreeGroup α)) :
    foxDerivativeB j (u * v) * a =
      (v.coeff.sum fun _ c => c) • (foxDerivativeB j u * a) + u * (foxDerivativeB j v * a) := by
  rw [foxDerivative_mul, add_mul, smul_mul_assoc, mul_assoc]

/-- The Fox derivatives generate the derivations of the group ring as a right module: a linear map
`D` with `D(u v) = ε(v) D(u) + u D(v)` is `u ↦ ∑_i (∂u/∂x_i) D(x_i)`. -/
theorem derivation_eq_sum_foxDerivative [Fintype α]
    (D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α))
    (hD : ∀ u v : MonoidAlgebra ℤ (FreeGroup α),
      D (u * v) = (v.coeff.sum fun _ c => c) • D u + u * D v)
    (u : MonoidAlgebra ℤ (FreeGroup α)) :
    D u = ∑ i, foxDerivativeB i u * D (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of i)) := by
  refine eq_sum_foxDerivative_mul D (fun a b => ?_) u
  rw [_root_.map_mul, hD, sum_coeff_of, one_smul]

/-- The coefficients `D(x_i)` of a derivation in terms of the Fox derivatives are free: the
derivation `u ↦ ∑_i (∂u/∂x_i) a_i` takes the value `a_j` on the generator `x_j`. -/
theorem sum_foxDerivative_mul_generator [Fintype α] (a : α → MonoidAlgebra ℤ (FreeGroup α))
    (j : α) :
    ∑ i, foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j)) * a i = a j :=
  sum_foxDerivative_smul_of a j

/-- A crossed homomorphism (cocycle) `c` of the free group with values in a module over the group
ring, `c(u v) = c(u) + u • c(v)`, is given by its values on the generators through the Fox
derivatives: `c(w) = ∑_i (∂w/∂x_i) • c(x_i)`. -/
theorem cocycle_eq_sum_foxDerivative [Fintype α] {V : Type*} [AddCommGroup V]
    [_root_.Module (MonoidAlgebra ℤ (FreeGroup α)) V] (c : FreeGroup α → V)
    (hc : ∀ u v, c (u * v) = c u + MonoidAlgebra.of ℤ (FreeGroup α) u • c v) (w : FreeGroup α) :
    c w = ∑ i, foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup α) w) • c (FreeGroup.of i) :=
  crossedHom_eq_sum_foxDerivative c hc w

/-- Conversely every family `v_i` of elements of a module over the group ring is the family of
values on the generators of a cocycle, `w ↦ ∑_i (∂w/∂x_i) • v_i`. -/
theorem cocycle_of_sum_foxDerivative [Fintype α] {V : Type*} [AddCommGroup V]
    [_root_.Module (MonoidAlgebra ℤ (FreeGroup α)) V] (v : α → V) :
    (∀ u w : FreeGroup α,
      ∑ i, foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup α) (u * w)) • v i =
        ∑ i, foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup α) u) • v i +
          MonoidAlgebra.of ℤ (FreeGroup α) u •
            ∑ i, foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup α) w) • v i) ∧
      ∀ a : α,
        ∑ i, foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)) • v i = v a :=
  ⟨sum_foxDerivative_smul_mul v, sum_foxDerivative_smul_of v⟩

/-- In a product of distinct generators the derivative with respect to a generator that occurs is
the initial portion of the word before that generator, and the derivative with respect to a
generator that does not occur is zero. -/
theorem foxDerivative_prod_nodup (l : List α) (hl : l.Nodup) (j : α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (l.map FreeGroup.of).prod) =
      if j ∈ l then
        MonoidAlgebra.of ℤ (FreeGroup α)
          ((l.takeWhile fun a => decide (a ≠ j)).map FreeGroup.of).prod
      else 0 :=
  foxDerivative_of_prod_of_nodup l hl j

/-- The chain rule: for a homomorphism `f : F(β) → F(α)` of free groups, extended to the group
rings, `∂(f u)/∂x_j = ∑_i f(∂u/∂y_i) ∂(f y_i)/∂x_j` for the Fox derivatives
`FreeGroup.foxDerivativeB`. -/
theorem foxDerivative_chain_rule {β : Type*} [DecidableEq β] [Fintype β]
    (f : FreeGroup β →* FreeGroup α) (j : α) (u : MonoidAlgebra ℤ (FreeGroup β)) :
    foxDerivativeB j (MonoidAlgebra.mapDomainRingHom ℤ f u) =
      ∑ i, MonoidAlgebra.mapDomainRingHom ℤ f (foxDerivativeB i u) *
        foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (f (FreeGroup.of i))) :=
  foxDerivative_mapDomainRingHom f j u

/-- Taylor's formula with remainder for the Fox derivatives `FreeGroup.foxDerivativeB`: for `u` in
the group ring and every order `n`, `u` is the sum over `k < n` and `j_1, …, j_k` of
`ε(∂_{j_k} ⋯ ∂_{j_1} u) (x_{j_k} - 1) ⋯ (x_{j_1} - 1)`, `ε` the sum of the coefficients, plus the
remainder, the sum over `j_1, …, j_n` of `(∂_{j_n} ⋯ ∂_{j_1} u) (x_{j_n} - 1) ⋯ (x_{j_1} - 1)`.
For `n = 1` this is the fundamental formula. -/
theorem foxDerivative_taylor_formula [Fintype α] (n : ℕ) (u : MonoidAlgebra ℤ (FreeGroup α)) :
    u = ∑ k ∈ Finset.range n, ∑ J : Fin k → α,
          (((List.ofFn J).foldl (fun v j => foxDerivativeB j v) u).coeff.sum fun _ c => c) •
            ((List.ofFn J).map fun j =>
              MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1).reverse.prod +
        ∑ J : Fin n → α, (List.ofFn J).foldl (fun v j => foxDerivativeB j v) u *
          ((List.ofFn J).map fun j =>
            MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1).reverse.prod :=
  eq_sum_foxDerivative_foldl n u

end Derivative

section RankTwo

/-- The first generator of the free group of rank two. -/
noncomputable def x : FreeGroup (Fin 2) := FreeGroup.of 0

/-- The second generator of the free group of rank two. -/
noncomputable def y : FreeGroup (Fin 2) := FreeGroup.of 1

theorem foxDerivative_x_x :
    foxDerivativeB (0 : Fin 2) (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) x) = 1 := by
  rw [x, foxDerivative_of_of, if_pos rfl]

theorem foxDerivative_x_y :
    foxDerivativeB (0 : Fin 2) (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) y) = 0 := by
  rw [y, foxDerivative_of_of, if_neg (by decide)]

theorem foxDerivative_y_x :
    foxDerivativeB (1 : Fin 2) (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) x) = 0 := by
  rw [x, foxDerivative_of_of, if_neg (by decide)]

theorem foxDerivative_y_y :
    foxDerivativeB (1 : Fin 2) (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) y) = 1 := by
  rw [y, foxDerivative_of_of, if_pos rfl]

/-- `∂(x⁻¹)/∂x = -x⁻¹`. -/
theorem foxDerivative_x_inv :
    foxDerivativeB 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) x⁻¹) =
      -MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) x⁻¹ := by
  rw [foxDerivative_of_inv, foxDerivative_x_x, mul_one]

/-- `∂(x y)/∂y = x`. -/
theorem foxDerivative_mul_snd :
    foxDerivativeB 1 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (x * y)) =
      MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) x := by
  rw [foxDerivative_of_mul, foxDerivative_y_x, foxDerivative_y_y, zero_add, mul_one]

/-- The derivative follows the left convention: `∂(y x)/∂x = y`, not `1`. -/
theorem foxDerivative_left_convention :
    foxDerivativeB 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (y * x)) =
      MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) y := by
  rw [foxDerivative_of_mul, foxDerivative_x_x, foxDerivative_x_y, zero_add, mul_one]

/-- `∂(x y x⁻¹)/∂x = 1 - x y x⁻¹`. -/
theorem foxDerivative_conj_fst :
    foxDerivativeB 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (x * y * x⁻¹)) =
      1 - MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (x * y * x⁻¹) := by
  rw [foxDerivative_of_mul, foxDerivative_of_mul, foxDerivative_of_inv, foxDerivative_x_x,
    foxDerivative_x_y]
  simp only [_root_.map_mul]
  noncomm_ring

/-- `∂(x y x⁻¹)/∂y = x`. -/
theorem foxDerivative_conj_snd :
    foxDerivativeB 1 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (x * y * x⁻¹)) =
      MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) x := by
  rw [foxDerivative_of_mul, foxDerivative_of_mul, foxDerivative_of_inv, foxDerivative_y_x,
    foxDerivative_y_y]
  simp only [_root_.map_mul]
  noncomm_ring

/-- `∂(x y x⁻¹ y⁻¹)/∂x = 1 - x y x⁻¹`. -/
theorem foxDerivative_commutator_fst :
    foxDerivativeB 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (x * y * x⁻¹ * y⁻¹)) =
      1 - MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (x * y * x⁻¹) := by
  rw [foxDerivative_of_mul, foxDerivative_of_mul, foxDerivative_of_mul, foxDerivative_of_inv,
    foxDerivative_of_inv, foxDerivative_x_x, foxDerivative_x_y]
  simp only [_root_.map_mul]
  noncomm_ring

/-- `∂(x y x⁻¹ y⁻¹)/∂y = x - x y x⁻¹ y⁻¹`. -/
theorem foxDerivative_commutator_snd :
    foxDerivativeB 1 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (x * y * x⁻¹ * y⁻¹)) =
      MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) x -
        MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (x * y * x⁻¹ * y⁻¹) := by
  rw [foxDerivative_of_mul, foxDerivative_of_mul, foxDerivative_of_mul, foxDerivative_of_inv,
    foxDerivative_of_inv, foxDerivative_y_x, foxDerivative_y_y]
  simp only [_root_.map_mul]
  noncomm_ring

/-- The homomorphism from the free group of rank two to the infinite cyclic group that sends both
generators to the generator `t`. -/
noncomputable def both : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd 1

theorem both_x : both x = Multiplicative.ofAdd 1 := by simp [both, x]

theorem both_y : both y = Multiplicative.ofAdd 1 := by simp [both, y]

/-- The homomorphism from the free group of rank two to the infinite cyclic group that sends the
first generator to `t` and the second to `1`. -/
noncomputable def fstOnly : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i = 0 then Multiplicative.ofAdd 1 else 1

theorem fstOnly_x : fstOnly x = Multiplicative.ofAdd 1 := by simp [fstOnly, x]

theorem fstOnly_y : fstOnly y = 1 := by simp [fstOnly, y]

theorem laurentRow_x (ψ : FreeGroup (Fin 2) →* Multiplicative ℤ) :
    laurentRow ψ x = Pi.single 0 1 :=
  laurentRow_of ψ 0

theorem laurentRow_y (ψ : FreeGroup (Fin 2) →* Multiplicative ℤ) :
    laurentRow ψ y = Pi.single 1 1 :=
  laurentRow_of ψ 1

theorem foxRow_x {H : Type*} [Group H] (f : FreeGroup (Fin 2) →* H) :
    foxRow f x = Pi.single 0 1 :=
  foxRow_of f 0

theorem foxRow_y {H : Type*} [Group H] (f : FreeGroup (Fin 2) →* H) :
    foxRow f y = Pi.single 1 1 :=
  foxRow_of f 1

/-- The relator `x y x (y x y)⁻¹` of the trefoil group `⟨x, y | x y x = y x y⟩`. -/
noncomputable def trefoilRelator : FreeGroup (Fin 2) := x * y * x * (y * x * y)⁻¹

/-- The Alexander matrix of the presentation `⟨x, y | x y x = y x y⟩` of the trefoil group, read
in `ℤ[t, t⁻¹]` along the homomorphism `χ` of the abelianised group that sends both generators to
`t`: the row `(t² - t + 1, -(t² - t + 1))`. -/
theorem matrix_trefoil
    (χ : Abelianization (PresentedGroup (Set.range fun _ : Fin 1 => trefoilRelator)) →*
      Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = both) :
    (matrix (fun _ : Fin 1 => trefoilRelator)).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ)) =
      !![T 2 - T 1 + 1, -(T 2 - T 1 + 1)] := by
  rw [map_lift_matrix, hχ]
  refine Matrix.ext fun i j => ?_
  rw [laurentMatrix_row]
  simp only [trefoilRelator, laurentRow_mul, laurentRow_inv, _root_.map_mul, _root_.map_inv, both_x,
    both_y, laurentRow_x, laurentRow_y]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul,
    toAdd_mul, toAdd_ofAdd, toAdd_inv]
  fin_cases i
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one, mul_add, mul_neg, ← T_add,
      ← mul_assoc]
    norm_num
    ring
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, mul_one, mul_add, mul_neg, ← T_add,
      ← mul_assoc]
    norm_num
    ring

/-- Such a homomorphism exists: the relator of the trefoil presentation is sent to `1` when both
generators are sent to `t`. -/
theorem exists_matrix_trefoil :
    ∃ χ : Abelianization (PresentedGroup (Set.range fun _ : Fin 1 => trefoilRelator)) →*
        Multiplicative ℤ,
      χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = both ∧
        (matrix (fun _ : Fin 1 => trefoilRelator)).map
            (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ)) =
          !![T 2 - T 1 + 1, -(T 2 - T 1 + 1)] := by
  obtain ⟨χ, hχ⟩ := exists_comp_abelianization_mk_eq (fun _ : Fin 1 => trefoilRelator) both
    (fun _ => by simp [trefoilRelator, both_x, both_y])
  exact ⟨χ, hχ, matrix_trefoil χ hχ⟩

/-- Read along the trivial homomorphism, the Alexander matrix of the trefoil presentation is the
row `(1, -1)` of the exponent sums of the relator. -/
theorem matrix_trefoil_trivial :
    (matrix (fun _ : Fin 1 => trefoilRelator)).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp 1)) = !![1, -1] := by
  rw [map_lift_matrix, MonoidHom.one_comp]
  refine Matrix.ext fun i j => ?_
  rw [laurentMatrix_row]
  simp only [trefoilRelator, laurentRow_mul, laurentRow_inv, laurentRow_x, laurentRow_y,
    MonoidHom.one_apply, toAdd_one, T_zero, one_smul]
  fin_cases i
  fin_cases j
  · simp
  · simp

/-- The relator `w x w⁻¹ y⁻¹`, with `w = x⁻¹ y x y⁻¹`, of the figure-eight knot group. -/
noncomputable def figureEightRelator : FreeGroup (Fin 2) :=
  (x⁻¹ * y * x * y⁻¹) * x * (x⁻¹ * y * x * y⁻¹)⁻¹ * y⁻¹

/-- The Alexander matrix of the two-generator presentation of the figure-eight knot group, read
in `ℤ[t, t⁻¹]` with both generators sent to `t`: the row `(-t⁻¹ + 3 - t, t⁻¹ - 3 + t)`. -/
theorem matrix_figureEight
    (χ : Abelianization (PresentedGroup (Set.range fun _ : Fin 1 => figureEightRelator)) →*
      Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = both) :
    (matrix (fun _ : Fin 1 => figureEightRelator)).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ)) =
      !![-T (-1) + 3 - T 1, T (-1) - 3 + T 1] := by
  rw [map_lift_matrix, hχ]
  refine Matrix.ext fun i j => ?_
  rw [laurentMatrix_row]
  simp only [figureEightRelator, laurentRow_mul, laurentRow_inv, _root_.map_mul, _root_.map_inv,
    both_x, both_y, laurentRow_x, laurentRow_y]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul,
    toAdd_mul, toAdd_ofAdd, toAdd_inv]
  fin_cases i
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one,
      mul_add, mul_neg, ← T_add, ← mul_assoc]
    norm_num
    ring
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, mul_one,
      mul_add, mul_neg, ← T_add, ← mul_assoc]
    norm_num
    ring

/-- The Alexander matrix of `ℤ² = ⟨x, y | x y x⁻¹ y⁻¹⟩` read in `ℤ[t, t⁻¹]` along the
homomorphism `x ↦ t`, `y ↦ 1`: the row `(0, t - 1)`. -/
theorem matrix_commutator
    (χ : Abelianization (PresentedGroup (Set.range fun _ : Fin 1 => x * y * x⁻¹ * y⁻¹)) →*
      Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = fstOnly) :
    (matrix (fun _ : Fin 1 => x * y * x⁻¹ * y⁻¹)).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ)) =
      !![0, T 1 - 1] := by
  rw [map_lift_matrix, hχ]
  refine Matrix.ext fun i j => ?_
  rw [laurentMatrix_row]
  simp only [laurentRow_mul, laurentRow_inv, _root_.map_mul, _root_.map_inv, fstOnly_x, fstOnly_y,
    laurentRow_x, laurentRow_y]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul,
    toAdd_mul, toAdd_ofAdd, toAdd_inv, toAdd_one]
  fin_cases i
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one, add_zero,
      mul_neg, ← T_add, ← mul_assoc]
    norm_num
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, mul_one, add_zero,
      mul_neg, ← T_add, ← mul_assoc]
    norm_num
    ring

/-- Rows are relators and columns are generators, the derivative is the left one, and a group
element is read as its class in the abelianised group: for the single relator `x y` the Alexander
matrix is the row `(1, x)`. -/
theorem matrix_rows_columns :
    matrix (fun _ : Fin 1 => x * y) =
      !![1, MonoidAlgebra.of ℤ _ (Abelianization.of (PresentedGroup.of 0))] := by
  refine Matrix.ext fun i j => ?_
  rw [matrix_row, foxRow_mul, foxRow_x, foxRow_y]
  fin_cases i
  fin_cases j
  · simp
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      one_ne_zero, ↓reduceIte, zero_add, smul_eq_mul, mul_one, Fin.zero_eta, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl

/-- The Alexander matrix of `ℤ² = ⟨x, y | x y x⁻¹ y⁻¹⟩` over the group ring of `ℤ²`, the ring of
Laurent polynomials in the classes of `x` and `y`: the row `(1 - y, x - 1)`. -/
theorem matrix_commutator_classes :
    matrix (fun _ : Fin 1 => x * y * x⁻¹ * y⁻¹) =
      !![1 - MonoidAlgebra.of ℤ _ (Abelianization.of (PresentedGroup.of 1)),
        MonoidAlgebra.of ℤ _ (Abelianization.of (PresentedGroup.of 0)) - 1] := by
  have hx : (Abelianization.of.comp (PresentedGroup.mk
      (Set.range fun _ : Fin 1 => x * y * x⁻¹ * y⁻¹))) x =
      Abelianization.of (PresentedGroup.of 0) := rfl
  have hy : (Abelianization.of.comp (PresentedGroup.mk
      (Set.range fun _ : Fin 1 => x * y * x⁻¹ * y⁻¹))) y =
      Abelianization.of (PresentedGroup.of 1) := rfl
  have h1 : ∀ a b : Abelianization (PresentedGroup
      (Set.range fun _ : Fin 1 => x * y * x⁻¹ * y⁻¹)),
      MonoidAlgebra.of ℤ _ a * MonoidAlgebra.of ℤ _ b * MonoidAlgebra.of ℤ _ a⁻¹ =
        MonoidAlgebra.of ℤ _ b := fun a b => by
    rw [← _root_.map_mul, ← _root_.map_mul, mul_inv_cancel_comm]
  have h2 : ∀ a b : Abelianization (PresentedGroup
      (Set.range fun _ : Fin 1 => x * y * x⁻¹ * y⁻¹)),
      MonoidAlgebra.of ℤ _ a * MonoidAlgebra.of ℤ _ b * MonoidAlgebra.of ℤ _ a⁻¹ *
        MonoidAlgebra.of ℤ _ b⁻¹ = 1 := fun a b => by
    rw [h1, ← _root_.map_mul, mul_inv_cancel, _root_.map_one]
  refine Matrix.ext fun i j => ?_
  rw [matrix_row]
  simp only [foxRow_mul, foxRow_inv, foxRow_x, foxRow_y, _root_.map_mul, _root_.map_inv, hx, hy]
  fin_cases i
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one, mul_neg, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, zero_ne_one, mul_zero,
      add_zero, neg_zero, h1, sub_eq_add_neg]
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one, mul_neg, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, mul_zero,
      add_zero, neg_zero, zero_add, h2, sub_eq_add_neg]

/-- Value. For `ℤ² = ⟨x, y | x y x⁻¹ y⁻¹⟩`, the group of the Hopf link, the two maximal minors of
the Alexander matrix over the group ring of `ℤ²` are `x - 1`, when the column of `x` is deleted,
and `1 - y`, when the column of `y` is deleted: up to the sign, the minor left after deleting the
column of a generator is `1 - x_j` for the deleted generator `x_j` itself, here with quotient
`1`.  This is the case of `det_matrix_deleted_column_mul` in two variables: a maximal minor is
divisible by `1 - tᵢ` for the component `i` of the deleted column. -/
theorem det_matrix_deleted_column_commutator :
    ((matrix (fun _ : Fin 1 => x * y * x⁻¹ * y⁻¹)).submatrix id (0 : Fin 2).succAbove).det =
        MonoidAlgebra.of ℤ _ (Abelianization.of (PresentedGroup.of 0)) - 1 ∧
      ((matrix (fun _ : Fin 1 => x * y * x⁻¹ * y⁻¹)).submatrix id (1 : Fin 2).succAbove).det =
        1 - MonoidAlgebra.of ℤ _ (Abelianization.of (PresentedGroup.of 1)) := by
  rw [matrix_commutator_classes]
  exact ⟨by rw [Matrix.det_unique]; rfl, by rw [Matrix.det_unique]; rfl⟩

end RankTwo

section General

variable {α ι : Type*} [DecidableEq α]

/-- The entries of the Alexander matrix are the images of the Fox derivatives of the relators
under the ring homomorphism induced by the map of the free group to the abelianised presented
group. -/
theorem matrix_entry (r : ι → FreeGroup α) (i : ι) (j : α) :
    matrix r i j = MonoidAlgebra.mapDomainRingHom ℤ
      (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))
      (foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (r i))) :=
  matrix_apply r i j

/-- A relator that is a generator gives a standard basis vector as its row. -/
theorem matrix_generator (a : ι → α) (i : ι) :
    matrix (fun i => FreeGroup.of (a i)) i = Pi.single (a i) 1 := by
  rw [matrix_row, foxRow_of]

/-- The fundamental relation between the columns of the Alexander matrix: the matrix annihilates
the column of the elements `x_j - 1`, since the relators are trivial in the presented group. -/
theorem matrix_mulVec [Fintype α] (r : ι → FreeGroup α) :
    (matrix r).mulVec (fun j =>
      MonoidAlgebra.of ℤ _ (Abelianization.of (PresentedGroup.of j)) - 1) = 0 :=
  matrix_mulVec_of_sub_one r

/-- With one more generator than relators, the determinants left after deleting the column `j₀`
or the column `j₁` of the Alexander matrix `Alexander.matrix r`, over the group ring of the
abelianised presented group, satisfy
`(-1) ^ j₀ det A_{j₀} (x_{j₁} - 1) = (-1) ^ j₁ det A_{j₁} (x_{j₀} - 1)`: up to sign, the quotient
of a maximal minor by `x_j - 1`, for `j` the deleted column, does not depend on `j`.  This is the
relation between the maximal minors used for the Alexander polynomial of a link in several
variables. -/
theorem det_matrix_deleted_column_mul {n : ℕ} (r : Fin n → FreeGroup (Fin (n + 1)))
    (j₀ j₁ : Fin (n + 1)) :
    (-1) ^ (j₀ : ℕ) * ((matrix r).submatrix id j₀.succAbove).det *
        (MonoidAlgebra.of ℤ _ (Abelianization.of (PresentedGroup.of j₁)) - 1) =
      (-1) ^ (j₁ : ℕ) * ((matrix r).submatrix id j₁.succAbove).det *
        (MonoidAlgebra.of ℤ _ (Abelianization.of (PresentedGroup.of j₀)) - 1) :=
  Matrix.det_submatrix_succAbove_mul_eq_of_mulVec_eq_zero (matrix r) _
    (matrix_mulVec_of_sub_one r) j₀ j₁

/-- Read in `ℤ[t, t⁻¹]` along a homomorphism `χ` of the abelianised presented group, the entries
of the Alexander matrix are the sums of the terms `c t ^ χ w` over the terms `c w` of the Fox
derivatives of the relators. -/
theorem matrix_map_entry (r : ι → FreeGroup α)
    (χ : Abelianization (PresentedGroup (Set.range r)) →* Multiplicative ℤ) (i : ι) (j : α) :
    (matrix r).map (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ)) i j =
      (foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (r i))).coeff.sum fun w c =>
        C c * T (Multiplicative.toAdd (χ (Abelianization.of (PresentedGroup.mk _ w)))) := by
  rw [map_lift_matrix, laurentMatrix_apply_sum]
  rfl

end General

section Grid

/-- The homomorphism of the free group on `x₀, …, x₅` to the infinite cyclic group with
`x₀, x₂, x₃ ↦ t` and `x₁, x₄, x₅ ↦ t⁻¹`. -/
noncomputable def gridHom : FreeGroup (Fin 6) →* Multiplicative ℤ :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (![1, -1, 1, 1, -1, -1] i)

theorem gridHom_of (i : Fin 6) :
    gridHom (FreeGroup.of i) = Multiplicative.ofAdd (![1, -1, 1, 1, -1, -1] i) := by
  simp [gridHom]

/-- The five relators `x₂ x₅`, `x₁ x₂ x₃ x₅`, `x₀ x₁ x₃ x₅`, `x₀ x₃ x₄ x₅`, `x₀ x₄` of a
presentation of the figure-eight knot group read from a grid diagram. -/
noncomputable def gridRelator : Fin 5 → FreeGroup (Fin 6) :=
  ![FreeGroup.of 2 * FreeGroup.of 5,
    FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 3 * FreeGroup.of 5,
    FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 3 * FreeGroup.of 5,
    FreeGroup.of 0 * FreeGroup.of 3 * FreeGroup.of 4 * FreeGroup.of 5,
    FreeGroup.of 0 * FreeGroup.of 4]

/-- The Alexander matrix of the grid presentation, read in `ℤ[t, t⁻¹]` along the homomorphism
with `x₀, x₂, x₃ ↦ t` and `x₁, x₄, x₅ ↦ t⁻¹`: the entries are the images of the initial portions
of the relators. -/
theorem matrix_grid
    (χ : Abelianization (PresentedGroup (Set.range gridRelator)) →*
      Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = gridHom) :
    (matrix gridRelator).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ)) =
      !![0, 0, 1, 0, 0, T 1;
         0, 1, T (-1), 1, 0, T 1;
         1, T 1, 0, 1, 0, T 1;
         1, 0, 0, T 1, T 2, T 1;
         1, 0, 0, 0, T 1, 0] := by
  rw [map_lift_matrix, hχ]
  refine Matrix.ext fun i j => ?_
  rw [laurentMatrix_row]
  fin_cases i <;> fin_cases j <;>
  simp [gridRelator, laurentRow_mul, laurentRow_of, gridHom_of]

/-- The relators of the grid presentation are killed by the homomorphism `gridHom`. -/
theorem gridHom_gridRelator (i : Fin 5) : gridHom (gridRelator i) = 1 := by
  fin_cases i <;> simp [gridRelator, gridHom_of]

/-- A homomorphism of the abelianised group of the grid presentation to `⟨t⟩` with
`x₀, x₂, x₃ ↦ t` and `x₁, x₄, x₅ ↦ t⁻¹` is bijective: the abelianised group is infinite cyclic,
generated by the class of `x₀`. -/
theorem bijective_of_comp_eq_gridHom
    (χ : Abelianization (PresentedGroup (Set.range gridRelator)) →* Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = gridHom) :
    Function.Bijective χ := by
  have hval : ∀ j : Fin 6, χ (Abelianization.of (PresentedGroup.of j)) =
      Multiplicative.ofAdd (![1, -1, 1, 1, -1, -1] j) := fun j => by
    rw [← gridHom_of, ← hχ]
    rfl
  have hrel : ∀ i : Fin 5, (Abelianization.of (PresentedGroup.mk (Set.range gridRelator)
      (gridRelator i)) : Abelianization (PresentedGroup (Set.range gridRelator))) = 1 := fun i => by
    rw [PresentedGroup.one_of_mem (Set.mem_range_self i), _root_.map_one]
  have h0 : Abelianization.of (PresentedGroup.of 2) * Abelianization.of (PresentedGroup.of 5) =
      (1 : Abelianization (PresentedGroup (Set.range gridRelator))) := hrel 0
  have h1 : Abelianization.of (PresentedGroup.of 1) * Abelianization.of (PresentedGroup.of 2) *
      Abelianization.of (PresentedGroup.of 3) * Abelianization.of (PresentedGroup.of 5) =
      (1 : Abelianization (PresentedGroup (Set.range gridRelator))) := hrel 1
  have h2 : Abelianization.of (PresentedGroup.of 0) * Abelianization.of (PresentedGroup.of 1) *
      Abelianization.of (PresentedGroup.of 3) * Abelianization.of (PresentedGroup.of 5) =
      (1 : Abelianization (PresentedGroup (Set.range gridRelator))) := hrel 2
  have h3 : Abelianization.of (PresentedGroup.of 0) * Abelianization.of (PresentedGroup.of 3) *
      Abelianization.of (PresentedGroup.of 4) * Abelianization.of (PresentedGroup.of 5) =
      (1 : Abelianization (PresentedGroup (Set.range gridRelator))) := hrel 3
  have h4 : Abelianization.of (PresentedGroup.of 0) * Abelianization.of (PresentedGroup.of 4) =
      (1 : Abelianization (PresentedGroup (Set.range gridRelator))) := hrel 4
  have e4 := eq_inv_of_mul_eq_one_right h4
  rw [e4, mul_inv_cancel_comm] at h3
  have e23 := mul_right_cancel (h0.trans h3.symm)
  rw [mul_assoc (_ * _), h3, mul_one] at h1
  rw [← e23, mul_assoc (Abelianization.of (PresentedGroup.of 0)), h1, mul_one] at h2
  have e5 := eq_inv_of_mul_eq_one_right h2
  have e3 := eq_inv_of_mul_eq_one_left h3
  rw [e5, inv_inv] at e3
  have e2 := e23.trans e3
  rw [e2] at h1
  have e1 := eq_inv_of_mul_eq_one_left h1
  have hcomp : ((zpowersHom _ (Abelianization.of (PresentedGroup.of 0))).comp χ) =
      MonoidHom.id (Abelianization (PresentedGroup (Set.range gridRelator))) := by
    refine Abelianization.hom_ext _ _ (PresentedGroup.ext fun j => ?_)
    change zpowersHom _ (Abelianization.of (PresentedGroup.of 0))
      (χ (Abelianization.of (PresentedGroup.of j))) = Abelianization.of (PresentedGroup.of j)
    rw [hval, zpowersHom_apply, toAdd_ofAdd]
    fin_cases j
    · simp
    · simp [e1]
    · simp [e2]
    · simp [e3]
    · simp [e4]
    · simp [e5]
  refine ⟨fun u v huv => ?_, fun z => ?_⟩
  · have hu := DFunLike.congr_fun hcomp u
    have hv := DFunLike.congr_fun hcomp v
    rw [MonoidHom.comp_apply, MonoidHom.id_apply] at hu hv
    rw [← hu, ← hv, huv]
  · refine ⟨Abelianization.of (PresentedGroup.of 0) ^ Multiplicative.toAdd z, ?_⟩
    rw [map_zpow, hval]
    change Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd z = z
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- The passage's example: the abelianised group of the grid presentation is identified with the
infinite cyclic group `⟨t⟩` by an isomorphism sending `x₀, x₂, x₃` to `t` and `x₁, x₄, x₅` to
`t⁻¹`, and under the induced identification of its group ring with `ℤ[t, t⁻¹]` the Alexander
matrix of the presentation is the displayed matrix. -/
theorem exists_mulEquiv_matrix_grid :
    ∃ χ : Abelianization (PresentedGroup (Set.range gridRelator)) ≃* Multiplicative ℤ,
      (∀ j, χ (Abelianization.of (PresentedGroup.of j)) =
        Multiplicative.ofAdd (![1, -1, 1, 1, -1, -1] j)) ∧
        (matrix gridRelator).map
            (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ.toMonoidHom)) =
          !![0, 0, 1, 0, 0, T 1;
             0, 1, T (-1), 1, 0, T 1;
             1, T 1, 0, 1, 0, T 1;
             1, 0, 0, T 1, T 2, T 1;
             1, 0, 0, 0, T 1, 0] := by
  obtain ⟨χ, hχ⟩ := exists_comp_abelianization_mk_eq gridRelator gridHom gridHom_gridRelator
  refine ⟨MulEquiv.ofBijective χ (bijective_of_comp_eq_gridHom χ hχ), fun j => ?_,
    matrix_grid χ hχ⟩
  change χ (Abelianization.of (PresentedGroup.of j)) = _
  rw [← gridHom_of, ← hχ]
  rfl

/-- A determinant of size five over a commutative ring. -/
theorem det_five {R : Type*} [CommRing R] (t s : R) :
    Matrix.det !![0, 0, 1, 0, 0; 0, 1, s, 1, 0; 1, t, 0, 1, 0; 1, 0, 0, t, t ^ 2; 1, 0, 0, 0, t] =
      t * (t ^ 2 - 3 * t + 1) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring_nf

/-- Deleting the last column of the Alexander matrix of the grid presentation leaves a square
matrix with determinant `t (t² - 3 t + 1)`, the Alexander polynomial of the figure-eight knot up
to the unit `t`. -/
theorem det_matrix_grid
    (χ : Abelianization (PresentedGroup (Set.range gridRelator)) →* Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = gridHom) :
    (((matrix gridRelator).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ))).submatrix id
          (Fin.castSucc : Fin 5 → Fin 6)).det =
      T 1 * (T 2 - 3 * T 1 + 1) := by
  have h : ((matrix gridRelator).map
      (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ))).submatrix id
        (Fin.castSucc : Fin 5 → Fin 6) =
      !![0, 0, 1, 0, 0; 0, 1, T (-1), 1, 0; 1, T 1, 0, 1, 0; 1, 0, 0, T 1, T 1 ^ 2;
        1, 0, 0, 0, T 1] := by
    rw [matrix_grid χ hχ]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [T_pow]
  rw [h, det_five, T_pow]
  norm_num

/-- The generator `x_i` of the free group on `x₀, …, x₅`, as an element of the group ring. -/
noncomputable def gen (i : Fin 6) : MonoidAlgebra ℤ (FreeGroup (Fin 6)) :=
  MonoidAlgebra.of ℤ (FreeGroup (Fin 6)) (FreeGroup.of i)

/-- The matrix of the Fox derivatives of the relators of the grid presentation, before
abelianising: each entry is the initial portion of the relator before the generator. -/
theorem foxDerivative_grid :
    (Matrix.of fun i j =>
        foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup (Fin 6)) (gridRelator i))) =
      !![0, 0, 1, 0, 0, gen 2;
         0, 1, gen 1, gen 1 * gen 2, 0, gen 1 * gen 2 * gen 3;
         1, gen 0, 0, gen 0 * gen 1, 0, gen 0 * gen 1 * gen 3;
         1, 0, 0, gen 0, gen 0 * gen 3, gen 0 * gen 3 * gen 4;
         1, 0, 0, 0, gen 0, 0] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
  simp [gridRelator, gen, foxDerivative_mul, sum_coeff_of, foxDerivative_of_of,
    -MonoidAlgebra.of_apply]

end Grid

section Ideal

/-- The first elementary ideal of the Alexander matrix of the trefoil presentation
`⟨x, y | x y x = y x y⟩`, read in `ℤ[t, t⁻¹]` with both generators sent to `t`, is generated by
`t² - t + 1`. -/
theorem elementaryIdeal_one_matrix_trefoil
    (χ : Abelianization (PresentedGroup (Set.range fun _ : Fin 1 => trefoilRelator)) →*
      Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = both) :
    ((matrix (fun _ : Fin 1 => trefoilRelator)).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ))).elementaryIdeal 1 =
      Ideal.span {T 2 - T 1 + 1} := by
  rw [matrix_trefoil χ hχ, Matrix.elementaryIdeal_eq_span_entries 1 _ (by simp)]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro p ⟨⟨i, j⟩, rfl⟩
    fin_cases i
    fin_cases j
    · exact Ideal.subset_span rfl
    · exact (Ideal.neg_mem_iff _).2 (Ideal.subset_span rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨(0, 0), rfl⟩

/-- The first elementary ideal of the Alexander matrix of the trefoil presentation is a proper
ideal: `t² - t + 1` is not of the form `± t ^ n`. -/
theorem elementaryIdeal_one_matrix_trefoil_ne_top
    (χ : Abelianization (PresentedGroup (Set.range fun _ : Fin 1 => trefoilRelator)) →*
      Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = both) :
    ((matrix (fun _ : Fin 1 => trefoilRelator)).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ))).elementaryIdeal 1 ≠
      ⊤ := by
  rw [elementaryIdeal_one_matrix_trefoil χ hχ, Ne, Ideal.span_singleton_eq_top,
    LaurentPolynomial.int_isUnit_iff]
  rintro ⟨n, h | h⟩
  · have h0 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 0) h
    have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 2) h
    rw [← T_zero] at h0 h2
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, T_apply] at h0 h2
    split_ifs at h0 h2 <;> omega
  · have h0 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 0) h
    have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 2) h
    rw [← T_zero] at h0 h2
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_neg, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.sub_apply,
      T_apply] at h0 h2
    split_ifs at h0 h2 <;> omega

/-- The homomorphism of the free group on `a, b` to the infinite cyclic group with `a ↦ t³` and
`b ↦ t²`. -/
noncomputable def torusHom : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (![3, 2] i)

theorem torusHom_x : torusHom x = Multiplicative.ofAdd 3 := by simp [torusHom, x]

theorem torusHom_y : torusHom y = Multiplicative.ofAdd 2 := by simp [torusHom, y]

/-- The relator `a a (b b b)⁻¹` of the presentation `⟨a, b | a² = b³⟩` of the trefoil group. -/
noncomputable def torusRelator : FreeGroup (Fin 2) := x * x * (y * y * y)⁻¹

/-- The Alexander matrix of the presentation `⟨a, b | a² = b³⟩` of the trefoil group, with
`a ↦ t³` and `b ↦ t²`: the row `(1 + t³, -(1 + t² + t⁴))`. -/
theorem matrix_torus
    (χ : Abelianization (PresentedGroup (Set.range fun _ : Fin 1 => torusRelator)) →*
      Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = torusHom) :
    (matrix (fun _ : Fin 1 => torusRelator)).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ)) =
      !![1 + T 3, -(1 + T 2 + T 4)] := by
  rw [map_lift_matrix, hχ]
  refine Matrix.ext fun i j => ?_
  rw [laurentMatrix_row]
  simp only [torusRelator, laurentRow_mul, laurentRow_inv, _root_.map_mul, _root_.map_inv,
    torusHom_x, torusHom_y, laurentRow_x, laurentRow_y]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul,
    toAdd_mul, toAdd_ofAdd, toAdd_inv]
  fin_cases i
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one, mul_add, mul_neg, ← T_add,
      ← mul_assoc]
    norm_num
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, mul_one, mul_add, mul_neg, ← T_add]
    norm_num

/-- The presentation `⟨a, b | a² = b³⟩` of the trefoil group has the same first elementary ideal
as the presentation `⟨x, y | x y x = y x y⟩`: the two entries `1 + t³ = (1 + t) (t² - t + 1)` and
`1 + t² + t⁴ = (t² + t + 1) (t² - t + 1)` generate the ideal of `t² - t + 1`. -/
theorem elementaryIdeal_one_matrix_torus
    (χ : Abelianization (PresentedGroup (Set.range fun _ : Fin 1 => torusRelator)) →*
      Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = torusHom) :
    ((matrix (fun _ : Fin 1 => torusRelator)).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ))).elementaryIdeal 1 =
      Ideal.span {T 2 - T 1 + 1} := by
  have h3 : (1 + T 3 : ℤ[T;T⁻¹]) = (1 + T 1) * (T 2 - T 1 + 1) := by
    simp only [mul_add, add_mul, mul_sub, mul_one, one_mul, ← T_add]
    norm_num
    ring
  have h4 : (1 + T 2 + T 4 : ℤ[T;T⁻¹]) = (T 2 + T 1 + 1) * (T 2 - T 1 + 1) := by
    simp only [mul_add, add_mul, mul_sub, mul_one, one_mul, ← T_add]
    norm_num
    ring
  have h1 : (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) = (1 + T 2 + T 4) - T 1 * (1 + T 3) := by
    simp only [mul_add, mul_one, ← T_add]
    norm_num
    ring
  rw [matrix_torus χ hχ, Matrix.elementaryIdeal_eq_span_entries 1 _ (by simp)]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro p ⟨⟨i, j⟩, rfl⟩
    fin_cases i
    fin_cases j
    · exact Ideal.mem_span_singleton.2 ⟨1 + T 1, by rw [mul_comm]; exact h3⟩
    · exact (Ideal.neg_mem_iff _).2 (Ideal.mem_span_singleton.2
        ⟨T 2 + T 1 + 1, by rw [mul_comm]; exact h4⟩)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, h1]
    refine Ideal.sub_mem _ ?_ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(0, 0), rfl⟩))
    exact (Ideal.neg_mem_iff _).1 (Ideal.subset_span ⟨(0, 1), rfl⟩)

/-- The first elementary ideal of the Alexander matrix of the grid presentation of the
figure-eight knot group is generated by `t² - 3 t + 1`: with one more generator than relators it
is generated by the determinant left after deleting one column. -/
theorem elementaryIdeal_one_matrix_grid
    (χ : Abelianization (PresentedGroup (Set.range gridRelator)) →* Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = gridHom) :
    ((matrix gridRelator).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ))).elementaryIdeal 1 =
      Ideal.span {T 2 - 3 * T 1 + 1} := by
  have hu : IsUnit (geom (Multiplicative.toAdd (gridHom (FreeGroup.of (Fin.last 5))))) := by
    rw [gridHom_of]
    exact isUnit_geom_neg_one
  have hdet := det_matrix_grid χ hχ
  rw [map_lift_matrix, hχ] at hdet ⊢
  rw [elementaryIdeal_one_laurentMatrix_eq_span_det gridHom gridRelator gridHom_gridRelator
    (Fin.last 5) hu, Fin.succAbove_last, hdet]
  exact Ideal.span_singleton_mul_left_unit (isUnit_T 1) _

/-- The Alexander matrix of `⟨x, y | y³, x y x⁻¹ y⟩`, a semidirect product of the cyclic group of
order three by the infinite cyclic group, for the homomorphism `x ↦ t`, `y ↦ 1`: the rows
`(0, 3)` and `(0, t + 1)`. -/
theorem matrix_semidirect
    (χ : Abelianization (PresentedGroup (Set.range ![y * y * y, x * y * x⁻¹ * y])) →*
      Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = fstOnly) :
    (matrix ![y * y * y, x * y * x⁻¹ * y]).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ)) =
      !![0, 3; 0, T 1 + 1] := by
  rw [map_lift_matrix, hχ]
  refine Matrix.ext fun i j => ?_
  rw [laurentMatrix_row]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, laurentRow_mul, _root_.map_mul,
      fstOnly_y, laurentRow_y]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, toAdd_mul, toAdd_one]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, add_zero]
      rfl
    · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, mul_one, add_zero, T_zero]
      norm_num
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, laurentRow_mul,
      laurentRow_inv, _root_.map_mul, _root_.map_inv, fstOnly_x, fstOnly_y, laurentRow_x,
      laurentRow_y]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul,
      toAdd_mul, toAdd_ofAdd, toAdd_inv, toAdd_one]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, zero_ne_one, mul_one, mul_zero, add_zero,
        mul_neg, ← T_add]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero,
        zero_add, neg_zero]
      norm_num

/-- Such a homomorphism exists: `x ↦ t`, `y ↦ 1` sends the relators `y³` and `x y x⁻¹ y` to
`1`. -/
theorem exists_matrix_semidirect :
    ∃ χ : Abelianization (PresentedGroup (Set.range ![y * y * y, x * y * x⁻¹ * y])) →*
        Multiplicative ℤ,
      χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = fstOnly ∧
        (matrix ![y * y * y, x * y * x⁻¹ * y]).map
            (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ)) =
          !![0, 3; 0, T 1 + 1] := by
  obtain ⟨χ, hχ⟩ := exists_comp_abelianization_mk_eq ![y * y * y, x * y * x⁻¹ * y] fstOnly
    (fun i => by fin_cases i <;> simp [fstOnly_x, fstOnly_y])
  exact ⟨χ, hχ, matrix_semidirect χ hχ⟩

/-- The first elementary ideal of the Alexander matrix of `⟨x, y | y³, x y x⁻¹ y⟩` is the ideal
`(3, t + 1)`. -/
theorem elementaryIdeal_one_matrix_semidirect
    (χ : Abelianization (PresentedGroup (Set.range ![y * y * y, x * y * x⁻¹ * y])) →*
      Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = fstOnly) :
    ((matrix ![y * y * y, x * y * x⁻¹ * y]).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp χ))).elementaryIdeal 1 =
      Ideal.span {3, T 1 + 1} := by
  rw [matrix_semidirect χ hχ, Matrix.elementaryIdeal_eq_span_entries 1 _ (by simp)]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro p ⟨⟨i, j⟩, rfl⟩
    fin_cases i <;> fin_cases j
    · exact Ideal.zero_mem _
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.zero_mem _
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · rw [Ideal.span_le]
    rintro p (rfl | rfl)
    · exact Ideal.subset_span ⟨(0, 1), rfl⟩
    · exact Ideal.subset_span ⟨(1, 1), rfl⟩

/-- The first elementary ideal of an Alexander matrix need not be principal: for the relators
`y³` and `x y x⁻¹ y` and the homomorphism `x ↦ t`, `y ↦ 1` it is the ideal `(3, t + 1)`, which is
not principal. -/
theorem not_isPrincipal_elementaryIdeal_one_matrix_semidirect
    (χ : Abelianization (PresentedGroup (Set.range ![y * y * y, x * y * x⁻¹ * y])) →*
      Multiplicative ℤ)
    (hχ : χ.comp (Abelianization.of.comp (PresentedGroup.mk _)) = fstOnly) :
    ¬ (((matrix ![y * y * y, x * y * x⁻¹ * y]).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _
          ((AddMonoidAlgebra.of ℤ ℤ).comp χ))).elementaryIdeal 1).IsPrincipal := by
  rw [elementaryIdeal_one_matrix_semidirect χ hχ]
  rintro ⟨d, hd⟩
  have hd' : Ideal.span {(3 : ℤ[T;T⁻¹]), T 1 + 1} = Ideal.span {d} := hd
  have h3 : (3 : ℤ[T;T⁻¹]) ∈ Ideal.span {d} := by
    rw [← hd']
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hT : (T 1 + 1 : ℤ[T;T⁻¹]) ∈ Ideal.span {d} := by
    rw [← hd']
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hdI : d ∈ Ideal.span {(3 : ℤ[T;T⁻¹]), T 1 + 1} := by
    rw [hd']
    exact Ideal.mem_span_singleton_self d
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 h3
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hT
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hdI
  have hev3 : eval₂ (RingHom.id ℤ) (-1) (3 : ℤ[T;T⁻¹]) = 3 := map_ofNat _ 3
  have hevT : eval₂ (RingHom.id ℤ) (-1) (T 1 + 1 : ℤ[T;T⁻¹]) = 0 := by
    rw [_root_.map_add, _root_.map_one, eval₂_T]
    simp
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [mul_zero] at he
    have h := congrArg (eval₂ (RingHom.id ℤ) (-1)) he
    rw [_root_.map_zero, hev3] at h
    omega
  have key : e * (T 1 + 1) = C 3 * f := by
    apply mul_right_cancel₀ hd0
    have hC : (C 3 : ℤ[T;T⁻¹]) = 3 := map_ofNat C 3
    rw [hC]
    calc e * (T 1 + 1) * d = (e * d) * (T 1 + 1) := by ring
      _ = 3 * (f * d) := by rw [he, hf]
      _ = 3 * f * d := by ring
  have hder := congrArg (fun p => eval₂ (RingHom.id ℤ) (-1) (derivative p)) key
  simp only [derivative_mul, derivative_C, _root_.map_add, derivative_TB, derivative_one, zero_mul,
    zero_add, _root_.map_mul, hevT, mul_zero, one_smul, sub_self, T_zero, mul_one, add_zero,
    eval₂_C, RingHom.id_apply] at hder
  have hevd := congrArg (eval₂ (RingHom.id ℤ) (-1)) hab
  rw [_root_.map_add, _root_.map_mul, _root_.map_mul, hev3, hevT, mul_zero, add_zero] at hevd
  have hev := congrArg (eval₂ (RingHom.id ℤ) (-1)) he
  rw [_root_.map_mul, hev3, hder, ← hevd] at hev
  have h9 : (3 : ℤ) = 9 * (eval₂ (RingHom.id ℤ) (-1) (derivative f) *
      eval₂ (RingHom.id ℤ) (-1) a) := by
    rw [← hev]
    ring
  omega

/-- The first elementary ideal of the Alexander matrix, read in `ℤ[t, t⁻¹]`, is an invariant of
the group with its homomorphism onto the infinite cyclic group: two presentations of a group `G`
give the same ideal. -/
theorem elementaryIdeal_one_matrix_presentation {G : Type*} [Group G]
    (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    {α ι α' ι' : Type*} [DecidableEq α] [Fintype α] [DecidableEq α'] [Fintype α']
    (r : ι → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (r' : ι' → FreeGroup α') (e' : PresentedGroup (Set.range r') ≃* G) :
    ((matrix r).map (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp
        (Abelianization.lift (φ.comp e.toMonoidHom))))).elementaryIdeal 1 =
      ((matrix r').map (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp
        (Abelianization.lift (φ.comp e'.toMonoidHom))))).elementaryIdeal 1 := by
  rw [map_lift_matrix_of_mulEquiv, map_lift_matrix_of_mulEquiv]
  exact elementaryIdeal_one_laurentMatrix_eq_of_presentations r _
    (surjective_comp_presentedGroup_mk (Set.range r) e)
    (ker_comp_presentedGroup_mk (Set.range r) e) φ r' _
    (surjective_comp_presentedGroup_mk (Set.range r') e')
    (ker_comp_presentedGroup_mk (Set.range r') e') hφ

/-- For a group with a presentation with one more generator than relators, such as the
presentations of knot groups read from diagrams, the first elementary ideal of the Alexander
matrix of every finite presentation, read in `ℤ[t, t⁻¹]`, is principal. -/
theorem isPrincipal_elementaryIdeal_one_matrix {G : Type*} [Group G]
    (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    {n₀ : ℕ} (r₀ : Fin n₀ → FreeGroup (Fin (n₀ + 1))) (e₀ : PresentedGroup (Set.range r₀) ≃* G)
    {n m : ℕ} (r : Fin m → FreeGroup (Fin n)) (e : PresentedGroup (Set.range r) ≃* G) :
    (Matrix.elementaryIdeal 1
      ((matrix r).map (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp
        (Abelianization.lift (φ.comp e.toMonoidHom)))))).IsPrincipal := by
  have h := (elementaryIdeal_one_matrix_of_deficiency_one φ hφ r₀ e₀ r e r e).2.2.1
  rw [map_groupRingHom_matrix_of_mulEquiv] at h
  rwa [map_lift_matrix_of_mulEquiv]

/-- With one more generator than relators, deleting from the Alexander matrix, read in
`ℤ[t, t⁻¹]`, the column of one or another generator sent to `t` or `t⁻¹` gives determinants that
differ by a factor `± t ^ k`. -/
theorem det_matrix_deleted_column {n : ℕ} (r : Fin n → FreeGroup (Fin (n + 1)))
    (χ : Abelianization (PresentedGroup (Set.range r)) →* Multiplicative ℤ) (j₀ j₁ : Fin (n + 1))
    (h₀ : χ (Abelianization.of (PresentedGroup.of j₀)) = Multiplicative.ofAdd 1 ∨
      χ (Abelianization.of (PresentedGroup.of j₀)) = Multiplicative.ofAdd (-1))
    (h₁ : χ (Abelianization.of (PresentedGroup.of j₁)) = Multiplicative.ofAdd 1 ∨
      χ (Abelianization.of (PresentedGroup.of j₁)) = Multiplicative.ofAdd (-1)) :
    ∃ k : ℤ,
      (((matrix r).map (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _
          ((AddMonoidAlgebra.of ℤ ℤ).comp χ))).submatrix id j₁.succAbove).det =
          T k * (((matrix r).map (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _
            ((AddMonoidAlgebra.of ℤ ℤ).comp χ))).submatrix id j₀.succAbove).det ∨
        (((matrix r).map (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _
          ((AddMonoidAlgebra.of ℤ ℤ).comp χ))).submatrix id j₁.succAbove).det =
          -(T k * (((matrix r).map (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _
            ((AddMonoidAlgebra.of ℤ ℤ).comp χ))).submatrix id j₀.succAbove).det) := by
  rw [map_lift_matrix]
  refine det_submatrix_succAbove_eq_T_mul _ r (fun i => ?_) j₀ j₁ h₀ h₁
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
    PresentedGroup.one_of_mem (Set.mem_range_self i), _root_.map_one, _root_.map_one]

/-- For a presentation with one more generator than relators, the determinant left after deleting
from the Alexander matrix, read in `ℤ[t, t⁻¹]`, the column of a generator sent to `t` or `t⁻¹` is
an order of the Alexander module of the presented group: the Alexander polynomial is the
determinant of a maximal minor. -/
theorem isOrder_module_det_matrix_deleted_column {n : ℕ} (r : Fin n → FreeGroup (Fin (n + 1)))
    (φ : PresentedGroup (Set.range r) →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (j₀ : Fin (n + 1))
    (hj₀ : φ (PresentedGroup.of j₀) = Multiplicative.ofAdd 1 ∨
      φ (PresentedGroup.of j₀) = Multiplicative.ofAdd (-1)) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ)
      (((matrix r).map (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _
        ((AddMonoidAlgebra.of ℤ ℤ).comp (Abelianization.lift φ)))).submatrix id
          j₀.succAbove).det := by
  have h := isOrder_module_det_submatrix r (PresentedGroup.mk _) (PresentedGroup.mk_surjective _)
    (QuotientGroup.ker_mk' _) φ hφ j₀ hj₀
  have hc : (Abelianization.lift φ).comp
      (Abelianization.of.comp (PresentedGroup.mk (Set.range r))) =
      φ.comp (PresentedGroup.mk (Set.range r)) := by
    ext a
    simp
  rw [map_lift_matrix, hc]
  exact h

/-- The homomorphism of the trefoil group `⟨x, y | x y x = y x y⟩` to the infinite cyclic group
that sends both generators to `t`. -/
noncomputable def trefoilGroupHom :
    PresentedGroup (Set.range fun _ : Fin 1 => trefoilRelator) →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) (by
    rintro _ ⟨i, rfl⟩
    change both trefoilRelator = 1
    simp [trefoilRelator, both_x, both_y])

theorem trefoilGroupHom_comp_mk :
    trefoilGroupHom.comp (PresentedGroup.mk _) = both := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  change trefoilGroupHom (PresentedGroup.of i) = both (FreeGroup.of i)
  rw [trefoilGroupHom, PresentedGroup.toGroup.of, both, FreeGroup.lift_apply_of]

theorem trefoilGroupHom_surjective : Function.Surjective trefoilGroupHom := by
  intro z
  refine ⟨PresentedGroup.of 0 ^ Multiplicative.toAdd z, ?_⟩
  rw [map_zpow, trefoilGroupHom, PresentedGroup.toGroup.of, ← ofAdd_zsmul, smul_eq_mul, mul_one,
    ofAdd_toAdd]

/-- The homomorphism of the abelianised trefoil group induced by `trefoilGroupHom` sends both
generators to `t`. -/
theorem lift_trefoilGroupHom_comp :
    (Abelianization.lift trefoilGroupHom).comp
        (Abelianization.of.comp (PresentedGroup.mk _)) = both := by
  rw [← trefoilGroupHom_comp_mk]
  ext a
  simp

/-- The Alexander module of the trefoil group `⟨x, y | x y x = y x y⟩` has order `t² - t + 1`, the
generator of the first elementary ideal of the Alexander matrix of the presentation. -/
theorem isOrder_module_trefoil :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module trefoilGroupHom trefoilGroupHom_surjective)
      (T 2 - T 1 + 1) := by
  have h := isOrder_module_iff_elementaryIdeal_one (fun _ : Fin 1 => trefoilRelator)
    (PresentedGroup.mk _) (PresentedGroup.mk_surjective _) (QuotientGroup.ker_mk' _)
    trefoilGroupHom trefoilGroupHom_surjective (T 2 - T 1 + 1)
  have hE := elementaryIdeal_one_matrix_trefoil _ lift_trefoilGroupHom_comp
  rw [map_lift_matrix, lift_trefoilGroupHom_comp] at hE
  rw [trefoilGroupHom_comp_mk, hE] at h
  exact h.2 ⟨le_rfl, fun e he => Ideal.span_singleton_le_span_singleton.1 he⟩

/-- The orders of the Alexander module of the trefoil group are the generators of the first
elementary ideal of the Alexander matrix of the presentation, read in `ℤ[t, t⁻¹]` along the
homomorphism of the abelianised group that sends both generators to `t`. -/
theorem isOrder_module_trefoil_iff (Δ : ℤ[T;T⁻¹]) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹]
        (Alexander.Module trefoilGroupHom trefoilGroupHom_surjective) Δ ↔
      ((matrix (fun _ : Fin 1 => trefoilRelator)).map
        (MonoidAlgebra.lift ℤ ℤ[T;T⁻¹] _ ((AddMonoidAlgebra.of ℤ ℤ).comp
          (Abelianization.lift trefoilGroupHom)))).elementaryIdeal 1 = Ideal.span {Δ} := by
  have h := isOrder_module_iff_elementaryIdeal_one (fun _ : Fin 1 => trefoilRelator)
    (PresentedGroup.mk _) (PresentedGroup.mk_surjective _) (QuotientGroup.ker_mk' _)
    trefoilGroupHom trefoilGroupHom_surjective Δ
  have hE := elementaryIdeal_one_matrix_trefoil _ lift_trefoilGroupHom_comp
  rw [hE]
  rw [map_lift_matrix, lift_trefoilGroupHom_comp] at hE
  rw [trefoilGroupHom_comp_mk] at h
  rw [h, hE]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 (Ideal.span_singleton_le_span_singleton.2 (h2 _ le_rfl))
  · intro h1
    rw [h1]
    exact ⟨le_rfl, fun e he => Ideal.span_singleton_le_span_singleton.1 he⟩

end Ideal

end Alexander.FoxCalculusSanity
