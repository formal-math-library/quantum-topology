/-
Basic rules of the free differential calculus.
-/
import Canon.Alexander.FoxCalculus
import Canon.Alexander.GroupRing
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Rules of the free differential calculus

The Fox derivative of `Canon.Alexander.FoxCalculus` is computed, on group elements, on reduced
words.  This file proves that it can be computed on any word, and derives the product rule, the
derivation law on the group ring, uniqueness, the fundamental formula, the chain rule and
Taylor's formula with remainder.
-/

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

open MonoidAlgebra

/-- The derivative of the empty word is zero. -/
theorem foxDerivativeWord_nil (j : α) : foxDerivativeWord j ([] : List (α × Bool)) = 0 := rfl

/-- Recursion rule for the derivative of a word. -/
theorem foxDerivativeWord_cons (j : α) (a : α) (b : Bool) (L : List (α × Bool)) :
    foxDerivativeWord j ((a, b) :: L) =
      (if a = j then
          (if b then 1 else -MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(a, false)]))
        else 0) +
        MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(a, b)]) * foxDerivativeWord j L := rfl

/-- Product rule for concatenated words. -/
theorem foxDerivativeWord_append (j : α) (L₁ L₂ : List (α × Bool)) :
    foxDerivativeWord j (L₁ ++ L₂) =
      foxDerivativeWord j L₁ +
        MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk L₁) * foxDerivativeWord j L₂ := by
  induction L₁ with
  | nil =>
    rw [List.nil_append, foxDerivativeWord_nil, ← FreeGroup.one_eq_mk, _root_.map_one, one_mul,
      zero_add]
  | cons x L ih =>
    obtain ⟨a, b⟩ := x
    have h : (FreeGroup.mk ((a, b) :: L) : FreeGroup α) =
        FreeGroup.mk [(a, b)] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk]; rfl
    rw [List.cons_append, foxDerivativeWord_cons, foxDerivativeWord_cons, ih, h, _root_.map_mul]
    noncomm_ring

/-- Cancelling a letter against its inverse does not change the derivative of a word. -/
theorem foxDerivativeWord_cancel (j : α) (a : α) (b : Bool) (L : List (α × Bool)) :
    foxDerivativeWord j ((a, b) :: (a, !b) :: L) = foxDerivativeWord j L := by
  have h1 : (FreeGroup.mk [(a, b)] : FreeGroup α) * FreeGroup.mk [(a, !b)] = 1 := by
    rw [FreeGroup.mul_mk, FreeGroup.one_eq_mk]
    exact Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []) (x := a) (b := b))
  have h2 : (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(a, b)])) *
      MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(a, !b)]) = 1 := by
    rw [← _root_.map_mul, h1, _root_.map_one]
  rw [foxDerivativeWord_cons, foxDerivativeWord_cons, mul_add, ← mul_assoc, h2, one_mul]
  by_cases h : a = j
  · cases b
    · simp only [h, if_true, Bool.not_false, Bool.false_eq_true, if_false]
      simp
    · simp only [h, if_true, Bool.not_true, Bool.false_eq_true, if_false]
      have h3 : (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(j, true)])) *
          MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(j, false)]) = 1 := by
        simpa [h] using h2
      rw [mul_neg, h3]
      simp
  · simp [h]

/-- A reduction step does not change the derivative of a word. -/
theorem foxDerivativeWord_step (j : α) {L₁ L₂ : List (α × Bool)} (h : FreeGroup.Red.Step L₁ L₂) :
    foxDerivativeWord j L₁ = foxDerivativeWord j L₂ := by
  cases h with
  | not =>
    rename_i L₁ L₂ x b
    rw [foxDerivativeWord_append, foxDerivativeWord_append, foxDerivativeWord_cancel]

/-- Reduction does not change the derivative of a word. -/
theorem foxDerivativeWord_red (j : α) {L₁ L₂ : List (α × Bool)} (h : FreeGroup.Red L₁ L₂) :
    foxDerivativeWord j L₁ = foxDerivativeWord j L₂ := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [ih, foxDerivativeWord_step j h]

/-- On a group element, the Fox derivative is the derivative of its reduced word. -/
theorem foxDerivative_of_apply (j : α) (w : FreeGroup α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w) = foxDerivativeWord j w.toWord := by
  change Finsupp.linearCombination ℤ (fun w : FreeGroup α => foxDerivativeWord j w.toWord)
    (MonoidAlgebra.of ℤ (FreeGroup α) w).coeff = _
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single,
    one_smul]

/-- The Fox derivative may be computed on any word representing the group element. -/
theorem foxDerivative_of_mk (j : α) (L : List (α × Bool)) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk L)) =
      foxDerivativeWord j L := by
  rw [foxDerivative_of_apply, FreeGroup.toWord_mk]
  exact (foxDerivativeWord_red j FreeGroup.reduce.red).symm

/-- The Fox derivative of the identity is zero. -/
theorem foxDerivative_one (j : α) : foxDerivativeB j (1 : MonoidAlgebra ℤ (FreeGroup α)) = 0 := by
  rw [← _root_.map_one (MonoidAlgebra.of ℤ (FreeGroup α)), FreeGroup.one_eq_mk, foxDerivative_of_mk,
    foxDerivativeWord_nil]

/-- The product rule on group elements: `∂(u v) = ∂u + u ∂v`. -/
theorem foxDerivative_of_mul (j : α) (u v : FreeGroup α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (u * v)) =
      foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u) +
        MonoidAlgebra.of ℤ (FreeGroup α) u *
          foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) v) := by
  induction u using Quot.inductionOn with
  | _ L₁ =>
    induction v using Quot.inductionOn with
    | _ L₂ =>
      change foxDerivativeB j
          (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk L₁ * FreeGroup.mk L₂)) =
        foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk L₁)) +
          MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk L₁) *
            foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk L₂))
      rw [FreeGroup.mul_mk, foxDerivative_of_mk, foxDerivative_of_mk, foxDerivative_of_mk,
        foxDerivativeWord_append]

/-- The Fox derivatives of the generators: `∂(x a)/∂x_j = δ_{aj}`. -/
theorem foxDerivative_of_of (j a : α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)) =
      if a = j then 1 else 0 := by
  change foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(a, true)])) = _
  rw [foxDerivative_of_mk, foxDerivativeWord_cons, foxDerivativeWord_nil]
  simp

/-- The Fox derivative of an inverse: `∂(u⁻¹) = -u⁻¹ ∂u`. -/
theorem foxDerivative_of_inv (j : α) (u : FreeGroup α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹) =
      -(MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹ *
        foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u)) := by
  have h := foxDerivative_of_mul j u⁻¹ u
  rw [inv_mul_cancel, _root_.map_one, foxDerivative_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The sum of the coefficients is the value of the ring homomorphism `ℤ[G] → ℤ` that sends every
group element to `1`. -/
theorem sum_coeff_eq_lift {G : Type*} [Group G] (x : MonoidAlgebra ℤ G) :
    (x.coeff.sum fun _ c => c) = MonoidAlgebra.lift ℤ ℤ G 1 x := by
  rw [MonoidAlgebra.lift_apply]
  exact Finsupp.sum_congr fun w _ => by simp

/-- The sum of the coefficients of a product in a group ring is the product of the sums. -/
theorem sum_coeff_mul {G : Type*} [Group G] (a b : MonoidAlgebra ℤ G) :
    ((a * b).coeff.sum fun _ c => c) = (a.coeff.sum fun _ c => c) * (b.coeff.sum fun _ c => c) := by
  rw [sum_coeff_eq_lift, sum_coeff_eq_lift, sum_coeff_eq_lift, _root_.map_mul]

/-- The sum of the coefficients is additive. -/
theorem sum_coeff_add {G : Type*} [Group G] (a b : MonoidAlgebra ℤ G) :
    ((a + b).coeff.sum fun _ c => c) = (a.coeff.sum fun _ c => c) + (b.coeff.sum fun _ c => c) := by
  rw [sum_coeff_eq_lift, sum_coeff_eq_lift, sum_coeff_eq_lift, map_add]

/-- The sum of the coefficients of a difference. -/
theorem sum_coeff_sub {G : Type*} [Group G] (a b : MonoidAlgebra ℤ G) :
    ((a - b).coeff.sum fun _ c => c) = (a.coeff.sum fun _ c => c) - (b.coeff.sum fun _ c => c) := by
  rw [sum_coeff_eq_lift, sum_coeff_eq_lift, sum_coeff_eq_lift, map_sub]

/-- The sum of the coefficients of an integer multiple. -/
theorem sum_coeff_smul {G : Type*} [Group G] (r : ℤ) (a : MonoidAlgebra ℤ G) :
    ((r • a).coeff.sum fun _ c => c) = r * (a.coeff.sum fun _ c => c) := by
  rw [sum_coeff_eq_lift, sum_coeff_eq_lift, map_smul, smul_eq_mul]

/-- The sum of the coefficients of a group element is `1`. -/
theorem sum_coeff_of {G : Type*} [Group G] (g : G) :
    ((MonoidAlgebra.of ℤ G g).coeff.sum fun _ c => c) = 1 := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]

/-- The sum of the coefficients of `1` is `1`. -/
theorem sum_coeff_one {G : Type*} [Group G] :
    ((1 : MonoidAlgebra ℤ G).coeff.sum fun _ c => c) = 1 := by
  rw [sum_coeff_eq_lift, _root_.map_one]

/-- The Fox derivative is a derivation of the group ring: `∂(u v) = ε(v) ∂u + u ∂v`, where `ε` is
the sum of the coefficients. -/
theorem foxDerivative_mul (j : α) (u v : MonoidAlgebra ℤ (FreeGroup α)) :
    foxDerivativeB j (u * v) =
      (v.coeff.sum fun _ c => c) • foxDerivativeB j u + u * foxDerivativeB j v := by
  induction v using MonoidAlgebra.induction_on with
  | of b =>
    rw [sum_coeff_of, one_smul]
    induction u using MonoidAlgebra.induction_on with
    | of a => rw [← _root_.map_mul, foxDerivative_of_mul]
    | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]; abel
    | smul r x hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_add, smul_mul_assoc]
  | add x y hx hy =>
    rw [mul_add, map_add, map_add, hx, hy, sum_coeff_add, add_smul, mul_add]
    abel
  | smul r x hx =>
    rw [mul_smul_comm, map_smul, map_smul, hx, sum_coeff_smul, smul_add, mul_smul, mul_smul_comm]

/-- A linear map `D : ℤ[F] → ℤ[F]` that satisfies the product rule `D(u v) = D u + u D v` on group
elements and takes the values `δ_{aj}` on the generators is the Fox derivative `∂/∂x_j`. -/
theorem eq_foxDerivative_of_mul (j : α)
    (D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α))
    (hmul : ∀ u v : FreeGroup α, D (MonoidAlgebra.of ℤ (FreeGroup α) (u * v)) =
      D (MonoidAlgebra.of ℤ (FreeGroup α) u) +
        MonoidAlgebra.of ℤ (FreeGroup α) u * D (MonoidAlgebra.of ℤ (FreeGroup α) v))
    (hof : ∀ a, D (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)) = if a = j then 1 else 0) :
    D = foxDerivativeB j := by
  have h1 : D (MonoidAlgebra.of ℤ (FreeGroup α) 1) = 0 := by
    have h := hmul 1 1
    rw [mul_one, _root_.map_one, one_mul] at h
    exact left_eq_add.mp h
  have hinv : ∀ u : FreeGroup α, D (MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹) =
      -(MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹ * D (MonoidAlgebra.of ℤ (FreeGroup α) u)) := by
    intro u
    have h := hmul u⁻¹ u
    rw [inv_mul_cancel, h1] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hgrp : ∀ w : FreeGroup α, D (MonoidAlgebra.of ℤ (FreeGroup α) w) =
      foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => rw [h1, _root_.map_one, foxDerivative_one]
    | of a => rw [hof, foxDerivative_of_of]
    | inv_of a ih => rw [hinv, foxDerivative_of_inv, ih]
    | mul x y ihx ihy => rw [hmul, foxDerivative_of_mul, ihx, ihy]
  refine LinearMap.ext fun u => ?_
  induction u using MonoidAlgebra.induction_on with
  | of w => exact hgrp w
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

/-- The fundamental formula of the free differential calculus on group elements:
`w - 1 = ∑_j (∂w/∂x_j) (x_j - 1)`. -/
theorem of_sub_one_eq_sum_foxDerivative [Fintype α] (w : FreeGroup α) :
    MonoidAlgebra.of ℤ (FreeGroup α) w - 1 =
      ∑ j, foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w) *
        (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1) := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [_root_.map_one, sub_self]
    simp only [foxDerivative_one, zero_mul, Finset.sum_const_zero]
  | of a =>
    simp only [foxDerivative_of_of, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]
  | inv_of a ih =>
    simp only [foxDerivative_of_inv, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    rw [← ih, mul_sub, mul_one, ← _root_.map_mul, inv_mul_cancel, _root_.map_one]
    abel
  | mul x y ihx ihy =>
    simp only [foxDerivative_of_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [← ihx, ← ihy, _root_.map_mul]
    noncomm_ring

/-- The fundamental formula of the free differential calculus:
`u - ε(u) = ∑_j (∂u/∂x_j) (x_j - 1)` for `u` in the group ring, `ε` the sum of the coefficients. -/
theorem sub_sum_coeff_eq_sum_foxDerivative [Fintype α] (u : MonoidAlgebra ℤ (FreeGroup α)) :
    u - (u.coeff.sum fun _ c => c) • (1 : MonoidAlgebra ℤ (FreeGroup α)) =
      ∑ j, foxDerivativeB j u * (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1) := by
  induction u using MonoidAlgebra.induction_on with
  | of w => rw [sum_coeff_of, one_smul, of_sub_one_eq_sum_foxDerivative]
  | add x y hx hy =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [← hx, ← hy, sum_coeff_add, add_smul]
    abel
  | smul r x hx =>
    simp only [map_smul, smul_mul_assoc]
    rw [← Finset.smul_sum, ← hx, sum_coeff_smul, smul_sub, mul_smul]

/-- A crossed homomorphism of the free group with values in a module over the group ring is
determined by its values on the generators, through the Fox derivatives:
`c w = ∑_i (∂w/∂x_i) • c x_i`. -/
theorem crossedHom_eq_sum_foxDerivative [Fintype α] {V : Type*} [AddCommGroup V]
    [Module (MonoidAlgebra ℤ (FreeGroup α)) V] (c : FreeGroup α → V)
    (hc : ∀ u v, c (u * v) = c u + MonoidAlgebra.of ℤ (FreeGroup α) u • c v) (w : FreeGroup α) :
    c w = ∑ i, foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup α) w) • c (FreeGroup.of i) := by
  have h1 : c 1 = 0 := by
    have h := hc 1 1
    rw [mul_one, _root_.map_one, one_smul] at h
    exact left_eq_add.mp h
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [h1, _root_.map_one]
    simp only [foxDerivative_one, zero_smul, Finset.sum_const_zero]
  | of a =>
    simp only [foxDerivative_of_of, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq]
    simp
  | inv_of a ih =>
    have h := hc (FreeGroup.of a)⁻¹ (FreeGroup.of a)
    rw [inv_mul_cancel, h1] at h
    have h2 : c (FreeGroup.of a)⁻¹ =
        -(MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)⁻¹ • c (FreeGroup.of a)) :=
      eq_neg_of_add_eq_zero_left h.symm
    rw [h2, ih, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [foxDerivative_of_inv, neg_smul, mul_smul]
  | mul u v hu hv =>
    rw [hc, hu, hv, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [foxDerivative_of_mul, add_smul, mul_smul]

/-- Every family of values on the generators gives a crossed homomorphism
`w ↦ ∑_i (∂w/∂x_i) • v_i`. -/
theorem sum_foxDerivative_smul_mul [Fintype α] {V : Type*} [AddCommGroup V]
    [Module (MonoidAlgebra ℤ (FreeGroup α)) V] (v : α → V) (u w : FreeGroup α) :
    ∑ i, foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup α) (u * w)) • v i =
      ∑ i, foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup α) u) • v i +
        MonoidAlgebra.of ℤ (FreeGroup α) u •
          ∑ i, foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup α) w) • v i := by
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [foxDerivative_of_mul, add_smul, mul_smul]

/-- The crossed homomorphism `w ↦ ∑_i (∂w/∂x_i) • v_i` takes the value `v_a` on the generator
`x_a`. -/
theorem sum_foxDerivative_smul_of [Fintype α] {V : Type*} [AddCommGroup V]
    [Module (MonoidAlgebra ℤ (FreeGroup α)) V] (v : α → V) (a : α) :
    ∑ i, foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)) • v i = v a := by
  simp only [foxDerivative_of_of, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp

/-- The derivations of the group ring of a free group are generated, as a right module, by the Fox
derivatives: a linear map `D` with the product rule on group elements is
`u ↦ ∑_i (∂u/∂x_i) D(x_i)`. -/
theorem eq_sum_foxDerivative_mul [Fintype α]
    (D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α))
    (hmul : ∀ u v : FreeGroup α, D (MonoidAlgebra.of ℤ (FreeGroup α) (u * v)) =
      D (MonoidAlgebra.of ℤ (FreeGroup α) u) +
        MonoidAlgebra.of ℤ (FreeGroup α) u * D (MonoidAlgebra.of ℤ (FreeGroup α) v))
    (x : MonoidAlgebra ℤ (FreeGroup α)) :
    D x = ∑ i, foxDerivativeB i x * D (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of i)) := by
  induction x using MonoidAlgebra.induction_on with
  | of w =>
    exact crossedHom_eq_sum_foxDerivative (fun w => D (MonoidAlgebra.of ℤ (FreeGroup α) w))
      (fun u v => hmul u v) w
  | add x y hx hy =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [hx, hy]
  | smul r x hx =>
    simp only [map_smul, smul_mul_assoc]
    rw [← Finset.smul_sum, ← hx]

/-- The Fox derivative of a product of distinct generators: the derivative with respect to a
generator that occurs is the initial portion of the word before it, and the derivative with respect
to a generator that does not occur is zero. -/
theorem foxDerivative_of_prod_of_nodup (l : List α) (hl : l.Nodup) (j : α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (l.map FreeGroup.of).prod) =
      if j ∈ l then
        MonoidAlgebra.of ℤ (FreeGroup α)
          ((l.takeWhile fun a => decide (a ≠ j)).map FreeGroup.of).prod
      else 0 := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, _root_.map_one, foxDerivative_one, if_neg List.not_mem_nil]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, foxDerivative_of_mul, foxDerivative_of_of,
      ih (List.nodup_cons.1 hl).2]
    by_cases h : a = j
    · subst h
      have hn : a ∉ l := (List.nodup_cons.1 hl).1
      rw [if_pos rfl, if_neg hn, mul_zero, add_zero, if_pos List.mem_cons_self,
        List.takeWhile_cons_of_neg (by simp), List.map_nil, List.prod_nil, _root_.map_one]
    · have h' : j ≠ a := fun e => h e.symm
      by_cases hj : j ∈ l
      · rw [if_neg h, zero_add, if_pos hj, if_pos (List.mem_cons_of_mem a hj),
          List.takeWhile_cons_of_pos (by simpa using h), List.map_cons, List.prod_cons,
          _root_.map_mul]
      · rw [if_neg h, zero_add, if_neg hj, mul_zero, if_neg]
        rw [List.mem_cons]
        exact fun e => e.elim h' hj

/-- The sum of the coefficients of `∂w/∂x_j` is the exponent sum of the letter `x_j` in `w`, the
image of `w` under the homomorphism to the integers that sends `x_j` to `1` and the other generators
to `0`. -/
theorem sum_coeff_foxDerivative_of_eq (j : α) (w : FreeGroup α) :
    ((foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w)).coeff.sum fun _ c => c) =
      Multiplicative.toAdd
        (FreeGroup.lift (fun a => if a = j then Multiplicative.ofAdd (1 : ℤ) else 1) w) := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [_root_.map_one, foxDerivative_one, _root_.map_one, toAdd_one]
    rfl
  | of a =>
    rw [foxDerivative_of_of, FreeGroup.lift_apply_of]
    by_cases h : a = j
    · rw [if_pos h, if_pos h, sum_coeff_one, toAdd_ofAdd]
    · rw [if_neg h, if_neg h]
      rfl
  | inv_of a ih =>
    have hφ := _root_.map_inv
      (FreeGroup.lift (fun a => if a = j then Multiplicative.ofAdd (1 : ℤ) else 1))
      (FreeGroup.of a)
    rw [hφ, toAdd_inv, ← ih, foxDerivative_of_inv]
    have h := sum_coeff_smul (-1) (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)⁻¹ *
      foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)))
    rw [neg_one_smul] at h
    rw [h, sum_coeff_mul, sum_coeff_of, one_mul, neg_one_mul]
  | mul u v hu hv =>
    rw [foxDerivative_of_mul, sum_coeff_add, sum_coeff_mul, sum_coeff_of, one_mul, hu, hv,
      _root_.map_mul, toAdd_mul]

/-- The chain rule of the free differential calculus on group elements: for a homomorphism
`f : F(β) → F(α)` of free groups, `∂(f w)/∂x_j = ∑_i f(∂w/∂y_i) ∂(f y_i)/∂x_j`. -/
theorem foxDerivative_of_map {β : Type*} [DecidableEq β] [Fintype β]
    (f : FreeGroup β →* FreeGroup α) (j : α) (w : FreeGroup β) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (f w)) =
      ∑ i, MonoidAlgebra.mapDomainRingHom ℤ f
          (foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup β) w)) *
        foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (f (FreeGroup.of i))) := by
  let _ : Module (MonoidAlgebra ℤ (FreeGroup β)) (MonoidAlgebra ℤ (FreeGroup α)) :=
    Module.compHom _ (MonoidAlgebra.mapDomainRingHom ℤ f)
  exact crossedHom_eq_sum_foxDerivative (V := MonoidAlgebra ℤ (FreeGroup α))
    (fun w : FreeGroup β => foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (f w)))
    (fun u v => by
      change foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (f (u * v))) = _ +
        MonoidAlgebra.mapDomainRingHom ℤ f (MonoidAlgebra.of ℤ (FreeGroup β) u) * _
      rw [_root_.map_mul, foxDerivative_of_mul]
      congr 2
      simp [MonoidAlgebra.mapDomainRingHom_apply]) w

/-- The chain rule of the free differential calculus: for a homomorphism `f : F(β) → F(α)` of
free groups and `u` in the group ring of `F(β)`,
`∂(f u)/∂x_j = ∑_i f(∂u/∂y_i) ∂(f y_i)/∂x_j`. -/
theorem foxDerivative_mapDomainRingHom {β : Type*} [DecidableEq β] [Fintype β]
    (f : FreeGroup β →* FreeGroup α) (j : α) (u : MonoidAlgebra ℤ (FreeGroup β)) :
    foxDerivativeB j (MonoidAlgebra.mapDomainRingHom ℤ f u) =
      ∑ i, MonoidAlgebra.mapDomainRingHom ℤ f (foxDerivativeB i u) *
        foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (f (FreeGroup.of i))) := by
  induction u using MonoidAlgebra.induction_on with
  | of w =>
    have h : MonoidAlgebra.mapDomainRingHom ℤ f (MonoidAlgebra.of ℤ (FreeGroup β) w) =
        MonoidAlgebra.of ℤ (FreeGroup α) (f w) := by
      simp [MonoidAlgebra.mapDomainRingHom_apply]
    rw [h, foxDerivative_of_map]
  | add x y hx hy =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [hx, hy]
  | smul r x hx =>
    simp only [map_smul, map_zsmul, smul_mul_assoc]
    rw [← Finset.smul_sum, ← hx]

/-- Taylor's formula with remainder in the free differential calculus: for `u` in the group ring
and every `n`,
`u = ∑_{k < n} ∑_{j_1, …, j_k} ε(∂_{j_k} ⋯ ∂_{j_1} u) (x_{j_k} - 1) ⋯ (x_{j_1} - 1)
  + ∑_{j_1, …, j_n} (∂_{j_n} ⋯ ∂_{j_1} u) (x_{j_n} - 1) ⋯ (x_{j_1} - 1)`,
where `ε` is the sum of the coefficients. -/
theorem eq_sum_foxDerivative_foldl [Fintype α] (n : ℕ) (u : MonoidAlgebra ℤ (FreeGroup α)) :
    u = ∑ k ∈ Finset.range n, ∑ J : Fin k → α,
          (((List.ofFn J).foldl (fun v j => foxDerivativeB j v) u).coeff.sum fun _ c => c) •
            ((List.ofFn J).map fun j =>
              MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1).reverse.prod +
        ∑ J : Fin n → α, (List.ofFn J).foldl (fun v j => foxDerivativeB j v) u *
          ((List.ofFn J).map fun j =>
            MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1).reverse.prod := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add, Fintype.sum_unique, List.ofFn_zero]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    refine ih.trans (congrArg _ ?_)
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => α).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    have h := sub_sum_coeff_eq_sum_foxDerivative
      ((List.ofFn J).foldl (fun v j => foxDerivativeB j v) u)
    rw [sub_eq_iff_eq_add] at h
    conv_lhs => rw [h]
    rw [add_mul, add_comm, smul_mul_assoc, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : List.ofFn ((Fin.snocEquiv fun _ : Fin (n + 1) => α) (j, J)) =
        List.ofFn J ++ [j] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp [Fin.snocEquiv]
    rw [hs, List.foldl_append, List.map_append, List.reverse_append]
    simp [mul_assoc]

end FreeGroup

/-!
# The abelianised Fox differential

A homomorphism `f` from a free group `F` to a group `H` induces a ring homomorphism `ℤ[F] → ℤ[H]`.
Applied to the Fox derivatives of an element `w` of `F` it gives the row `Alexander.foxRow f w`,
and `w ↦ foxRow f w` is a crossed homomorphism.  The rows of the relators of a presentation, for
the map of `F` to the abelianised presented group, form the Alexander matrix.

A homomorphism `ψ` from a group `G` to the infinite cyclic group induces a ring homomorphism from
the integral group ring of `G` to the Laurent polynomial ring.  Applied to the Fox derivatives it
gives the row `Alexander.laurentRow ψ w` of Laurent polynomials and, for a family of relators, the
matrix `Alexander.laurentMatrix r ψ`: the image of the Alexander matrix under a homomorphism of the
abelianised presented group to the infinite cyclic group (`Alexander.map_lift_matrix`).
-/

namespace Alexander

open LaurentPolynomial

variable {G : Type*} [Group G]

/-- The value of the homomorphism `Alexander.tpow ψ` at `g` is `t ^ ψ g`. -/
theorem tpow_apply (ψ : G →* Multiplicative ℤ) (g : G) :
    tpow ψ g = T (Multiplicative.toAdd (ψ g)) := rfl

/-- The induced ring homomorphism sends a group element `g` to `t ^ ψ g`. -/
theorem groupRingHom_of (ψ : G →* Multiplicative ℤ) (g : G) :
    groupRingHom ψ (MonoidAlgebra.of ℤ G g) = T (Multiplicative.toAdd (ψ g)) := by
  change MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) G (tpow ψ) (MonoidAlgebra.of ℤ G g) = _
  rw [MonoidAlgebra.lift_of, tpow_apply]

/-- The induced ring homomorphism as an explicit finite sum. -/
theorem groupRingHom_apply (ψ : G →* Multiplicative ℤ) (x : MonoidAlgebra ℤ G) :
    groupRingHom ψ x = x.coeff.sum fun w c => C c * T (Multiplicative.toAdd (ψ w)) := by
  change MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) G (tpow ψ) x = _
  rw [MonoidAlgebra.lift_apply]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [smul_eq_C_mul, tpow_apply]

variable {α ι : Type*} [DecidableEq α]

/-- The free differential of an element `w` of the free group `F`, read in the Laurent polynomial
ring along a homomorphism `ψ` from `F` to the infinite cyclic group with generator `t`: the vector
whose `j`-th entry is the image of the Fox derivative `∂w/∂x_j` under the ring homomorphism
`ℤ[F] → ℤ[t, t⁻¹]` that sends a group element `v` to `t ^ ψ v`. -/
noncomputable def laurentRow (ψ : FreeGroup α →* Multiplicative ℤ) (w : FreeGroup α) :
    α → LaurentPolynomial ℤ := fun j =>
  MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) (FreeGroup α) ((AddMonoidAlgebra.of ℤ ℤ).comp ψ)
    (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w))

/-- The matrix of the Fox derivatives of a family of relators `r i`, read in the Laurent
polynomial ring along a homomorphism `ψ` from the free group to the infinite cyclic group: its
`(i, j)` entry is the image of `∂(r i)/∂x_j` under `v ↦ t ^ ψ v`.  When `ψ` factors through the
abelianised presented group this is the image of the Alexander matrix of the presentation
(`Alexander.map_lift_matrix`). -/
noncomputable def laurentMatrix (r : ι → FreeGroup α) (ψ : FreeGroup α →* Multiplicative ℤ) :
    Matrix ι α (LaurentPolynomial ℤ) :=
  Matrix.of (laurentRow ψ ∘ r)

/-- The entries of the abelianised Fox differential are the images of the Fox derivatives under
the induced ring homomorphism. -/
theorem laurentRow_apply (ψ : FreeGroup α →* Multiplicative ℤ) (w : FreeGroup α) (j : α) :
    laurentRow ψ w j =
      groupRingHom ψ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w)) := rfl

/-- The entries of the Alexander matrix are the images of the Fox derivatives of the relators. -/
theorem laurentMatrix_apply (r : ι → FreeGroup α) (ψ : FreeGroup α →* Multiplicative ℤ) (i : ι)
    (j : α) :
    laurentMatrix r ψ i j =
      groupRingHom ψ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (r i))) := rfl

/-- The entries of the Alexander matrix as explicit finite sums: the coefficient `c` of a group
element `w` in the Fox derivative contributes `c t ^ ψ w`. -/
theorem laurentMatrix_apply_sum (r : ι → FreeGroup α) (ψ : FreeGroup α →* Multiplicative ℤ) (i : ι)
    (j : α) :
    laurentMatrix r ψ i j =
      (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (r i))).coeff.sum fun w c =>
        C c * T (Multiplicative.toAdd (ψ w)) := by
  rw [laurentMatrix_apply, groupRingHom_apply]

/-- The rows of the Alexander matrix are the abelianised Fox differentials of the relators. -/
theorem laurentMatrix_row (r : ι → FreeGroup α) (ψ : FreeGroup α →* Multiplicative ℤ) (i : ι) :
    laurentMatrix r ψ i = laurentRow ψ (r i) := rfl

/-- The abelianised Fox differential of the identity is zero. -/
theorem laurentRow_one (ψ : FreeGroup α →* Multiplicative ℤ) : laurentRow ψ 1 = 0 := by
  funext j
  change groupRingHom ψ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) 1)) = 0
  rw [map_one, FreeGroup.foxDerivative_one, map_zero]

/-- The abelianised Fox differential is a crossed homomorphism:
`d(u v) = d u + t ^ ψ u • d v`. -/
theorem laurentRow_mul (ψ : FreeGroup α →* Multiplicative ℤ) (u v : FreeGroup α) :
    laurentRow ψ (u * v) =
      laurentRow ψ u + (T (Multiplicative.toAdd (ψ u)) : LaurentPolynomial ℤ) • laurentRow ψ v := by
  funext j
  change groupRingHom ψ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (u * v))) =
    groupRingHom ψ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u)) +
      T (Multiplicative.toAdd (ψ u)) *
        groupRingHom ψ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) v))
  rw [FreeGroup.foxDerivative_of_mul, map_add, map_mul, groupRingHom_of]

/-- The abelianised Fox differential of a generator is a standard basis vector. -/
theorem laurentRow_of (ψ : FreeGroup α →* Multiplicative ℤ) (a : α) :
    laurentRow ψ (FreeGroup.of a) = Pi.single a 1 := by
  funext j
  change groupRingHom ψ (FreeGroup.foxDerivativeB j
    (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a))) = _
  rw [FreeGroup.foxDerivative_of_of, Pi.single_apply]
  by_cases h : a = j
  · rw [if_pos h, if_pos h.symm, map_one]
  · have h' : ¬ j = a := fun e => h e.symm
    rw [if_neg h, if_neg h', map_zero]

/-- The abelianised Fox differential of an inverse. -/
theorem laurentRow_inv (ψ : FreeGroup α →* Multiplicative ℤ) (u : FreeGroup α) :
    laurentRow ψ u⁻¹ =
      -((T (Multiplicative.toAdd (ψ u⁻¹)) : LaurentPolynomial ℤ) • laurentRow ψ u) := by
  have h := laurentRow_mul ψ u⁻¹ u
  rw [inv_mul_cancel, laurentRow_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The abelianised fundamental formula: `∑_j (d w)_j (t ^ ψ x_j - 1) = t ^ ψ w - 1`. -/
theorem sum_laurentRow_mul [Fintype α] (ψ : FreeGroup α →* Multiplicative ℤ) (w : FreeGroup α) :
    ∑ j, laurentRow ψ w j * (T (Multiplicative.toAdd (ψ (FreeGroup.of j))) - 1) =
      T (Multiplicative.toAdd (ψ w)) - 1 := by
  have h := congrArg (groupRingHom ψ) (FreeGroup.of_sub_one_eq_sum_foxDerivative w)
  rw [map_sub, map_one, groupRingHom_of, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_sub, map_one, groupRingHom_of]
  rfl

section Canonical

variable {H : Type*} [Group H]

/-- The entries of the free differential read in `ℤ[H]` are the images of the Fox derivatives. -/
theorem foxRow_apply (f : FreeGroup α →* H) (w : FreeGroup α) (j : α) :
    foxRow f w j = MonoidAlgebra.mapDomainRingHom ℤ f
      (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w)) := rfl

omit [DecidableEq α] in
/-- The ring homomorphism induced by `f` sends a group element `g` to `f g`. -/
theorem mapDomainRingHom_of (f : FreeGroup α →* H) (g : FreeGroup α) :
    MonoidAlgebra.mapDomainRingHom ℤ f (MonoidAlgebra.of ℤ (FreeGroup α) g) =
      MonoidAlgebra.of ℤ H (f g) := by
  change MonoidAlgebra.mapDomain f (MonoidAlgebra.single g 1) = MonoidAlgebra.single (f g) 1
  rw [MonoidAlgebra.mapDomain_single]

/-- The free differential of the identity is zero. -/
theorem foxRow_one (f : FreeGroup α →* H) : foxRow f 1 = 0 := by
  funext j
  rw [foxRow_apply, _root_.map_one, FreeGroup.foxDerivative_one, _root_.map_zero]
  rfl

/-- The free differential is a crossed homomorphism: `d(u v) = d u + f u • d v`. -/
theorem foxRow_mul (f : FreeGroup α →* H) (u v : FreeGroup α) :
    foxRow f (u * v) = foxRow f u + MonoidAlgebra.of ℤ H (f u) • foxRow f v := by
  funext j
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, foxRow_apply, foxRow_apply, foxRow_apply,
    FreeGroup.foxDerivative_of_mul, _root_.map_add, _root_.map_mul, mapDomainRingHom_of]

/-- The free differential of a generator is a standard basis vector. -/
theorem foxRow_of (f : FreeGroup α →* H) (a : α) :
    foxRow f (FreeGroup.of a) = Pi.single a 1 := by
  funext j
  rw [foxRow_apply, FreeGroup.foxDerivative_of_of, Pi.single_apply]
  by_cases h : a = j
  · rw [if_pos h, if_pos h.symm, _root_.map_one]
  · have h' : ¬ j = a := fun e => h e.symm
    rw [if_neg h, if_neg h', _root_.map_zero]

/-- The free differential of an inverse: `d(u⁻¹) = -(f u⁻¹ • d u)`. -/
theorem foxRow_inv (f : FreeGroup α →* H) (u : FreeGroup α) :
    foxRow f u⁻¹ = -(MonoidAlgebra.of ℤ H (f u⁻¹) • foxRow f u) := by
  have h := foxRow_mul f u⁻¹ u
  rw [inv_mul_cancel, foxRow_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Reading the free differential in the Laurent polynomial ring along a homomorphism `χ` of `H`
to the infinite cyclic group gives the row of Laurent polynomials of `χ ∘ f`. -/
theorem lift_foxRow (f : FreeGroup α →* H) (χ : H →* Multiplicative ℤ) (w : FreeGroup α) (j : α) :
    MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) H ((AddMonoidAlgebra.of ℤ ℤ).comp χ)
      (foxRow f w j) = laurentRow (χ.comp f) w j := by
  have key : ∀ x : MonoidAlgebra ℤ (FreeGroup α),
      MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) H ((AddMonoidAlgebra.of ℤ ℤ).comp χ)
        (MonoidAlgebra.mapDomainRingHom ℤ f x) = groupRingHom (χ.comp f) x := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [mapDomainRingHom_of, MonoidAlgebra.lift_of, groupRingHom_of]
      rfl
    | add a b ha hb => rw [_root_.map_add, _root_.map_add, _root_.map_add, ha, hb]
    | smul c a ha => rw [map_zsmul, map_zsmul, map_zsmul, ha]
  exact key _

/-- The entries of the Alexander matrix are the images of the Fox derivatives of the relators in
the group ring of the abelianised presented group. -/
theorem matrix_apply (r : ι → FreeGroup α) (i : ι) (j : α) :
    matrix r i j = MonoidAlgebra.mapDomainRingHom ℤ
      (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))
      (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (r i))) := rfl

/-- The rows of the Alexander matrix are the free differentials of the relators, read in the
group ring of the abelianised presented group. -/
theorem matrix_row (r : ι → FreeGroup α) (i : ι) :
    matrix r i = foxRow (Abelianization.of.comp (PresentedGroup.mk (Set.range r))) (r i) := rfl

/-- The image of the Alexander matrix of a presentation under the ring homomorphism
`ℤ[G^ab] → ℤ[t, t⁻¹]` induced by a homomorphism `χ` of the abelianised presented group to the
infinite cyclic group is the matrix of Laurent polynomials of the composite of `χ` with the map
from the free group. -/
theorem map_lift_matrix (r : ι → FreeGroup α)
    (χ : Abelianization (PresentedGroup (Set.range r)) →* Multiplicative ℤ) :
    (matrix r).map (MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) _
      ((AddMonoidAlgebra.of ℤ ℤ).comp χ)) =
        laurentMatrix r (χ.comp (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, matrix_row, lift_foxRow]
  rfl

omit [DecidableEq α] in
/-- A homomorphism of the free group to the infinite cyclic group that is trivial on the relators
factors through the abelianised presented group. -/
theorem exists_comp_abelianization_mk_eq (r : ι → FreeGroup α)
    (ψ : FreeGroup α →* Multiplicative ℤ) (h : ∀ i, ψ (r i) = 1) :
    ∃ χ : Abelianization (PresentedGroup (Set.range r)) →* Multiplicative ℤ,
      χ.comp (Abelianization.of.comp (PresentedGroup.mk (Set.range r))) = ψ := by
  have hr : ∀ w ∈ Set.range r, FreeGroup.lift (fun a => ψ (FreeGroup.of a)) w = 1 := by
    rintro w ⟨i, rfl⟩
    have h1 : FreeGroup.lift (fun a => ψ (FreeGroup.of a)) = ψ := by
      ext a
      simp
    rw [h1]
    exact h i
  refine ⟨Abelianization.lift (PresentedGroup.toGroup hr), ?_⟩
  ext a
  change PresentedGroup.toGroup hr (PresentedGroup.of a) = _
  rw [PresentedGroup.toGroup.of]
  rfl

/-- The fundamental formula read in `ℤ[H]`: `∑_j (d w)_j (f x_j - 1) = f w - 1`. -/
theorem sum_foxRow_mul [Fintype α] (f : FreeGroup α →* H) (w : FreeGroup α) :
    ∑ j, foxRow f w j * (MonoidAlgebra.of ℤ H (f (FreeGroup.of j)) - 1) =
      MonoidAlgebra.of ℤ H (f w) - 1 := by
  have h := congrArg (MonoidAlgebra.mapDomainRingHom ℤ f)
    (FreeGroup.of_sub_one_eq_sum_foxDerivative w)
  rw [_root_.map_sub, _root_.map_one, mapDomainRingHom_of, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.map_mul, _root_.map_sub, _root_.map_one, mapDomainRingHom_of]
  rfl

/-- The Alexander matrix of a presentation annihilates the column of the elements `x_j - 1`, the
classes of the generators minus one: the relators are trivial in the presented group. -/
theorem matrix_mulVec_of_sub_one [Fintype α] (r : ι → FreeGroup α) :
    Matrix.mulVec (matrix r) (fun j =>
      MonoidAlgebra.of ℤ _ (Abelianization.of (PresentedGroup.of j)) - 1) = 0 := by
  funext i
  have h := sum_foxRow_mul (Abelianization.of.comp (PresentedGroup.mk (Set.range r))) (r i)
  have h1 : (Abelianization.of.comp (PresentedGroup.mk (Set.range r))) (r i) = 1 := by
    rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_range_self i), _root_.map_one]
  rw [h1, _root_.map_one, sub_self] at h
  exact h

omit [DecidableEq α] in
/-- For a group `G` presented by `r` through an isomorphism `e`, and a homomorphism `φ` of `G` to
the infinite cyclic group: the homomorphism of the abelianised presented group induced by `φ`
restricts on the free group to the composite of `φ` with the presentation map. -/
theorem lift_comp_abelianization_mk {G : Type*} [Group G] (r : ι → FreeGroup α)
    (e : PresentedGroup (Set.range r) ≃* G) (φ : G →* Multiplicative ℤ) :
    (Abelianization.lift (φ.comp e.toMonoidHom)).comp
        (Abelianization.of.comp (PresentedGroup.mk (Set.range r))) =
      φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r))) := by
  ext a
  simp

/-- The image in `ℤ[t, t⁻¹]` of the Alexander matrix of a presentation of a group `G`, under the
ring homomorphism induced by a homomorphism `φ` of `G` to the infinite cyclic group. -/
theorem map_lift_matrix_of_mulEquiv {G : Type*} [Group G] (r : ι → FreeGroup α)
    (e : PresentedGroup (Set.range r) ≃* G) (φ : G →* Multiplicative ℤ) :
    (matrix r).map (MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) _
      ((AddMonoidAlgebra.of ℤ ℤ).comp (Abelianization.lift (φ.comp e.toMonoidHom)))) =
        laurentMatrix r (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r)))) := by
  rw [map_lift_matrix, lift_comp_abelianization_mk]

/-- The Alexander matrix of a presentation of `G`, read along the ring homomorphism that a
homomorphism of `G` onto the infinite cyclic group induces, is the matrix of Laurent
polynomials of the composite with the map of the free group onto `G`. -/
theorem map_groupRingHom_matrix_of_mulEquiv {G : Type*} [Group G] (r : ι → FreeGroup α)
    (e : PresentedGroup (Set.range r) ≃* G) (φ : G →* Multiplicative ℤ) :
    (matrix r).map (groupRingHom (Abelianization.lift (φ.comp e.toMonoidHom))) =
      laurentMatrix r (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r)))) := by
  rw [← map_lift_matrix_of_mulEquiv]
  rfl

end Canonical

end Alexander
