import Canon.Lemmas.ChainFactorization.CalabiYau.ThickenedIntervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# An extended Calabi–Yau category with a ternary operation that is not zero

Over four objects the product of the thickened rationals is changed by a multiple `φ` of the
element of degree zero in the contractible ideal.  The product is then associative only up to the
boundary of the element of degree one, and `δφ` times that element is a ternary operation.

## Main definitions

* `ChainFactorization.SquareModel.category`: the category, of dimension zero.

## Main results

* `ChainFactorization.SquareModel.act_square`: the ternary operation on four distinct objects is
  not zero.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ChainFactorization.SquareModel

open OnePoint (Triple tripleDeg tripleD tripleMul)
open Thickening (intervals)

/-- A weight on triangles: one on the triangle `0 1 2` up to rotation. -/
def triangle (a b c : Fin 4) : ℚ :=
  if (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) then 1 else 0

/-- The weight is invariant under rotation. -/
theorem triangle_rotate (a b c : Fin 4) : triangle b c a = triangle a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [triangle]

/-- It vanishes when the first two objects agree. -/
theorem triangle_left (a c : Fin 4) : triangle a a c = 0 := by
  fin_cases a <;> fin_cases c <;> simp [triangle]

/-- It vanishes when the last two objects agree. -/
theorem triangle_right (a c : Fin 4) : triangle a c c = 0 := by
  rw [← triangle_rotate, triangle_left]

/-- The coboundary of the weight. -/
def square (a b c e : Fin 4) : ℚ :=
  triangle b c e + triangle a b e - triangle a b c - triangle a c e

/-- The element of an operation on a path of objects. -/
def coefficient : List (Fin 4) → Triple
  | [a, b, c] => (1, triangle a b c, 0)
  | [a, b, c, e] => (0, 0, square a b c e)
  | _ => 0

/-- The element by which a disc multiplies. -/
def scalar : Disc (Fin 4) → Triple
  | .mult L _ => coefficient L
  | .unit _ => (1, 0, 0)
  | .pairing _ _ => (1, 0, 0)
  | .copairing _ _ => (1, 0, 0)

/-- A disc multiplies by its element. -/
def act (g : Disc (Fin 4)) (α : List (Fin 4 × Fin 4)) :
    (intervals (Fin 4)).obj (α ++ g.source) →ₗ[ℚ] (intervals (Fin 4)).obj (α ++ g.target) :=
  (tripleMul (scalar g) : Triple →ₗ[ℚ] Triple)

/-- The element of a disc has the degree of the disc. -/
theorem scalar_mem (g : Disc (Fin 4)) : scalar g ∈ tripleDeg (g.deg 0) := by
  rw [OnePoint.mem_tripleDeg]
  cases g with
  | mult L h =>
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, L⟩⟩⟩⟩⟩ <;>
      simp [scalar, coefficient, Disc.deg] at h ⊢
  | _ => simp [scalar, Disc.deg]

/-- The element of a longer path has degree one only. -/
theorem coefficient_long {L : List (Fin 4)} (h : 4 ≤ L.length) :
    (coefficient L).1 = 0 ∧ (coefficient L).2.1 = 0 := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, L⟩⟩⟩⟩⟩ <;>
    simp [coefficient] at h ⊢

/-- The element of a path of more than four objects is zero. -/
theorem coefficient_five {L : List (Fin 4)} (h : 5 ≤ L.length) : coefficient L = 0 := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, L⟩⟩⟩⟩⟩ <;>
    simp [coefficient] at h ⊢

/-- The two ways around a square differ by its boundary, and the five around a pentagon cancel. -/
theorem coefficient_relation (L : List (Fin 4)) (y : Triple) (h : 3 ≤ L.length) :
    (∑ r ∈ Finset.range L.length, ∑ s ∈ Finset.range L.length,
      if r + s < L.length ∧ 2 ≤ s ∧ s + 2 ≤ L.length then
        (((r : ℤ) + s * ((L.length : ℤ) - 1 - r - s)).negOnePow : ℤ) •
          tripleMul (coefficient (outer L r s)) (tripleMul (coefficient (block L r s)) y)
      else 0) = -tripleMul (tripleD (coefficient L)) y := by
  rcases lt_or_ge L.length 6 with hlt | hge
  · rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, _ | ⟨g, L⟩⟩⟩⟩⟩⟩ <;>
      simp at h hlt
    · simp [Finset.sum_range_succ, coefficient, tripleMul, tripleD]
      rfl
    · obtain ⟨y₀, y₁, y₂⟩ := y
      simp [Finset.sum_range_succ, coefficient, outer, block, tripleMul, tripleD, square,
        Int.negOnePow_def, sub_eq_add_neg]
      ring
    · obtain ⟨y₀, y₁, y₂⟩ := y
      simp [Finset.sum_range_succ, coefficient, outer, block, tripleMul, tripleD, square,
        Int.negOnePow_def, sub_eq_add_neg]
      ring
    · omega
  · rw [coefficient_five (show 5 ≤ L.length by omega)]
    simp only [map_zero, LinearMap.zero_apply, neg_zero]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hrs
    · have hl : (outer L r s).length + (block L r s).length = L.length + 2 := by
        simp [outer, block]; omega
      rcases lt_or_ge (outer L r s).length 5 with ho | ho
      · rcases lt_or_ge (block L r s).length 5 with hb | hb
        · obtain ⟨h₁, h₂⟩ := coefficient_long (L := outer L r s) (by omega)
          obtain ⟨h₃, h₄⟩ := coefficient_long (L := block L r s) (by omega)
          obtain ⟨y₀, y₁, y₂⟩ := y
          ext <;> simp [tripleMul, h₁, h₃]
        · simp [coefficient_five hb]
      · simp [coefficient_five ho]
    · rfl

/-- The relation of the discs: the two ways around a square differ by the boundary of the square,
and the five around a pentagon cancel. -/
theorem discBoundary_eq (g : Disc (Fin 4)) (α : List (Fin 4 × Fin 4))
    (x : (intervals (Fin 4)).obj (α ++ g.source)) :
    ((intervals (Fin 4)).discBoundary act g α x : Triple) =
      tripleMul (tripleD (scalar g)) x := by
  cases g with
  | mult L h =>
    show -((intervals (Fin 4)).relationSum act L (by omega) α x : Triple) =
      tripleMul (tripleD (coefficient L)) x
    rw [neg_eq_iff_eq_neg, ← coefficient_relation L x h]
    refine (LinearMap.sum_apply _ _ x).trans (Finset.sum_congr rfl fun r _ => ?_)
    refine (LinearMap.sum_apply _ _ x).trans (Finset.sum_congr rfl fun s _ => ?_)
    split_ifs with hrs <;> rfl
  | _ => simp [IntervalFunctor.discBoundary, scalar, tripleMul, tripleD]; rfl

/-- The product is associative. -/
theorem tripleMul_assoc (u v w : Triple) :
    tripleMul u (tripleMul v w) = tripleMul (tripleMul u v) w := by
  ext <;> simp [tripleMul] <;> ring

/-- The product is commutative. -/
theorem tripleMul_comm (u v : Triple) : tripleMul u v = tripleMul v u := by
  ext <;> simp [tripleMul] <;> ring

/-- Elements commute by the Koszul rule. -/
theorem tripleMul_koszul {p q : ℤ} {u v : Triple} (hu : u ∈ tripleDeg p) (hv : v ∈ tripleDeg q) :
    tripleMul u v = (p * q).negOnePow • tripleMul v u := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨a', b', c'⟩ := v
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_mul, Int.negOnePow_zero, one_smul, tripleMul_comm]
  rcases eq_or_ne q 0 with rfl | hq
  · rw [mul_zero, Int.negOnePow_zero, one_smul, tripleMul_comm]
  obtain ⟨h₁, h₂, -⟩ := OnePoint.mem_tripleDeg.1 hu
  obtain ⟨h₃, h₄, -⟩ := OnePoint.mem_tripleDeg.1 hv
  obtain rfl := h₁.resolve_left hp
  obtain rfl := h₂.resolve_left hp
  obtain rfl := h₃.resolve_left hq
  obtain rfl := h₄.resolve_left hq
  simp [tripleMul]

/-- Multiplication by the element of the unit. -/
theorem tripleMul_one (u : Triple) : tripleMul ((1, 0, 0) : Triple) u = u := by
  ext <;> simp [tripleMul]

/-- The element of an operation with a repeated neighbour. -/
theorem coefficient_repeat {L : List (Fin 4)} (hL : 4 ≤ L.length) (i : ℕ) (hi : i + 1 < L.length)
    (e : L[i] = L[i + 1]) : coefficient L = 0 := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e', _ | ⟨f, L⟩⟩⟩⟩⟩ <;>
    simp [coefficient] at hL hi ⊢
  rcases i with _ | _ | _ | i <;> simp at e
  · subst e; simp [square, triangle_left]
  · subst e; simp [square, triangle_left, triangle_right]
  · subst e; simp [square, triangle_right]
  · omega

/-- The category. -/
def category : UnitalExtendedCalabiYau.{0, 0, 0} ℚ (Fin 4) 0 where
  toIntervalFunctor := intervals (Fin 4)
  act := act
  act_mem g α {p x} hx := by
    rw [add_comm p]
    exact OnePoint.thick.μ_mem (a := OnePoint.pt) (a' := OnePoint.pt) (scalar_mem g) hx
  d_act g α x := by
    have h := OnePoint.thick.d_μ (a := OnePoint.pt) (a' := OnePoint.pt)
      (show Triple from x) (scalar_mem g)
    rw [discBoundary_eq, add_comm]
    exact h
  act_perm _ _ _ _ _ := rfl
  act_comparison g γ α {p x} y hx := by
    show tripleMul (x : Triple) (tripleMul (scalar g) y) =
      (p * g.deg 0).negOnePow • tripleMul (scalar g) (tripleMul (x : Triple) y)
    rw [tripleMul_assoc, tripleMul_assoc, tripleMul_koszul hx (scalar_mem g),
      LinearMap.map_smul_of_tower, LinearMap.smul_apply]
  act_act g h α x := by
    show tripleMul (scalar h) (tripleMul (scalar g) (x : Triple)) =
      (g.deg 0 * h.deg 0).negOnePow • tripleMul (scalar g) (tripleMul (scalar h) (x : Triple))
    rw [tripleMul_assoc, tripleMul_assoc, tripleMul_koszul (scalar_mem h) (scalar_mem g),
      LinearMap.map_smul_of_tower, LinearMap.smul_apply, mul_comm]
  mult_unit_right a b α x := by
    show tripleMul (coefficient [a, b, b]) (tripleMul ((1, 0, 0) : Triple) (x : Triple)) = x
    rw [tripleMul_one]
    simp only [coefficient, triangle_right]
    exact tripleMul_one x
  mult_unit_left a b α x := by
    show tripleMul (coefficient [a, a, b]) (tripleMul ((1, 0, 0) : Triple) (x : Triple)) = x
    rw [tripleMul_one]
    simp only [coefficient, triangle_left]
    exact tripleMul_one x
  mult_unit_higher L h4 i hi e α x := by
    show tripleMul (coefficient L) (tripleMul ((1, 0, 0) : Triple) (x : Triple)) = 0
    rw [coefficient_repeat h4 i hi e, map_zero, LinearMap.zero_apply]
  pairing_symm _ _ _ _ := rfl
  zigzag a b α x := by
    show tripleMul ((1, 0, 0) : Triple) (tripleMul ((1, 0, 0) : Triple) (x : Triple)) = x
    rw [tripleMul_one, tripleMul_one]
  cyclic a c M h h' α x := by
    show tripleMul ((1, 0, 0) : Triple) (tripleMul (coefficient (a :: c :: M)) (x : Triple)) =
      ((M.length : ℤ) + 1).negOnePow •
        tripleMul ((1, 0, 0) : Triple) (tripleMul (coefficient ((c :: M) ++ [a])) (x : Triple))
    rw [tripleMul_one, tripleMul_one]
    rcases M with _ | ⟨b, _ | ⟨e, _ | ⟨f, M⟩⟩⟩
    · simp at h
    · simp [coefficient, triangle_rotate, Int.negOnePow_even 2 even_two]
    · have hs : square c b e a = -square a c b e := by
        simp only [square, triangle_rotate a c e, triangle_rotate a c b]
        rw [show triangle b e a = triangle a b e from triangle_rotate a b e]
        ring
      simp [coefficient, hs, tripleMul, Int.negOnePow_odd 3 (by decide),
        show (2 : ℤ) + 1 = 3 from rfl]
    · rw [coefficient_five (by simp), coefficient_five (by simp)]
      simp

/-- The ternary operation on four distinct objects is not zero. -/
theorem act_square :
    (category.act (.mult [0, 1, 2, 3] (by simp)) [] (show Triple from (1, 0, 0)) : Triple) =
      (0, 0, -1) := by
  show tripleMul (coefficient [0, 1, 2, 3]) ((1, 0, 0) : Triple) = _
  simp [coefficient, square, triangle, tripleMul]

end ChainFactorization.SquareModel

end
