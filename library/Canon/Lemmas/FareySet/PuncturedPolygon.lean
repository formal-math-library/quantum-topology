/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Order/Circular.lean
  Copyright (c) 2021 Yaël Dillies. Authors: Yaël Dillies
-/
import Canon.Lemmas.FareySet.Circular
import Mathlib.Order.WithBot
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Farey set of a punctured polygon

Let `S` be a disc with one puncture and `m ≥ 1` marked points on its boundary. Its universal cover
is a strip: the boundary of the disc unrolls to a line on which the lifts of the marked points are
indexed by the integers, and the puncture lifts to a single point at infinity. The fundamental
group is infinite cyclic; its generator moves the lift of index `n` to the lift of index `n + m`
and fixes the lift of the puncture.

## Main definitions

* `FareySet.PuncturedPolygon.Cusp m`: the set of cusps, the integers with a top element.
* `FareySet.PuncturedPolygon.vertex`, `FareySet.PuncturedPolygon.puncture`: its points.
* The action of `Multiplicative ℤ` by translations of step `m`.

## Main results

* `FareySet.PuncturedPolygon.isFareyAction`: this is a Farey action when `m ≠ 0`.
-/

namespace FareySet

namespace PuncturedPolygon

/-- The cusps of the universal cover of a disc with one puncture and `m` marked points on its
boundary: the integers, which index the lifts of the marked points in their order along the
boundary, and a top element, the lift of the puncture. -/
def Cusp (_m : ℕ) : Type := WithTop ℤ

instance (m : ℕ) : LinearOrder (Cusp m) := inferInstanceAs (LinearOrder (WithTop ℤ))

instance (m : ℕ) : CircularOrder (Cusp m) := LinearOrder.toCircularOrder (Cusp m)

/-- The lift of index `n` of a marked point of the boundary. -/
def vertex (m : ℕ) (n : ℤ) : Cusp m := ((n : ℤ) : WithTop ℤ)

/-- The lift of the puncture. -/
def puncture (m : ℕ) : Cusp m := (⊤ : WithTop ℤ)

/-- Every cusp is a lift of a marked point or the lift of the puncture. -/
theorem cusp_cases {m : ℕ} {P : Cusp m → Prop} (hp : P (puncture m)) (hv : ∀ n, P (vertex m n))
    (x : Cusp m) : P x :=
  WithTop.recTopCoe (C := fun x : WithTop ℤ => P x) hp hv x

/-- The lifts of the marked points are ordered as the integers. -/
theorem vertex_lt_vertex {m : ℕ} {a b : ℤ} : vertex m a < vertex m b ↔ a < b :=
  WithTop.coe_lt_coe

/-- The lifts of the marked points are ordered as the integers. -/
theorem vertex_le_vertex {m : ℕ} {a b : ℤ} : vertex m a ≤ vertex m b ↔ a ≤ b :=
  WithTop.coe_le_coe

/-- The lift of the puncture comes after every lift of a marked point. -/
theorem vertex_lt_puncture {m : ℕ} (a : ℤ) : vertex m a < puncture m :=
  WithTop.coe_lt_top a

/-- Nothing comes after the lift of the puncture. -/
theorem not_puncture_lt {m : ℕ} (x : Cusp m) : ¬ puncture m < x :=
  not_top_lt (α := WithTop ℤ)

/-- The indexing of the lifts of the marked points is injective. -/
theorem vertex_injective (m : ℕ) : Function.Injective (vertex m) :=
  fun _ _ h => WithTop.coe_injective h

/-- A lift of a marked point is not the lift of the puncture. -/
theorem vertex_ne_puncture {m : ℕ} (a : ℤ) : vertex m a ≠ puncture m :=
  WithTop.coe_ne_top

/-- The cyclic order of the cusps is the one obtained by closing up the linear order. -/
theorem sbtw_iff {m : ℕ} {a b c : Cusp m} :
    sbtw a b c ↔ a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b :=
  Iff.rfl

/-- The cyclic order of the cusps is the one obtained by closing up the linear order. -/
theorem btw_iff {m : ℕ} {a b c : Cusp m} :
    btw a b c ↔ a ≤ b ∧ b ≤ c ∨ b ≤ c ∧ c ≤ a ∨ c ≤ a ∧ a ≤ b :=
  Iff.rfl

/-- The translation of the cusps by `k` steps of length `m`; it fixes the lift of the
puncture. -/
def shift (m : ℕ) (k : ℤ) (x : Cusp m) : Cusp m :=
  WithTop.map (fun n : ℤ => n + m * k) x

/-- The translation moves the lift of index `n` to the lift of index `n + m * k`. -/
theorem shift_vertex (m : ℕ) (k n : ℤ) : shift m k (vertex m n) = vertex m (n + m * k) :=
  rfl

/-- The fundamental group of the punctured disc, an infinite cyclic group, acts on the cusps by
translations. -/
instance (m : ℕ) : MulAction (Multiplicative ℤ) (Cusp m) where
  smul g x := shift m (Multiplicative.toAdd g) x
  one_smul x := by
    induction x using cusp_cases with
    | hp => rfl
    | hv n =>
      change shift m 0 (vertex m n) = vertex m n
      rw [shift_vertex]
      simp
  mul_smul g h x := by
    induction x using cusp_cases with
    | hp => rfl
    | hv n =>
      change shift m (Multiplicative.toAdd g + Multiplicative.toAdd h) (vertex m n) =
        shift m (Multiplicative.toAdd g) (shift m (Multiplicative.toAdd h) (vertex m n))
      rw [shift_vertex, shift_vertex, shift_vertex]
      congr 1
      ring

/-- The generator to the power `k` moves the lift of index `n` to the lift of index
`n + m * k`. -/
theorem smul_vertex (m : ℕ) (g : Multiplicative ℤ) (n : ℤ) :
    g • vertex m n = vertex m (n + m * Multiplicative.toAdd g) :=
  rfl

/-- The group fixes the lift of the puncture. -/
theorem smul_puncture (m : ℕ) (g : Multiplicative ℤ) : g • puncture m = puncture m :=
  rfl

/-- The translations preserve the order of the cusps. -/
theorem smul_le_smul {m : ℕ} (g : Multiplicative ℤ) {x y : Cusp m} (h : x ≤ y) :
    g • x ≤ g • y := by
  induction y using cusp_cases with
  | hp =>
    rw [smul_puncture]
    exact le_top (α := WithTop ℤ)
  | hv b =>
    induction x using cusp_cases with
    | hp => exact absurd (lt_of_lt_of_le (vertex_lt_puncture b) h) (lt_irrefl _)
    | hv a =>
      rw [smul_vertex, smul_vertex, vertex_le_vertex]
      have := vertex_le_vertex.mp h
      linarith

/-- The cusps of a disc with one puncture and `m ≥ 1` marked points on its boundary, with the
action of the infinite cyclic fundamental group, form a Farey set. -/
theorem isFareyAction (m : ℕ) (hm : m ≠ 0) : IsFareyAction (Multiplicative ℤ) (Cusp m) where
  btw_smul g a b c h := by
    rw [btw_iff] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨smul_le_smul g h1, smul_le_smul g h2⟩
    · exact Or.inr (Or.inl ⟨smul_le_smul g h1, smul_le_smul g h2⟩)
    · exact Or.inr (Or.inr ⟨smul_le_smul g h1, smul_le_smul g h2⟩)
  eq_one_of_smul_eq g a b hab ha hb := by
    have key : ∀ n : ℤ, g • vertex m n = vertex m n → g = 1 := by
      intro n hn
      rw [smul_vertex] at hn
      have h1 := vertex_injective m hn
      have h2 : (m : ℤ) * Multiplicative.toAdd g = 0 := by linarith
      have h3 : Multiplicative.toAdd g = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd (by exact_mod_cast h) hm
        · exact h
      exact Multiplicative.toAdd.injective h3
    induction a using cusp_cases with
    | hp =>
      induction b using cusp_cases with
      | hp => exact absurd rfl hab
      | hv n => exact key n hb
    | hv n => exact key n ha
  eq_one_of_pow_eq_one g n hn h := by
    have h1 : Multiplicative.toAdd (g ^ n) = 0 := by rw [h]; rfl
    rw [toAdd_pow, nsmul_eq_mul] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (by exact_mod_cast h2) hn
    · exact Multiplicative.toAdd.injective h2

/-- The cusps of a disc with one puncture and `m ≥ 1` marked points on its boundary form a
Farey set, as an instance. -/
instance instIsFareyAction (m : ℕ) [NeZero m] : IsFareyAction (Multiplicative ℤ) (Cusp m) :=
  isFareyAction m (NeZero.ne m)

end PuncturedPolygon

end FareySet
