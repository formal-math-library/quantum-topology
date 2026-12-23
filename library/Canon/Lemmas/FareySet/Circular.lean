import Canon.FareySet.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Order
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Group.Action.Basic

/-!
# Calculus of cyclic orders and of crossing pairs

A cyclic order becomes a linear order when the circle is cut at a point. Every statement about
the relative position of finitely many points of a cyclically ordered set can therefore be checked
in a linear order, where it is decided by case analysis. This file provides that reduction, and
the first properties of the crossing relation `FareySet.Crosses` and of Farey actions that follow
from it.

## Main definitions

* `FareySet.IsFareyAction G C`: the laws of the action of the fundamental group of a surface on
  the cusps of its universal cover, as a class.  They are the first three fields of
  `FareySet.IdealTriangulation`; the lemmas on ideal triangulations are stated for a Farey action
  and reach a triangulation through `FareySet.IdealTriangulation.isFareyAction`.

## Main results

* `FareySet.exists_linearOrder_sbtw`: a linear order with a prescribed least element from which
  the cyclic order is recovered.
* `FareySet.crosses_iff`: crossing of two pairs in terms of the positions of their ends.
* `FareySet.sbtw_smul_iff`, `FareySet.crosses_map_smul_iff`: a Farey action preserves the strict
  cyclic order and the crossing relation.
* `FareySet.eq_one_of_smul_mem_of_finite`, `FareySet.eq_one_of_map_smul_eq`: in a Farey action no
  element other than the identity maps a finite set with two distinct cusps into itself; in
  particular none preserves a pair of distinct cusps.
-/

namespace FareySet

variable {C : Type*} [CircularOrder C]

/-- For three distinct points exactly one of the two cyclic orientations holds; this is the
existence part. -/
theorem sbtw_or_sbtw {o a b : C} (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) :
    sbtw o a b ∨ sbtw o b a := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rw [sbtw_iff_not_btw] at h1 h2
  push Not at h1 h2
  rcases h1.antisymm (btw_cyclic_left (btw_cyclic_left h2)) with h | h | h
  · exact hab h.symm
  · exact hoa h.symm
  · exact hob h

/-- The relation obtained by cutting the circle at `o`: the point `o` comes first, and the other
points follow in their cyclic order. -/
def cutLT (o a b : C) : Prop :=
  (a = o ∧ b ≠ o) ∨ sbtw o a b

/-- The cut relation is irreflexive. -/
theorem cutLT_irrefl (o a : C) : ¬ cutLT o a a := by
  rintro (⟨h1, h2⟩ | h)
  · exact h2 h1
  · exact sbtw_irrefl_right h

/-- The cut relation is transitive. -/
theorem cutLT_trans {o a b c : C} (hab : cutLT o a b) (hbc : cutLT o b c) : cutLT o a c := by
  rcases hab with ⟨h1, h2⟩ | hab
  · rcases hbc with ⟨h3, _⟩ | hbc
    · exact absurd h3 h2
    · refine Or.inl ⟨h1, ?_⟩
      rintro rfl
      exact sbtw_irrefl_left_right hbc
  · rcases hbc with ⟨h3, _⟩ | hbc
    · subst h3
      exact absurd hab sbtw_irrefl_left_right
    · exact Or.inr (sbtw_trans_right hab hbc)

/-- Any two points are comparable for the cut relation. -/
theorem cutLT_trichotomous (o a b : C) : cutLT o a b ∨ a = b ∨ cutLT o b a := by
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  by_cases ha : a = o
  · exact Or.inl (Or.inl ⟨ha, fun h => hab (ha.trans h.symm)⟩)
  by_cases hb : b = o
  · exact Or.inr (Or.inr (Or.inl ⟨hb, ha⟩))
  rcases sbtw_or_sbtw (Ne.symm ha) (Ne.symm hb) hab with h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr (Or.inr h))

/-- Two consecutive steps of the cut relation give the cyclic order. -/
theorem sbtw_of_cutLT {o a b c : C} (hab : cutLT o a b) (hbc : cutLT o b c) : sbtw a b c := by
  rcases hab with ⟨h1, h2⟩ | hab
  · rcases hbc with ⟨h3, _⟩ | hbc
    · exact absurd h3 h2
    · rw [h1]; exact hbc
  · rcases hbc with ⟨h3, _⟩ | hbc
    · subst h3
      exact absurd hab sbtw_irrefl_left_right
    · have hne_ab : a ≠ b := by rintro rfl; exact sbtw_irrefl_right hab
      have hne_bc : b ≠ c := by rintro rfl; exact sbtw_irrefl_right hbc
      have hac := sbtw_trans_right hab hbc
      have hne_ac : a ≠ c := by rintro rfl; exact sbtw_irrefl_right hac
      rcases sbtw_or_sbtw hne_ab hne_ac hne_bc with h | h
      · exact h
      · have h' : sbtw o c b := hab.trans_left h
        exact absurd (sbtw_cyclic_left h') (sbtw_asymm hbc)

/-- The cyclic order in terms of the cut relation at any point `o`. -/
theorem sbtw_iff_cutLT (o a b c : C) :
    sbtw a b c ↔ (cutLT o a b ∧ cutLT o b c) ∨ (cutLT o b c ∧ cutLT o c a) ∨
      (cutLT o c a ∧ cutLT o a b) := by
  constructor
  · intro h
    have hab : a ≠ b := by rintro rfl; exact sbtw_irrefl_left h
    have hbc : b ≠ c := by rintro rfl; exact sbtw_irrefl_right h
    have hac : a ≠ c := by rintro rfl; exact sbtw_irrefl_left_right h
    by_cases ha : a = o
    · subst ha
      exact Or.inl ⟨Or.inl ⟨rfl, hab.symm⟩, Or.inr h⟩
    by_cases hb : b = o
    · subst hb
      exact Or.inr (Or.inl ⟨Or.inl ⟨rfl, hbc.symm⟩, Or.inr (sbtw_cyclic_left h)⟩)
    by_cases hc : c = o
    · subst hc
      exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, ha⟩, Or.inr (sbtw_cyclic_right h)⟩)
    rcases sbtw_or_sbtw (Ne.symm ha) (Ne.symm hb) hab with P | P <;>
    rcases sbtw_or_sbtw (Ne.symm hb) (Ne.symm hc) hbc with Q | Q <;>
    rcases sbtw_or_sbtw (Ne.symm hc) (Ne.symm ha) hac.symm with R | R
    · exact Or.inl ⟨Or.inr P, Or.inr Q⟩
    · exact Or.inl ⟨Or.inr P, Or.inr Q⟩
    · exact Or.inr (Or.inr ⟨Or.inr R, Or.inr P⟩)
    · exact absurd (sbtw_cyclic_left Q) (sbtw_asymm (R.trans_left h))
    · exact Or.inr (Or.inl ⟨Or.inr Q, Or.inr R⟩)
    · exact absurd (sbtw_cyclic_left R) (sbtw_asymm (P.trans_left (sbtw_cyclic_left h)))
    · exact absurd (sbtw_cyclic_left P) (sbtw_asymm (Q.trans_left (sbtw_cyclic_right h)))
    · exact absurd (sbtw_cyclic_left R) (sbtw_asymm (sbtw_trans_right Q P))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact sbtw_of_cutLT h1 h2
    · exact sbtw_cyclic_right (sbtw_of_cutLT h1 h2)
    · exact sbtw_cyclic_left (sbtw_of_cutLT h1 h2)

/-- Cutting a cyclic order at a point `o` gives a linear order with least element `o` from which
the cyclic order is recovered: `sbtw a b c` holds exactly when `a < b < c`, `b < c < a` or
`c < a < b`. -/
theorem exists_linearOrder_sbtw (o : C) :
    ∃ _L : LinearOrder C, (∀ a : C, o ≤ a) ∧ ∀ a b c : C,
      sbtw a b c ↔ (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
  classical
  refine ⟨{ le := fun a b => a = b ∨ cutLT o a b
            lt := cutLT o
            le_refl := fun a => Or.inl rfl
            le_trans := ?_
            lt_iff_le_not_ge := ?_
            le_antisymm := ?_
            le_total := ?_
            toDecidableLE := Classical.decRel _
            toDecidableEq := Classical.decEq _
            toDecidableLT := Classical.decRel _ }, ?_, sbtw_iff_cutLT o⟩
  · rintro a b c (rfl | hab) (rfl | hbc)
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · exact Or.inr (cutLT_trans hab hbc)
  · intro a b
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h')
      · exact cutLT_irrefl o _ h
      · exact cutLT_irrefl o _ (cutLT_trans h h')
    · rintro ⟨rfl | h, h'⟩
      · exact absurd (Or.inl rfl) h'
      · exact h
  · rintro a b (rfl | hab) (h | hba)
    · rfl
    · rfl
    · exact h.symm
    · exact absurd (cutLT_trans hab hba) (cutLT_irrefl o _)
  · intro a b
    rcases cutLT_trichotomous o a b with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro a
    by_cases ha : o = a
    · exact Or.inl ha
    · exact Or.inr (Or.inl ⟨rfl, fun h => ha h.symm⟩)

/-- Crossing of the pairs `{a, b}` and `{c, d}`: the points `c`, `d` lie on different sides of
`{a, b}`. -/
theorem crosses_iff {a b c d : C} :
    Crosses s(a, b) s(c, d) ↔ (sbtw a c b ∧ sbtw b d a) ∨ (sbtw a d b ∧ sbtw b c a) := by
  constructor
  · rintro ⟨a', b', c', d', hab, hcd, h1, h2⟩
    rw [Sym2.eq_iff] at hab hcd
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨a, b, c, d, rfl, rfl, h1, h2⟩
    · exact ⟨a, b, d, c, rfl, Sym2.eq_swap, h1, h2⟩

/-- The crossing relation is symmetric. -/
theorem Crosses.symm {s t : Sym2 C} (h : Crosses s t) : Crosses t s := by
  obtain ⟨a, b, c, d, rfl, rfl, h1, h2⟩ := h
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw a
  rw [crosses_iff]
  simp only [hL] at *
  grind

/-- The crossing relation is symmetric. -/
theorem crosses_comm {s t : Sym2 C} : Crosses s t ↔ Crosses t s :=
  ⟨Crosses.symm, Crosses.symm⟩

/-- A degenerate pair crosses nothing. -/
theorem Crosses.not_isDiag_left {s t : Sym2 C} (h : Crosses s t) : ¬ s.IsDiag := by
  obtain ⟨a, b, c, d, rfl, rfl, h1, h2⟩ := h
  rw [Sym2.mk_isDiag_iff]
  rintro rfl
  exact sbtw_irrefl_left_right h1

/-- Nothing crosses a degenerate pair. -/
theorem Crosses.not_isDiag_right {s t : Sym2 C} (h : Crosses s t) : ¬ t.IsDiag :=
  h.symm.not_isDiag_left

/-- Two pairs with a common point do not cross. -/
theorem not_crosses_of_mem {s t : Sym2 C} {a : C} (hs : a ∈ s) (ht : a ∈ t) : ¬ Crosses s t := by
  rintro ⟨p, q, c, d, rfl, rfl, h1, h2⟩
  rw [Sym2.mem_iff] at hs ht
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw a
  simp only [hL] at *
  grind

/-- A pair does not cross itself. -/
theorem not_crosses_self (s : Sym2 C) : ¬ Crosses s s := by
  induction s using Sym2.ind with
  | _ a b => exact not_crosses_of_mem (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a b)

section Action

/-- The action of a group `G` on a cyclically ordered set `C` is a *Farey action* when it has the
properties of the action of the fundamental group of a surface on the cusps of its universal
cover: it preserves the cyclic order, and an element other than the identity fixes at most one
cusp and has infinite order.  It follows that no element other than the identity maps a pair or
a triple of distinct cusps to itself.

The disc with `N` marked points on its boundary is the case of the trivial group acting on a
cyclically ordered set with `N` elements. -/
class IsFareyAction (G : Type*) (C : Type*) [Group G] [CircularOrder C] [MulAction G C] :
    Prop where
  /-- The action preserves the cyclic order. -/
  btw_smul : ∀ (g : G) (a b c : C), btw a b c → btw (g • a) (g • b) (g • c)
  /-- An element that fixes two distinct cusps is the identity. -/
  eq_one_of_smul_eq : ∀ (g : G) (a b : C), a ≠ b → g • a = a → g • b = b → g = 1
  /-- An element of finite order is the identity. -/
  eq_one_of_pow_eq_one : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1

variable {G : Type*} [Group G] [MulAction G C] [IsFareyAction G C]

/-- A Farey action preserves the cyclic order in both directions. -/
theorem btw_smul_iff (g : G) {a b c : C} : btw (g • a) (g • b) (g • c) ↔ btw a b c := by
  constructor
  · intro h
    have h' := IsFareyAction.btw_smul g⁻¹ _ _ _ h
    simpa using h'
  · exact IsFareyAction.btw_smul g a b c

/-- A Farey action preserves the strict cyclic order. -/
theorem sbtw_smul_iff (g : G) {a b c : C} : sbtw (g • a) (g • b) (g • c) ↔ sbtw a b c := by
  rw [sbtw_iff_btw_not_btw, sbtw_iff_btw_not_btw, btw_smul_iff, btw_smul_iff]

/-- A Farey action preserves the crossing relation. -/
theorem crosses_map_smul_iff (g : G) {s t : Sym2 C} :
    Crosses (Sym2.map (fun x => g • x) s) (Sym2.map (fun x => g • x) t) ↔ Crosses s t := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, crosses_iff, sbtw_smul_iff]

end Action

section Stabiliser

variable {G : Type*} {C : Type*} [Group G] [MulAction G C]

/-- Every power of an element that fixes a point fixes that point. -/
theorem pow_smul_eq_of_smul_eq {g : G} {a : C} (h : g • a = a) (n : ℕ) : g ^ n • a = a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, h, ih]

/-- If an element maps a finite set into itself, a positive power of it fixes any given point of
that set. -/
theorem exists_pow_smul_eq_of_finite {S : Set C} (hS : S.Finite) {g : G}
    (hg : ∀ x ∈ S, g • x ∈ S) {a : C} (ha : a ∈ S) : ∃ n : ℕ, n ≠ 0 ∧ g ^ n • a = a := by
  have hmem : ∀ n : ℕ, g ^ n • a ∈ S := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact hg _ ih
  have : Finite S := hS
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨g ^ n • a, hmem n⟩ : S))
  have h' : g ^ i • a = g ^ j • a := congrArg Subtype.val h
  have key : ∀ i j : ℕ, i < j → g ^ i • a = g ^ j • a → ∃ n : ℕ, n ≠ 0 ∧ g ^ n • a = a := by
    intro i j hlt he
    refine ⟨j - i, by omega, ?_⟩
    have hj : j = i + (j - i) := by omega
    rw [hj, pow_add, mul_smul] at he
    exact (MulAction.injective (g ^ i) he).symm
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt h'
  · exact key j i hlt h'.symm

variable [CircularOrder C] [IsFareyAction G C]

/-- In a Farey action, an element that maps a finite set containing two distinct cusps into
itself is the identity. -/
theorem eq_one_of_smul_mem_of_finite {S : Set C} (hS : S.Finite) {g : G}
    (hg : ∀ x ∈ S, g • x ∈ S) {a b : C} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : g = 1 := by
  obtain ⟨p, hp, hpa⟩ := exists_pow_smul_eq_of_finite hS hg ha
  obtain ⟨q, hq, hqb⟩ := exists_pow_smul_eq_of_finite hS hg hb
  have h1 : g ^ (p * q) • a = a := by
    rw [pow_mul]
    exact pow_smul_eq_of_smul_eq hpa q
  have h2 : g ^ (p * q) • b = b := by
    rw [mul_comm, pow_mul]
    exact pow_smul_eq_of_smul_eq hqb p
  have h3 := IsFareyAction.eq_one_of_smul_eq (g ^ (p * q)) a b hab h1 h2
  exact IsFareyAction.eq_one_of_pow_eq_one (C := C) g (p * q) (Nat.mul_ne_zero hp hq) h3

/-- In a Farey action, an element that maps a pair of distinct cusps to itself is the identity:
it can neither fix nor exchange the two ends. -/
theorem eq_one_of_map_smul_eq {g : G} {s : Sym2 C} (hs : ¬ s.IsDiag)
    (h : Sym2.map (fun x => g • x) s = s) : g = 1 := by
  induction s using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using hs
    rw [Sym2.map_mk, Sym2.eq_iff] at h
    refine eq_one_of_smul_mem_of_finite (S := {a, b}) (Set.toFinite _) ?_ (by simp) (by simp) hab
    intro x hx
    rcases hx with rfl | rfl
    · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rcases h with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact Or.inr h1
      · exact Or.inl h1

end Stabiliser

end FareySet
