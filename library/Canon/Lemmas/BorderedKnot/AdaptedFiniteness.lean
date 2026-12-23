/-
Supports and gradings of iterated operations.
-/
import Canon.Lemmas.BorderedKnot.BoxProductRelation
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Finite.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Supports of iterated operations

An element of the support of an iterate or of a product of adjacent outputs comes from the
supports of its factors, so iterates have lists of the expected length and products of adjacent
entries keep an additive grading and shorten a list by one.
-/

open Finsupp Filter

namespace BorderedKnot.Coefficients

variable {X Y V α β H : Type*}

/-- An element of the support of a linear extension comes from one of a summand. -/
theorem exists_of_mem_support_spread {f : X → Y →₀ ZMod 2} {v : X →₀ ZMod 2} {b : Y}
    (h : b ∈ (spread f v).support) : ∃ a ∈ v.support, b ∈ (f a).support := by
  rw [spread_apply, Finsupp.mem_support_iff, Finsupp.sum_apply] at h
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨a, ha, Finsupp.mem_support_iff.2 fun h0 => hne ?_⟩
  simp [h0]

/-- An element of the support of a cutting sum comes from one of a cut. -/
theorem exists_of_mem_support_splitSum {f : List α → List α → Y →₀ ZMod 2} {as : List α} {b : Y}
    (h : b ∈ (splitSum f as).support) : ∃ u v, u ++ v = as ∧ b ∈ (f u v).support := by
  classical
  induction as generalizing f with
  | nil => exact ⟨[], [], rfl, h⟩
  | cons a r ih =>
    rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
    · exact ⟨[], a :: r, rfl, h⟩
    · obtain ⟨u, v, huv, hb⟩ := ih h
      exact ⟨a :: u, v, by simp [huv], hb⟩

/-- An element of the support of a change of basis is an image. -/
theorem exists_of_mem_support_mapDomain {e : X → Y} {v : X →₀ ZMod 2} {b : Y}
    (h : b ∈ (mapDomain e v).support) : ∃ a ∈ v.support, e a = b := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support h)

variable (y : H → List α → β × H →₀ ZMod 2) (mulB : β → β → β →₀ ZMod 2)

/-- The outputs of `n` steps form a list of length `n`. -/
theorem length_of_mem_iterate (n : ℕ) (h : H) (as : List α) :
    ∀ p ∈ (iterate y n h as).support, p.1.length = n := by
  classical
  induction n generalizing h as with
  | zero =>
    intro p hp
    simp only [iterate] at hp
    split_ifs at hp
    · simp [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
    · simp at hp
  | succ n ih =>
    intro p hp
    obtain ⟨u, v, -, hp⟩ := exists_of_mem_support_splitSum hp
    obtain ⟨q, -, hp⟩ := exists_of_mem_support_spread hp
    obtain ⟨r, hr, rfl⟩ := exists_of_mem_support_mapDomain hp
    simp [consFst, ih q.2 v r hr]

/-- Products of adjacent entries keep an additive grading. -/
theorem pList_balance [AddCommMonoid V] (ω : β → V)
    (hmul : ∀ a b, ∀ c ∈ (mulB a b).support, ω c = ω a + ω b) :
    ∀ (l : List β), ∀ q ∈ (pList mulB l).support, (q.map ω).sum = (l.map ω).sum
  | [], q, hq => by simp [pList] at hq
  | [_], q, hq => by simp [pList] at hq
  | a :: b :: r, q, hq => by
    classical
    rcases Finset.mem_union.1 (Finsupp.support_add hq) with hq | hq
    · obtain ⟨c, hc, rfl⟩ := exists_of_mem_support_mapDomain hq
      simp [hmul a b c hc, add_assoc]
    · obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_mapDomain hq
      simp [pList_balance ω hmul (b :: r) s hs]

/-- Products of adjacent entries shorten a list by one. -/
theorem pList_length : ∀ (l : List β), ∀ q ∈ (pList mulB l).support, q.length + 1 = l.length
  | [], q, hq => by simp [pList] at hq
  | [_], q, hq => by simp [pList] at hq
  | a :: b :: r, q, hq => by
    classical
    rcases Finset.mem_union.1 (Finsupp.support_add hq) with hq | hq
    · obtain ⟨c, -, rfl⟩ := exists_of_mem_support_mapDomain hq
      simp
    · obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_mapDomain hq
      simp [← pList_length (b :: r) s hs]

end BorderedKnot.Coefficients
