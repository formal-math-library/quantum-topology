import Canon.ColoredJones.Braid
import Canon.Braid.Closure
import Canon.Lemmas.Braid.Geometric
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The permutation of a braid word whose closure is a knot

For a braid word whose closure is a knot the permutation of the strands is a single cycle
through all positions, and the number of strands minus one has the parity of the exponent sum.

## Main results

* `ColoredJones.isCycleOn_of_isClosure`: the single cycle.
* `ColoredJones.even_of_isCycleOn`: the parity.
-/

open scoped Manifold

namespace ColoredJones

open Braid

variable {m : ℕ}

/-- The permutation of the slots along the reversed word is the inverse permutation. -/
theorem strandPerm_reverse (u : List (Fin (m - 1) × Bool)) :
    strandPerm u.reverse = (strandPerm u)⁻¹ := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.reverse_cons, strandPerm_append, ih, strandPerm_cons, strandPerm_cons, mul_inv_rev]
    simp [BraidGroup.adjSwap, Equiv.swap_inv]

/-- The sign of the permutation of the slots along a word. -/
theorem sign_strandPerm (u : List (Fin (m - 1) × Bool)) :
    Equiv.Perm.sign (strandPerm u) = (-1) ^ u.length := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [strandPerm_cons, map_mul, ih, BraidGroup.adjSwap, Equiv.Perm.sign_swap,
      List.length_cons, pow_succ]
    simp [Fin.ext_iff]

/-- The length of a word has the parity of its exponent sum. -/
theorem even_length_sub_wordExponent (u : List (Fin (m - 1) × Bool)) :
    Even ((u.length : ℤ) - wordExponent u) := by
  induction u with
  | nil => simp [wordExponent]
  | cons x u ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨i, b⟩ := x
    cases b
    · exact ⟨k + 1, by simp [wordExponent] at hk ⊢; omega⟩
    · exact ⟨k, by simp [wordExponent] at hk ⊢; omega⟩

/-- For a word whose permutation of the slots is a single cycle through all slots, the number
of strands minus one has the parity of the exponent sum. -/
theorem even_of_isCycleOn (hm : 0 < m) (w : List (Fin (m - 1) × Bool))
    (hw : (strandPerm w).IsCycleOn Set.univ) :
    Even ((m : ℤ) - 1 - wordExponent w) := by
  have hlen : Even ((w.length : ℤ) - ((m : ℤ) - 1)) := by
    by_cases h1 : m = 1
    · subst h1
      have : w = [] := by
        cases w with
        | nil => rfl
        | cons x _ => exact x.1.elim0
      simp [this]
    · have h2 : 2 ≤ m := by omega
      have hsupp : (strandPerm w).support = Finset.univ := by
        ext x
        simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
        intro hx
        obtain ⟨y, hy⟩ : ∃ y : Fin m, y ≠ x := by
          by_cases h0 : x.val = 0
          · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
        exact hy ((hw.2 (Set.mem_univ x) (Set.mem_univ y)).eq_of_left hx).symm
      have hcyc : (strandPerm w).IsCycle := by
        rw [Equiv.Perm.isCycle_iff_exists_isCycleOn]
        refine ⟨Set.univ, ?_, hw, fun x _ => Set.mem_univ x⟩
        exact ⟨⟨0, by omega⟩, Set.mem_univ _, ⟨1, by omega⟩, Set.mem_univ _,
          fun e => by have := congrArg Fin.val e; simp at this⟩
      have hsign := hcyc.sign
      rw [hsupp, Finset.card_univ, Fintype.card_fin, sign_strandPerm] at hsign
      rcases Nat.even_or_odd w.length with hl | hl <;> rcases Nat.even_or_odd m with hm' | hm'
      · rw [hl.neg_one_pow, hm'.neg_one_pow] at hsign
        exact absurd hsign (by decide)
      · obtain ⟨a, ha⟩ := hl
        obtain ⟨b, hb⟩ := hm'
        exact ⟨a - b, by omega⟩
      · obtain ⟨a, ha⟩ := hl
        obtain ⟨b, hb⟩ := hm'
        exact ⟨a - b + 1, by omega⟩
      · rw [hl.neg_one_pow, hm'.neg_one_pow] at hsign
        exact absurd hsign (by decide)
  have h3 := even_length_sub_wordExponent w
  have : (m : ℤ) - 1 - wordExponent w =
      ((w.length : ℤ) - wordExponent w) - ((w.length : ℤ) - ((m : ℤ) - 1)) := by ring
  rw [this]
  exact h3.sub hlen

/-- For a braid word whose closure is a knot there is at least one strand and the permutation
of the slots along the word is a single cycle through all slots. -/
theorem isCycleOn_of_isClosure (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K) :
    0 < m ∧ (strandPerm w).IsCycleOn Set.univ := by
  obtain ⟨w', L', hw', ⟨f, hf, -⟩, -⟩ := h
  have hperm : strandPerm w' = strandPerm w := by
    rw [strandPerm_eq_toPerm_inv, strandPerm_eq_toPerm_inv, hw']
  rw [hperm] at hf
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, ?_⟩
  · subst h0
    exact (f 0).elim0
  · refine ⟨(strandPerm w).bijective.bijOn_univ, ?_⟩
    intro x _ y _
    obtain ⟨c, hc, -⟩ := hf x
    obtain ⟨c', hc', -⟩ := hf y
    have : c = c' := Subsingleton.elim _ _
    subst this
    exact hc.symm.trans hc'

end ColoredJones
