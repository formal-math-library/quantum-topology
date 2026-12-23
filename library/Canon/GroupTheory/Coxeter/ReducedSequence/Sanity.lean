import Canon.GroupTheory.Coxeter.ReducedSequence
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype

namespace ReducedSequenceSanity

open Group

universe u v

variable {W : Type u} {ι : Type v} [Group W]

/-! ### General properties -/

/-- The product of a sequence of one index is the element that it names. -/
theorem sequenceProduct_singleton (s : ι → W) (a : ι) : sequenceProduct s [a] = s a := by
  simp [sequenceProduct]

/-- The product of a concatenation is the product of the products. -/
theorem sequenceProduct_append (s : ι → W) (i j : List ι) :
    sequenceProduct s (i ++ j) = sequenceProduct s i * sequenceProduct s j := by
  simp [sequenceProduct]

/-- The empty sequence is reduced. -/
theorem isReducedSequence_nil (s : ι → W) : IsReducedSequence s [] :=
  fun _ _ => Nat.zero_le _

/-- A sequence of one index is reduced exactly when the element that it names is not `1`. -/
theorem isReducedSequence_singleton_iff (s : ι → W) (a : ι) :
    IsReducedSequence s [a] ↔ s a ≠ 1 := by
  constructor
  · intro h ha
    have := h [] (by simp [sequenceProduct, ha])
    simp at this
  · intro ha j hj
    cases j with
    | nil => exact absurd (by simpa [sequenceProduct] using hj.symm) ha
    | cons b l => simp

/-- Two equal neighbours that name an involution can be cancelled, so such a sequence is not
reduced. -/
theorem not_isReducedSequence_of_adjacent (s : ι → W) (a : ι) (ha : s a * s a = 1)
    (i j : List ι) : ¬ IsReducedSequence s (i ++ a :: a :: j) := by
  intro h
  have := h (i ++ j) (by simp [sequenceProduct, ← mul_assoc, ha])
  simp at this

/-- An initial part of a reduced sequence is reduced. -/
theorem isReducedSequence_of_append_left (s : ι → W) (i j : List ι)
    (h : IsReducedSequence s (i ++ j)) : IsReducedSequence s i := by
  intro i' hi'
  have := h (i' ++ j) (by rw [sequenceProduct_append, sequenceProduct_append, hi'])
  simpa using this

/-- A final part of a reduced sequence is reduced. -/
theorem isReducedSequence_of_append_right (s : ι → W) (i j : List ι)
    (h : IsReducedSequence s (i ++ j)) : IsReducedSequence s j := by
  intro j' hj'
  have := h (i ++ j') (by rw [sequenceProduct_append, sequenceProduct_append, hj'])
  simpa using this

/-- Every product of members of the family is the product of a reduced sequence. -/
theorem exists_isReducedSequence (s : ι → W) (i : List ι) :
    ∃ j : List ι, IsReducedSequence s j ∧ sequenceProduct s j = sequenceProduct s i := by
  induction h : i.length using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    by_cases hi : IsReducedSequence s i
    · exact ⟨i, hi, rfl⟩
    · unfold IsReducedSequence at hi
      push Not at hi
      obtain ⟨j, hj, hlt⟩ := hi
      obtain ⟨j', hj', hprod⟩ := ih j.length (h ▸ hlt) j rfl
      exact ⟨j', hj', hprod.trans hj⟩

/-- Two reduced sequences with the same product have the same length: the length of the element. -/
theorem length_eq_of_isReducedSequence (s : ι → W) {i j : List ι} (hi : IsReducedSequence s i)
    (hj : IsReducedSequence s j) (h : sequenceProduct s i = sequenceProduct s j) :
    i.length = j.length :=
  le_antisymm (hi j h.symm) (hj i h)

/-- The order of the product is seen by the reduced sequences of a family that is not closed under
inverses. In the symmetric group on three letters take `a = (0 1)`, the rotation `b : 0 ↦ 1 ↦ 2 ↦ 0`
and `c = b a = (0 2)`. The sequence `(a, b)` is reduced, as `a b = (1 2)` is none of `1`, `a`,
`b`, `c`; the sequence `(b, a)` is not, as it has the product of the sequence `(c)`. -/
theorem isReducedSequence_pair_iff_order :
    IsReducedSequence ![Equiv.swap (0 : Fin 3) 1, finRotate 3, Equiv.swap (0 : Fin 3) 2] [0, 1] ∧
      ¬ IsReducedSequence ![Equiv.swap (0 : Fin 3) 1, finRotate 3, Equiv.swap (0 : Fin 3) 2]
        [1, 0] := by
  constructor
  · intro j hj
    by_contra hlt
    match j, hlt with
    | [], _ => revert hj; decide
    | [a], _ => revert hj; fin_cases a <;> decide
    | _ :: _ :: _, h => simp at h
  · intro h
    have := h [2] (by decide)
    simp at this

/-! ### Coxeter systems: the notion of Mathlib -/

/-- For a Coxeter system, whose simple reflections are the chosen family, a sequence is reduced
exactly when it is reduced in the sense of Mathlib: its length is the length of its product. -/
theorem isReducedSequence_simple_iff {B : Type v} {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (ω : List B) : IsReducedSequence cs.simple ω ↔ cs.IsReduced ω := by
  constructor
  · intro h
    obtain ⟨ω', hω', hprod⟩ := cs.exists_isReduced (cs.wordProd ω)
    have h1 : ω.length ≤ ω'.length :=
      h ω' (by simpa [sequenceProduct, CoxeterSystem.wordProd] using hprod.symm)
    have h2 := cs.length_wordProd_le ω
    unfold CoxeterSystem.IsReduced at hω' ⊢
    rw [← hprod] at hω'
    omega
  · intro h j hj
    have h1 : cs.wordProd j = cs.wordProd ω := by
      simpa [sequenceProduct, CoxeterSystem.wordProd] using hj
    have h2 := cs.length_wordProd_le j
    unfold CoxeterSystem.IsReduced at h
    rw [h1, h] at h2
    exact h2

/-! ### The Weyl group of type `A₂`

The Weyl group of `sl₃` is the symmetric group on three letters; its simple reflections `s₁`, `s₂`
are the transpositions of neighbours. There are `t = 3` positive roots. -/

/-- The sequence `(1, 2, 1)` is reduced: no sequence of length at most `2` has the same product. -/
theorem isReducedSequence_A₂_longest :
    IsReducedSequence ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] [0, 1, 0] := by
  intro j hj
  by_contra hlt
  match j, hlt with
  | [], _ => revert hj; decide
  | [a], _ => revert hj; fin_cases a <;> decide
  | [a, b], _ => revert hj; fin_cases a <;> fin_cases b <;> decide
  | _ :: _ :: _ :: _, h => simp at h

/-- The product `s₁ s₂` of the sequence `(1, 2)` is taken in the order of the sequence: it sends
the letter `0` to `1`, as `s₂` fixes `0` and `s₁` then sends it to `1`. -/
theorem sequenceProduct_A₂_two_apply_zero :
    sequenceProduct ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] [0, 1] 0 = 1 := by
  decide

/-- The braid relation: the sequences `(1, 2, 1)` and `(2, 1, 2)` have the same product. -/
theorem sequenceProduct_A₂_braid :
    sequenceProduct ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] [0, 1, 0] =
      sequenceProduct ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] [1, 0, 1] := by
  decide

/-- The sequence `(1, 2, 1, 2)` is not reduced although no two neighbours are equal: it has the
product of `(2, 1)`. -/
theorem not_isReducedSequence_A₂_four :
    ¬ IsReducedSequence ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] [0, 1, 0, 1] := by
  intro h
  have := h [1, 0] (by decide)
  simp at this

/-- In type `A₂` no reduced sequence is longer than the number `3` of positive roots. -/
theorem length_le_three_of_isReducedSequence_A₂ (i : List (Fin 2))
    (h : IsReducedSequence ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] i) :
    i.length ≤ 3 := by
  have key : ∀ g : Equiv.Perm (Fin 3), ∃ j : List (Fin 2), j.length ≤ 3 ∧
      sequenceProduct ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] j = g := by
    have hcases : ∀ g : Equiv.Perm (Fin 3),
        g = sequenceProduct ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] [] ∨
        g = sequenceProduct ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] [0] ∨
        g = sequenceProduct ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] [1] ∨
        g = sequenceProduct ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] [0, 1] ∨
        g = sequenceProduct ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] [1, 0] ∨
        g = sequenceProduct ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] [0, 1, 0] := by
      decide
    intro g
    rcases hcases g with h | h | h | h | h | h
    · exact ⟨[], by simp, h.symm⟩
    · exact ⟨[0], by simp, h.symm⟩
    · exact ⟨[1], by simp, h.symm⟩
    · exact ⟨[0, 1], by simp, h.symm⟩
    · exact ⟨[1, 0], by simp, h.symm⟩
    · exact ⟨[0, 1, 0], by simp, h.symm⟩
  obtain ⟨j, hj, hprod⟩ :=
    key (sequenceProduct ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2] i)
  exact (h j hprod).trans hj

end ReducedSequenceSanity
