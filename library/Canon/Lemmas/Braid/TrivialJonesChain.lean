import Canon.Lemmas.Braid.BlockSumCycles
import Canon.Lemmas.Braid.TrivialJonesComponents
import Canon.Lemmas.Braid.TrivialJonesWords
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring

/-!
# Chains of blocks with the Jones polynomial of an unlink

The chain of `j + 1` blocks is the block sum of a first word on eight strands and `j` copies of
the word `Braid.TrivialJones.blockWord 0`: a word on `7 * j + 8` strands in which the last strand
of every block is the first strand of the next.  Its closure is a connected sum of the closures
of the blocks along the components of the common strands.

This file counts the cycles of the permutation of a chain, and the tuples of permutations of
three letters that a chain fixes under the Artin action, by the value of the last entry of the
tuple.

* `Braid.TrivialJones.chainWord w j`: the chain with first block `w` and `j` further blocks.
* `Braid.TrivialJones.numCycles_strandPerm_chainWord`: a chain of `j + 1` blocks with two cycles
  each has `j + 2` cycles.
* `Braid.TrivialJones.card_fixed_chainWord_last`: the number of fixed tuples with a given last
  entry is a power of the number for one block.
* `Braid.TrivialJones.not_four_dvd_card_fixed_chainWord`: the number of all fixed tuples is
  `4 * 12 ^ (j + 1) + 2 * 3 ^ (j + 1)`, which is not divisible by `4`.
-/

namespace Braid

namespace TrivialJones

open Equiv

/-- The chain of `j + 1` blocks on `7 * j + 8` strands: the first block is the word `w` on eight
strands, the other `j` blocks are copies of `blockWord 0`, and the last strand of every block is
the first strand of the next. -/
def chainWord (w : List (Fin (8 - 1) × Bool)) : (j : ℕ) → List (Fin (7 * j + 7 + 1 - 1) × Bool)
  | 0 => w
  | j + 1 => blockSum (m := 7 * j + 7) (n := 7) (chainWord w j) (blockWord 0)

/-- The chain of `j + 2` blocks is the chain of `j + 1` blocks with one more block after it. -/
theorem chainWord_succ (w : List (Fin (8 - 1) × Bool)) (j : ℕ) :
    chainWord w (j + 1) = blockSum (m := 7 * j + 7) (n := 7) (chainWord w j) (blockWord 0) := rfl

/-- A chain with a non-empty first block is not the empty word. -/
theorem chainWord_ne_nil {w : List (Fin (8 - 1) × Bool)} (hw : w ≠ []) (j : ℕ) :
    chainWord w j ≠ [] := by
  cases j with
  | zero => exact hw
  | succ j =>
    rw [chainWord_succ, blockSum]
    intro h
    have h2 := (List.append_eq_nil_iff.1 h).2
    rw [List.map_eq_nil_iff] at h2
    exact absurd h2 (by decide)

/-- **The cycles of a chain.**  If the permutation of the first block has two cycles, the
permutation of the chain of `j + 1` blocks has `j + 2` cycles: every further block has two
cycles, one of which is joined to a cycle of the chain before it. -/
theorem numCycles_strandPerm_chainWord (w : List (Fin (8 - 1) × Bool))
    (hw : ClosedBraid.numCycles (strandPerm w) = 2) (j : ℕ) :
    ClosedBraid.numCycles (strandPerm (chainWord w j)) = j + 2 := by
  induction j with
  | zero => exact hw
  | succ j ih =>
    have h := numCycles_strandPerm_blockSum (m := 7 * j + 7) (n := 7) (chainWord w j) (blockWord 0)
    have h0 : ClosedBraid.numCycles (strandPerm (blockWord 0)) = 2 :=
      numCycles_strandPerm_blockWord 0
    rw [ih] at h
    have h' : ClosedBraid.numCycles
        (strandPerm (blockSum (m := 7 * j + 7) (n := 7) (chainWord w j) (blockWord 0))) =
        j + 1 + 2 := by
      have h0' : ClosedBraid.numCycles (strandPerm (n := 7 + 1) (blockWord 0)) = 2 := h0
      omega
    exact h'

/-- The number of tuples of permutations of three letters, fixed by one block, whose last entry
is a given permutation `y`: `12` for the identity and for a transposition, `3` for a cycle of
length three. -/
def lastCount (y : Perm (Fin 3)) : ℕ :=
  if y = 1 then 12 else if Perm.sign y = 1 then 3 else 12

/-- Conjugate permutations have the same count. -/
theorem lastCount_eq_of_isConj {x y : Perm (Fin 3)} (h : IsConj x y) :
    lastCount x = lastCount y := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  subst hc
  unfold lastCount
  have h1 : c * x * c⁻¹ = 1 ↔ x = 1 := by
    constructor
    · intro h
      have := congrArg (fun z => c⁻¹ * z * c) h
      simpa [mul_assoc] using this
    · rintro rfl
      simp
  have h2 : Perm.sign (c * x * c⁻¹) = Perm.sign x := by
    rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
  simp only [h1, h2]

/-- A count of the elements with a property is the sum, over the values of a function, of the
counts of the elements with the property and this value. -/
theorem card_subtype_eq_sum_card_and {α β : Type*} [Finite α] [Fintype β] (P : α → Prop)
    (φ : α → β) : Nat.card {x // P x} = ∑ g : β, Nat.card {x // P x ∧ φ x = g} := by
  have e : {x // P x} ≃ Σ g : β, {x // P x ∧ φ x = g} :=
    { toFun := fun x => ⟨φ x.1, x.1, x.2, rfl⟩
      invFun := fun q => ⟨q.2.1, q.2.2.1⟩
      left_inv := fun x => rfl
      right_inv := fun q => by
        obtain ⟨g, x, hx, rfl⟩ := q
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]

/-- **The fixed tuples of a chain, by their last entry.**  Suppose that the first block `w` and
the block `blockWord 0` both fix `lastCount y` tuples of permutations of three letters with the
last entry `y`, for every `y`, and that the first and the last entry of a tuple fixed by
`blockWord 0` are conjugate.  Then the chain of `j + 1` blocks fixes `lastCount y ^ (j + 1)`
tuples with the last entry `y`. -/
theorem card_fixed_chainWord_last (w : List (Fin (8 - 1) × Bool))
    (hw : ∀ y : Perm (Fin 3),
      Nat.card {f : Fin 8 → Perm (Fin 3) // artinTuple w f = f ∧ f 7 = y} = lastCount y)
    (h0 : ∀ y : Perm (Fin 3),
      Nat.card {f : Fin 8 → Perm (Fin 3) // artinTuple (blockWord 0) f = f ∧ f 7 = y} =
        lastCount y)
    (hc : ∀ f : Fin 8 → Perm (Fin 3), artinTuple (blockWord 0) f = f → IsConj (f 0) (f 7))
    (j : ℕ) (y : Perm (Fin 3)) :
    Nat.card {f : Fin (7 * j + 7 + 1) → Perm (Fin 3) //
        artinTuple (chainWord w j) f = f ∧ f (Fin.last (7 * j + 7)) = y} =
      lastCount y ^ (j + 1) := by
  induction j generalizing y with
  | zero =>
    rw [zero_add, pow_one]
    exact hw y
  | succ j ih =>
    have e : {f : Fin (7 * (j + 1) + 7 + 1) → Perm (Fin 3) //
          artinTuple (chainWord w (j + 1)) f = f ∧ f (Fin.last (7 * (j + 1) + 7)) = y} ≃
        {f : Fin (7 * j + 7 + 7 + 1) → Perm (Fin 3) //
          artinTuple (blockSum (m := 7 * j + 7) (n := 7) (chainWord w j) (blockWord 0)) f = f ∧
            True ∧ tupleBlock (7 * j + 7) (by omega) f (Fin.last 7) = y} :=
      Equiv.subtypeEquivRight fun f => ⟨fun h => ⟨h.1, trivial, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [Nat.card_congr e, card_fixed_blockSum (chainWord w j) (blockWord 0) (fun _ => True)
      (fun f₂ => f₂ (Fin.last 7) = y)]
    have h1 : ∀ g : Perm (Fin 3), Nat.card {f₁ : Fin (7 * j + 7 + 1) → Perm (Fin 3) //
        (artinTuple (chainWord w j) f₁ = f₁ ∧ True) ∧ f₁ (Fin.last (7 * j + 7)) = g} =
        lastCount g ^ (j + 1) := fun g => by
      rw [← ih g]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun f => by rw [and_true])
    have h2 : ∀ g : Perm (Fin 3), lastCount g ^ (j + 1) *
        Nat.card {f₂ : Fin (7 + 1) → Perm (Fin 3) //
          (artinTuple (blockWord 0) f₂ = f₂ ∧ f₂ (Fin.last 7) = y) ∧ f₂ 0 = g} =
        lastCount y ^ (j + 1) * Nat.card {f₂ : Fin (7 + 1) → Perm (Fin 3) //
          (artinTuple (blockWord 0) f₂ = f₂ ∧ f₂ (Fin.last 7) = y) ∧ f₂ 0 = g} := fun g => by
      by_cases hne : Nonempty {f₂ : Fin (7 + 1) → Perm (Fin 3) //
          (artinTuple (blockWord 0) f₂ = f₂ ∧ f₂ (Fin.last 7) = y) ∧ f₂ 0 = g}
      · obtain ⟨f₂, ⟨hf, hy⟩, hg⟩ := hne
        have hcl := lastCount_eq_of_isConj (hc f₂ hf)
        rw [hg] at hcl
        have hy' : f₂ 7 = y := hy
        rw [hy'] at hcl
        rw [hcl]
      · rw [not_nonempty_iff] at hne
        rw [Nat.card_of_isEmpty, mul_zero, mul_zero]
    simp_rw [h1, h2]
    rw [← Finset.mul_sum, ← card_subtype_eq_sum_card_and
      (fun f₂ : Fin (7 + 1) → Perm (Fin 3) =>
        artinTuple (blockWord 0) f₂ = f₂ ∧ f₂ (Fin.last 7) = y) (fun f₂ => f₂ 0)]
    have h3 : Nat.card {f₂ : Fin (7 + 1) → Perm (Fin 3) //
        artinTuple (blockWord 0) f₂ = f₂ ∧ f₂ (Fin.last 7) = y} = lastCount y := h0 y
    rw [h3]
    ring

/-- The sum of a function of `lastCount` over the six permutations of three letters. -/
theorem sum_comp_lastCount (F : ℕ → ℕ) :
    ∑ y : Perm (Fin 3), F (lastCount y) = 4 * F 12 + 2 * F 3 := by
  have h : ∀ y : Perm (Fin 3), F (lastCount y) = if lastCount y = 12 then F 12 else F 3 := by
    intro y
    unfold lastCount
    split_ifs <;> simp_all
  simp_rw [h]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have h4 : (Finset.univ.filter fun y : Perm (Fin 3) => lastCount y = 12).card = 4 := by decide
  have h2 : (Finset.univ.filter fun y : Perm (Fin 3) => ¬ lastCount y = 12).card = 2 := by decide
  rw [h4, h2]

/-- **The number of fixed tuples of a chain.**  Under the hypotheses of
`card_fixed_chainWord_last` the chain of `j + 1` blocks fixes `4 * 12 ^ (j + 1) + 2 * 3 ^ (j + 1)`
tuples of permutations of three letters. -/
theorem card_fixed_chainWord (w : List (Fin (8 - 1) × Bool))
    (hw : ∀ y : Perm (Fin 3),
      Nat.card {f : Fin 8 → Perm (Fin 3) // artinTuple w f = f ∧ f 7 = y} = lastCount y)
    (h0 : ∀ y : Perm (Fin 3),
      Nat.card {f : Fin 8 → Perm (Fin 3) // artinTuple (blockWord 0) f = f ∧ f 7 = y} =
        lastCount y)
    (hc : ∀ f : Fin 8 → Perm (Fin 3), artinTuple (blockWord 0) f = f → IsConj (f 0) (f 7))
    (j : ℕ) :
    Nat.card {f : Fin (7 * j + 7 + 1) → Perm (Fin 3) // artinTuple (chainWord w j) f = f} =
      4 * 12 ^ (j + 1) + 2 * 3 ^ (j + 1) := by
  rw [card_subtype_eq_sum_card_and
    (fun f : Fin (7 * j + 7 + 1) → Perm (Fin 3) => artinTuple (chainWord w j) f = f)
    (fun f => f (Fin.last (7 * j + 7)))]
  simp_rw [card_fixed_chainWord_last w hw h0 hc j]
  exact sum_comp_lastCount (fun c => c ^ (j + 1))

/-- The number of tuples of permutations of three letters fixed by a chain is not divisible by
`4`: it is `4 * 12 ^ (j + 1) + 2 * 3 ^ (j + 1)`, and a power of `3` is odd. -/
theorem not_four_dvd_card_fixed_chainWord (w : List (Fin (8 - 1) × Bool))
    (hw : ∀ y : Perm (Fin 3),
      Nat.card {f : Fin 8 → Perm (Fin 3) // artinTuple w f = f ∧ f 7 = y} = lastCount y)
    (h0 : ∀ y : Perm (Fin 3),
      Nat.card {f : Fin 8 → Perm (Fin 3) // artinTuple (blockWord 0) f = f ∧ f 7 = y} =
        lastCount y)
    (hc : ∀ f : Fin 8 → Perm (Fin 3), artinTuple (blockWord 0) f = f → IsConj (f 0) (f 7))
    (j : ℕ) :
    ¬ 4 ∣ Nat.card {f : Fin (7 * j + 7 + 1) → Perm (Fin 3) //
      artinTuple (chainWord w j) f = f} := by
  rw [card_fixed_chainWord w hw h0 hc j]
  have h3 : Odd (3 ^ (j + 1)) := Odd.pow (by decide)
  obtain ⟨c, hc'⟩ := h3
  rw [hc']
  omega

end TrivialJones

end Braid
