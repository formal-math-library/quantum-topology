/-
The number of components of the closure of a block sum of braid words.
-/
import Canon.Lemmas.Braid.BlockSum
import Canon.Lemmas.Braid.ClosedBraid.Link

/-!
# The cycles of a block sum

The closure of a braid word has one component for each cycle of the permutation of its strands.
The block sum of two words joins the cycle of the last strand of the first word to the cycle of
the first strand of the second word and keeps the other cycles, so it has one cycle less than
the two words together.

The cycles are counted through the tuples of elements of a commutative group that a word fixes:
on such tuples a word acts by its permutation, the fixed tuples are the functions that are
constant on the cycles, and the fixed tuples of a block sum are known from
`Braid.card_fixed_blockSum`.

* `Braid.artinTuple_eq_comp_strandPerm`: in a commutative group a word permutes the entries of a
  tuple.
* `Braid.card_fixed_eq_pow_numCycles`: a word with `c` cycles fixes `|G| ^ c` tuples of elements
  of a finite commutative group `G`.
* `Braid.card_fixed_apply_eq_mul`: in a finite commutative group the fixed tuples with a given
  entry at a given place are equally many for all values of that entry.
* `Braid.numCycles_strandPerm_blockSum`: the number of cycles of a block sum.
-/

namespace Braid

open ClosedBraid

/-- The cardinality of a finite type is the sum of the cardinalities of the fibres of a map to a
finite type. -/
theorem card_eq_sum_card_fiber {α β : Type*} [Finite α] [Fintype β] (φ : α → β) :
    Nat.card α = ∑ b, Nat.card {a // φ a = b} := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv φ).symm

section Comm

variable {G : Type*} [CommGroup G] {n : ℕ}

/-- In a commutative group a braid word acts on tuples by the permutation of its strands. -/
theorem artinTuple_eq_comp_strandPerm (w : List (Fin (n - 1) × Bool)) (f : Fin n → G) :
    artinTuple w f = f ∘ strandPerm w := by
  funext k
  exact (artinTuple_class (Set.univ : Set G) id (fun _ _ _ _ => ⟨trivial, trivial⟩)
    (fun g _ h _ => ⟨by rw [id, id, mul_comm g h, mul_inv_cancel_right],
      by rw [id, id, mul_assoc, mul_comm h g, inv_mul_cancel_left]⟩) w f (fun _ => trivial) k).2

/-- The functions on the slots that are invariant under a permutation with `c` cycles, with
values in a finite type `X`, are `|X| ^ c` in number. -/
theorem card_comp_eq_self_eq_pow (π : Equiv.Perm (Fin n)) (X : Type*) [Finite X] :
    Nat.card {f : Fin n → X // f ∘ π = f} = Nat.card X ^ numCycles π := by
  rw [← card_quotient_sameCycle_eq (existsUnique_sameCycle_cycleMin π), ← Nat.card_fun]
  have key : ∀ f : Fin n → X, f ∘ π = f → ∀ (i : ℤ) (a : Fin n), f ((π ^ i) a) = f a := by
    intro f hf i
    have h1 : ∀ a, f (π a) = f a := fun a => congrFun hf a
    have h2 : ∀ a, f (π⁻¹ a) = f a := fun a => by
      rw [← h1 (π⁻¹ a)]
      exact congrArg f (Equiv.apply_symm_apply π a)
    induction i with
    | zero => intro a; simp
    | succ i ih =>
      intro a
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h1]
    | pred i ih =>
      intro a
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, h2]
  refine Nat.card_congr
    { toFun := fun f => Quotient.lift f.1 fun a b hab => by
        obtain ⟨i, rfl⟩ := hab
        exact (key f.1 f.2 i a).symm
      invFun := fun t => ⟨fun k => t (Quotient.mk _ k), funext fun k =>
        congrArg t (Quotient.sound ⟨-1, by simp⟩)⟩
      left_inv := fun f => rfl
      right_inv := fun t => funext fun q => by
        induction q using Quotient.inductionOn with
        | _ a => rfl }

/-- **The fixed tuples in a commutative group.**  A braid word whose permutation has `c` cycles
fixes `|G| ^ c` tuples of elements of a finite commutative group `G`: the tuples that are
constant on the cycles. -/
theorem card_fixed_eq_pow_numCycles [Finite G] (w : List (Fin (n - 1) × Bool)) :
    Nat.card {f : Fin n → G // artinTuple w f = f} = Nat.card G ^ numCycles (strandPerm w) := by
  rw [← card_comp_eq_self_eq_pow]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f => by rw [artinTuple_eq_comp_strandPerm])

/-- In a finite commutative group, the tuples fixed by a braid word whose entry at the place `k`
is `g` are as many as those whose entry at `k` is `1`: a constant tuple is fixed, and the fixed
tuples are multiplied by it. -/
theorem card_fixed_apply_eq (w : List (Fin (n - 1) × Bool)) (k : Fin n) (g : G) :
    Nat.card {f : Fin n → G // (artinTuple w f = f ∧ True) ∧ f k = g} =
      Nat.card {f : Fin n → G // (artinTuple w f = f ∧ True) ∧ f k = 1} := by
  refine Nat.card_congr
    { toFun := fun f => ⟨fun j => f.1 j * g⁻¹, ⟨by
          have h := f.2.1.1
          rw [artinTuple_eq_comp_strandPerm] at h ⊢
          funext j
          exact congrArg (· * g⁻¹) (congrFun h j), trivial⟩, by
        show f.1 k * g⁻¹ = 1
        rw [f.2.2, mul_inv_cancel]⟩
      invFun := fun f => ⟨fun j => f.1 j * g, ⟨by
          have h := f.2.1.1
          rw [artinTuple_eq_comp_strandPerm] at h ⊢
          funext j
          exact congrArg (· * g) (congrFun h j), trivial⟩, by
        show f.1 k * g = g
        rw [f.2.2, one_mul]⟩
      left_inv := fun f => Subtype.ext (funext fun j => by simp)
      right_inv := fun f => Subtype.ext (funext fun j => by simp) }

/-- In a finite commutative group `G`, the tuples fixed by a braid word are `|G|` times those
among them whose entry at a given place is `1`. -/
theorem card_fixed_apply_eq_mul [Fintype G] (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    Nat.card {f : Fin n → G // artinTuple w f = f} =
      Nat.card G * Nat.card {f : Fin n → G // (artinTuple w f = f ∧ True) ∧ f k = 1} := by
  classical
  rw [card_eq_sum_card_fiber fun f : {f : Fin n → G // artinTuple w f = f} => f.1 k]
  have h : ∀ g : G, Nat.card {a : {f : Fin n → G // artinTuple w f = f} // a.1 k = g} =
      Nat.card {f : Fin n → G // (artinTuple w f = f ∧ True) ∧ f k = 1} := fun g => by
    rw [← card_fixed_apply_eq w k g]
    exact Nat.card_congr
      { toFun := fun a => ⟨a.1.1, ⟨a.1.2, trivial⟩, a.2⟩
        invFun := fun f => ⟨⟨f.1, f.2.1.1⟩, f.2.2⟩
        left_inv := fun a => rfl
        right_inv := fun f => rfl }
  rw [Finset.sum_congr rfl fun g _ => h g, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card (α := G)]

end Comm

variable {m n : ℕ}

/-- **The cycles of a block sum.**  The permutation of the block sum of two braid words has one
cycle less than the permutations of the two words together: the cycle of the last strand of the
first word and the cycle of the first strand of the second word are joined. -/
theorem numCycles_strandPerm_blockSum (w₁ : List (Fin (m + 1 - 1) × Bool))
    (w₂ : List (Fin (n + 1 - 1) × Bool)) :
    numCycles (strandPerm (blockSum w₁ w₂)) + 1 =
      numCycles (strandPerm w₁) + numCycles (strandPerm w₂) := by
  classical
  have hG : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
  have h0 := card_fixed_blockSum (G := Multiplicative (ZMod 2)) w₁ w₂ (fun _ => True)
    (fun _ => True)
  have hW : Nat.card {f : Fin (m + n + 1) → Multiplicative (ZMod 2) //
      artinTuple (blockSum w₁ w₂) f = f ∧ True ∧ True} =
      Nat.card (Multiplicative (ZMod 2)) ^ numCycles (strandPerm (blockSum w₁ w₂)) := by
    rw [← card_fixed_eq_pow_numCycles]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun f => by simp)
  have h1 := card_fixed_apply_eq_mul (G := Multiplicative (ZMod 2)) w₁ (Fin.last m)
  have h2 := card_fixed_apply_eq_mul (G := Multiplicative (ZMod 2)) w₂ 0
  rw [card_fixed_eq_pow_numCycles] at h1 h2
  rw [hW, Finset.sum_congr rfl fun g _ => by
    rw [card_fixed_apply_eq w₁ (Fin.last m) g, card_fixed_apply_eq w₂ 0 g],
    Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card (α := Multiplicative (ZMod 2))] at h0
  rw [hG] at h0 h1 h2
  have h3 : 2 ^ (numCycles (strandPerm (blockSum w₁ w₂)) + 1) =
      2 ^ (numCycles (strandPerm w₁) + numCycles (strandPerm w₂)) := by
    rw [pow_succ, pow_add, h0, h1, h2]
    ring
  exact Nat.pow_right_injective le_rfl h3

end Braid
