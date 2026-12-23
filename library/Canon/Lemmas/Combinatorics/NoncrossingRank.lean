import Canon.Combinatorics.NoncrossingPartition
import Mathlib.Data.Fintype.Quotient
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The grading of noncrossing partitions

The meet, the two extreme elements, and the rank `n` minus the number of blocks, which is strictly
monotone.

## Main results

* `NoncrossingPartition.meet`, `NoncrossingPartition.discrete`, `NoncrossingPartition.indiscrete`.
* `NoncrossingPartition.rank`, `NoncrossingPartition.strictMono_rank`.
* `NoncrossingPartition.card_quotient_ker`: the number of blocks of a labelling by representatives.
-/

namespace NoncrossingPartition

variable {n : ℕ}

/-- The intersection of two noncrossing partitions. -/
def meet (p q : NoncrossingPartition n) : NoncrossingPartition n :=
  ⟨p.1 ⊓ q.1, fun a b c d hab hbc hcd h1 h2 =>
    ⟨p.2 a b c d hab hbc hcd h1.1 h2.1, q.2 a b c d hab hbc hcd h1.2 h2.2⟩⟩

theorem le_meet_iff {r p q : NoncrossingPartition n} : r ≤ p.meet q ↔ r ≤ p ∧ r ≤ q :=
  show r.1 ≤ p.1 ⊓ q.1 ↔ r.1 ≤ p.1 ∧ r.1 ≤ q.1 from le_inf_iff

/-- The partition into singletons. -/
def discrete (n : ℕ) : NoncrossingPartition n :=
  ⟨⊥, fun a _ c _ hab hbc _ h _ => absurd (h : a = c) (hab.trans hbc).ne⟩

/-- The partition with one block. -/
def indiscrete (n : ℕ) : NoncrossingPartition n :=
  ⟨⊤, fun _ _ _ _ _ _ _ _ _ => trivial⟩

theorem discrete_le (p : NoncrossingPartition n) : discrete n ≤ p :=
  (bot_le : (⊥ : Setoid (Fin n)) ≤ p.1)

theorem le_indiscrete (p : NoncrossingPartition n) : p ≤ indiscrete n :=
  (le_top : p.1 ≤ (⊤ : Setoid (Fin n)))

/-- The rank: the number of points less the number of blocks. -/
noncomputable def rank (p : NoncrossingPartition n) : ℕ := n - Nat.card (Quotient p.1)

theorem card_quotient_le (p : NoncrossingPartition n) : Nat.card (Quotient p.1) ≤ n :=
  (Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := p.1))).trans
    (Nat.card_fin n).le

theorem rank_add_card (p : NoncrossingPartition n) : p.rank + Nat.card (Quotient p.1) = n :=
  Nat.sub_add_cancel p.card_quotient_le

/-- Merging blocks raises the rank. -/
theorem strictMono_rank : StrictMono (rank (n := n)) := by
  intro p q hpq
  have hle : p.1 ≤ q.1 := hpq.le
  let f : Quotient p.1 → Quotient q.1 := Quotient.map' id fun _ _ h => hle h
  have hf : Function.Surjective f := fun z =>
    Quotient.inductionOn z fun x => ⟨Quotient.mk _ x, rfl⟩
  have hlt : Nat.card (Quotient q.1) < Nat.card (Quotient p.1) := by
    refine lt_of_le_of_ne (Nat.card_le_card_of_surjective f hf)
      fun h => hpq.not_ge fun x y hxy => ?_
    have hbij := hf.bijective_of_nat_card_le h.ge
    exact Quotient.exact (hbij.injective (a₁ := Quotient.mk _ x) (a₂ := Quotient.mk _ y)
      (Quotient.sound hxy))
  have := p.rank_add_card
  have := q.rank_add_card
  omega

/-- When a labelling sends each point to a representative of its block, the blocks are as many as
the representatives. -/
theorem card_quotient_ker {f : Fin n → Fin n} (hf : ∀ x, f (f x) = f x) :
    Nat.card (Quotient (Setoid.ker f)) = (Finset.univ.filter fun x => f x = x).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := Quotient.lift (fun x => ⟨f x, hf x⟩) fun a b h => Subtype.ext h
      invFun := fun x => Quotient.mk _ x.1
      left_inv := fun z => Quotient.inductionOn z fun x => Quotient.sound (hf x)
      right_inv := fun x => Subtype.ext x.2 }

end NoncrossingPartition
