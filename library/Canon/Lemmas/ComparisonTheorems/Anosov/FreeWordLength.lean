/-
Word lengths in the integers and in free groups.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Word lengths in the integers and in free groups

The word length of an integer in the generator `1` is its absolute value, and that of an element of
a free group in the free generators is the length of its reduced word.
-/

open FockGoncharov Multiplicative

namespace ComparisonTheorems.Anosov

/-- A function is the word length if it grows by at most one with each letter and if each element is
a product of as many letters as it says. -/
theorem wordLength_eq_of_forall {G : Type*} [Group G] {S : Set G} {f : G → ℕ} (h1 : f 1 = 0)
    (hmul : ∀ x g, x ∈ S ∨ x⁻¹ ∈ S → f (x * g) ≤ f g + 1)
    (hf : ∀ g, ∃ l : List G, l.length = f g ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = g) (g : G) :
    wordLength S g = f g := by
  refine le_antisymm (Nat.sInf_le (hf g)) (le_csInf ⟨_, hf g⟩ ?_)
  rintro k ⟨l, rfl, hl, rfl⟩
  induction l with
  | nil => exact h1.le
  | cons x l ih =>
    rw [List.prod_cons]
    exact (hmul _ _ (hl x List.mem_cons_self)).trans
      (Nat.succ_le_succ (ih fun y hy => hl y (List.mem_cons_of_mem x hy)))

/-- The element `1` generates the integers. -/
theorem closure_int : Subgroup.closure {ofAdd (1 : ℤ)} = ⊤ :=
  eq_top_iff.2 fun n _ => Subgroup.mem_closure_singleton.2
    ⟨n.toAdd, toAdd.injective (by simp)⟩

/-- The word length of an integer in the generator `1` is its absolute value. -/
theorem wordLength_int (n : Multiplicative ℤ) :
    wordLength {ofAdd (1 : ℤ)} n = n.toAdd.natAbs := by
  refine wordLength_eq_of_forall (f := fun n => n.toAdd.natAbs) rfl (fun x g h => ?_) (fun g =>
    ⟨List.replicate g.toAdd.natAbs (ofAdd g.toAdd.sign), by simp, fun x hx => ?_, ?_⟩) n
  · have h1 : x.toAdd = 1 ∨ -x.toAdd = 1 := h.imp (congrArg toAdd) (congrArg toAdd)
    rw [toAdd_mul]
    omega
  · obtain ⟨h0, rfl⟩ := List.mem_replicate.1 hx
    rcases Int.natAbs_ne_zero.1 h0 |>.lt_or_gt with h | h
    · exact Or.inr (by rw [Int.sign_eq_neg_one_of_neg h]; rfl)
    · exact Or.inl (by rw [Int.sign_eq_one_of_pos h]; rfl)
  · rw [List.prod_replicate, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm, Int.sign_mul_natAbs,
      ofAdd_toAdd]

/-- The word length in the free generators is the length of the reduced word. -/
theorem wordLength_freeGroup {α : Type*} [DecidableEq α] (g : FreeGroup α) :
    wordLength (Set.range FreeGroup.of) g = g.norm := by
  refine wordLength_eq_of_forall (f := FreeGroup.norm) FreeGroup.norm_one (fun x g h => ?_)
    (fun g => ⟨g.toWord.map fun a => FreeGroup.mk [a], by simp [FreeGroup.norm], fun x hx => ?_,
      ?_⟩) g
  · have h1 : x.norm = 1 := by
      rcases h with ⟨a, rfl⟩ | ⟨a, h⟩
      · exact FreeGroup.norm_of a
      · rw [← FreeGroup.norm_inv_eq, ← h, FreeGroup.norm_of]
    exact (FreeGroup.norm_mul_le x g).trans (by omega)
  · obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.1 hx
    cases b
    · exact Or.inr ⟨a, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
  · conv_rhs => rw [← FreeGroup.mk_toWord (x := g)]
    induction g.toWord with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.prod_cons, ih]; rfl

end ComparisonTheorems.Anosov
