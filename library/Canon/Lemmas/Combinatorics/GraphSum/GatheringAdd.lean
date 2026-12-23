/-
The sum over the gatherings for a sum of weights.
-/
import Canon.Lemmas.Combinatorics.GraphSum.Gathering

/-!
# Gatherings for a sum of weights

The sum over the gatherings of a multiset into vertices is an exponential, so it takes a sum of two
weights to the split product of the sums.  If a weight vanishes as soon as certain elements are
there, so does the sum.

## Main results

* `GraphSum.gatheringSum_add`: the sum of two weights.
* `GraphSum.gatheringSum_add_of_forall`: a second weight on some of the elements alone.
* `GraphSum.gatheringSum_eq_prod`: vertices with one element each.
-/

noncomputable section

open SplitProduct

namespace GraphSum

variable {R A : Type*} [CommRing R]

/-- The split product at a multiset of values. -/
theorem splitMul_map {B : Type*} (f g : Multiset A → R) (h : B → A) (M : Multiset B) :
    splitMul f g (M.map h) = splitMul (fun S => f (S.map h)) (fun S => g (S.map h)) M := by
  induction M using Multiset.induction_on generalizing f g with
  | empty => simp
  | cons a M ih => simp only [Multiset.map_cons, splitMul_cons, ih]

/-- A split product with a function that vanishes as soon as certain elements are there. -/
theorem splitMul_add_of_forall {f : Multiset A → R} (g : Multiset A → R) {L : Multiset A}
    (hf : ∀ a ∈ L, ∀ S, f (a ::ₘ S) = 0) (M : Multiset A) :
    splitMul f g (L + M) = splitMul f (fun S => g (L + S)) M := by
  induction L using Multiset.induction_on generalizing g with
  | empty => simp
  | cons a L ih =>
    rw [Multiset.cons_add, splitMul_cons, ih _ fun b hb => hf b (Multiset.mem_cons_of_mem hb)]
    simp only [Multiset.cons_add, add_eq_left]
    simp [splitMul, hf a (Multiset.mem_cons_self a L)]

variable [Algebra ℚ R] {φ ψ : Multiset A → R}

/-- **The gatherings for a sum of weights** are the split product. -/
theorem gatheringSum_add (hφ : φ 0 = 0) (hψ : ψ 0 = 0) (M : Multiset A) :
    gatheringSum (fun S => φ S + ψ S) M = splitMul (gatheringSum φ) (gatheringSum ψ) M := by
  have h0 : φ 0 + ψ 0 = 0 := by rw [hφ, hψ, add_zero]
  induction hn : M.card using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M _ =>
      rw [gatheringSum_cons (φ := fun S => φ S + ψ S) h0, splitMul_congr (fun _ _ => rfl)
        (g' := splitMul (gatheringSum φ) (gatheringSum ψ)) fun e he => ih e.card (by
          have := Multiset.card_le_card he
          rw [← hn, Multiset.card_cons]
          omega) e rfl, splitMul_add_left, splitMul_cons, add_comm]
      congr 1
      · rw [splitMul_left_comm]
        exact splitMul_congr (fun _ _ => rfl) fun e _ => (gatheringSum_cons hψ a e).symm
      · rw [← splitMul_assoc]
        exact splitMul_congr (fun e _ => (gatheringSum_cons hφ a e).symm) fun _ _ => rfl

/-- The sum vanishes with an element that no vertex may have. -/
theorem gatheringSum_cons_eq_zero (hψ : ψ 0 = 0) {a : A} (ha : ∀ S, ψ (a ::ₘ S) = 0)
    (S : Multiset A) : gatheringSum ψ (a ::ₘ S) = 0 := by
  rw [gatheringSum_cons hψ]
  simp [splitMul, ha]

/-- **A second weight on some of the elements alone**: the elements `L` are not in its vertices. -/
theorem gatheringSum_add_of_forall (hφ : φ 0 = 0) (hψ : ψ 0 = 0) {L : Multiset A}
    (hL : ∀ a ∈ L, ∀ S, ψ (a ::ₘ S) = 0) (M : Multiset A) :
    gatheringSum (fun S => ψ S + φ S) (L + M) =
      splitMul (gatheringSum ψ) (fun S => gatheringSum φ (L + S)) M := by
  rw [gatheringSum_add hψ hφ,
    splitMul_add_of_forall _ fun a ha => gatheringSum_cons_eq_zero hψ (hL a ha)]

/-- **Vertices with one element each.** -/
theorem gatheringSum_eq_prod (hψ : ψ 0 = 0) {M : Multiset A}
    (h : ∀ S ≤ M, 1 < S.card → ψ S = 0) : gatheringSum ψ M = (M.map fun a => ψ {a}).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have h1 := splitMul_add_of_forall (f := fun U => if U.card = 0 then ψ {a} else 0)
      (gatheringSum ψ) (L := M) (fun b _ S => if_neg (by simp)) 0
    rw [add_zero, splitMul_zero, Multiset.card_zero, if_pos rfl, add_zero] at h1
    rw [Multiset.map_cons, Multiset.prod_cons, gatheringSum_cons hψ,
      ← ih fun S hS => h S (hS.trans (Multiset.le_cons_self M a)), ← h1]
    refine splitMul_congr (fun U hU => ?_) fun _ _ => rfl
    split_ifs with h0
    · rw [Multiset.card_eq_zero.1 h0]
      rfl
    · exact h _ ((Multiset.cons_le_cons_iff a).2 hU) (by rw [Multiset.card_cons]; omega)

end GraphSum
