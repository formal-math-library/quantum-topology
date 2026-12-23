/-
The product of two functions of multisets over the ways to split a multiset.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Data.Multiset.Antidiagonal
import Mathlib.Tactic.Ring

/-!
# The split product

For functions `f`, `g` of multisets the split product at `c` is `∑ f c₁ * g c₂` over the ways to
write `c = c₁ + c₂`, with multiplicity.  It is the product of the exponential generating functions
of `f` and `g`: inserting an element is a derivation.

## Main definitions

* `SplitProduct.splitMul`: the split product.

## Main results

* `SplitProduct.splitMul_cons`: the rule of Leibniz.
* `SplitProduct.splitMul_comm`, `SplitProduct.splitMul_assoc`.
* `SplitProduct.eq_zero_of_splitMul_eq_zero`: a function with value `1` at `0` is no zero divisor.
-/

namespace SplitProduct

open Multiset

variable {α A : Type*} [CommRing A]

/-- The sum of `f c₁ * g c₂` over the ways to split `c`. -/
def splitMul (f g : Multiset α → A) (c : Multiset α) : A :=
  (c.antidiagonal.map fun p => f p.1 * g p.2).sum

@[simp] theorem splitMul_zero (f g : Multiset α → A) : splitMul f g 0 = f 0 * g 0 := by
  simp [splitMul]

/-- Inserting an element is a derivation. -/
theorem splitMul_cons (f g : Multiset α → A) (a : α) (c : Multiset α) :
    splitMul f g (a ::ₘ c) =
      splitMul f (fun e => g (a ::ₘ e)) c + splitMul (fun e => f (a ::ₘ e)) g c := by
  simp [splitMul, Multiset.map_map]

theorem splitMul_congr {f f' g g' : Multiset α → A} {c : Multiset α}
    (hf : ∀ e ≤ c, f e = f' e) (hg : ∀ e ≤ c, g e = g' e) :
    splitMul f g c = splitMul f' g' c := by
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
  obtain rfl := Multiset.mem_antidiagonal.1 hp
  rw [hf _ (Multiset.le_add_right _ _), hg _ (Multiset.le_add_left _ _)]

theorem splitMul_comm (f g : Multiset α → A) (c : Multiset α) :
    splitMul f g c = splitMul g f c := by
  rw [splitMul, ← map_swap_antidiagonal, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => mul_comm _ _)

theorem splitMul_add_left (f f' g : Multiset α → A) (c : Multiset α) :
    splitMul (fun e => f e + f' e) g c = splitMul f g c + splitMul f' g c := by
  simp [splitMul, add_mul, Multiset.sum_map_add]

theorem splitMul_add_right (f g g' : Multiset α → A) (c : Multiset α) :
    splitMul f (fun e => g e + g' e) c = splitMul f g c + splitMul f g' c := by
  simp [splitMul, mul_add, Multiset.sum_map_add]

theorem splitMul_assoc (f g h : Multiset α → A) (c : Multiset α) :
    splitMul (splitMul f g) h c = splitMul f (splitMul g h) c := by
  induction c using Multiset.induction_on generalizing f g h with
  | empty => simp [mul_assoc]
  | cons a c ih =>
    rw [splitMul_cons, splitMul_cons,
      show (fun e => splitMul f g (a ::ₘ e)) = fun e =>
        splitMul f (fun x => g (a ::ₘ x)) e + splitMul (fun x => f (a ::ₘ x)) g e from
        funext fun e => splitMul_cons f g a e,
      show (fun e => splitMul g h (a ::ₘ e)) = fun e =>
        splitMul g (fun x => h (a ::ₘ x)) e + splitMul (fun x => g (a ::ₘ x)) h e from
        funext fun e => splitMul_cons g h a e,
      splitMul_add_left, splitMul_add_right, ih, ih, ih]
    ring

theorem splitMul_left_comm (f g h : Multiset α → A) (c : Multiset α) :
    splitMul f (splitMul g h) c = splitMul g (splitMul f h) c := by
  rw [← splitMul_assoc, ← splitMul_assoc,
    show splitMul f g = splitMul g f from funext (splitMul_comm f g)]

theorem splitMul_sub_left (f f' g : Multiset α → A) (c : Multiset α) :
    splitMul (fun e => f e - f' e) g c = splitMul f g c - splitMul f' g c := by
  rw [eq_sub_iff_add_eq, ← splitMul_add_left]
  simp

theorem splitMul_const_mul_left (a : A) (f g : Multiset α → A) (c : Multiset α) :
    splitMul (fun e => a * f e) g c = a * splitMul f g c := by
  simp [splitMul, mul_assoc, Multiset.sum_map_mul_left]

theorem splitMul_finsetSum_left {ι : Type*} (s : Finset ι) (f : ι → Multiset α → A)
    (g : Multiset α → A) (c : Multiset α) :
    splitMul (fun e => ∑ i ∈ s, f i e) g c = ∑ i ∈ s, splitMul (f i) g c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [splitMul]
  | insert i s hi ih => simp only [Finset.sum_insert hi, splitMul_add_left, ih]

/-- If `g 0 = 1` and `splitMul f g` vanishes up to a cardinality, so does `f`. -/
theorem eq_zero_of_splitMul_eq_zero {g : Multiset α → A} (hg : g 0 = 1) {n : ℕ}
    {f : Multiset α → A} (h : ∀ c, card c ≤ n → splitMul f g c = 0) :
    ∀ c, card c ≤ n → f c = 0 := by
  induction n generalizing f with
  | zero =>
    intro c hc
    obtain rfl := Multiset.card_eq_zero.1 (Nat.le_zero.1 hc)
    simpa [hg] using h 0 hc
  | succ n ih =>
    have hlow : ∀ c, card c ≤ n → f c = 0 := ih fun c hc => h c (hc.trans n.le_succ)
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · exact hlow 0 (by simp)
    · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hc0
      obtain ⟨e, rfl⟩ := Multiset.exists_cons_of_mem ha
      refine ih (f := fun x => f (a ::ₘ x)) (fun x hx => ?_) e (by simpa using hc)
      have h1 := h (a ::ₘ x) (by simpa using hx)
      have h0 : splitMul f (fun y => g (a ::ₘ y)) x = 0 := by
        rw [splitMul_congr (f' := fun _ => 0) (g' := fun y => g (a ::ₘ y))
          (fun y hy => hlow y ((Multiset.card_le_card hy).trans hx)) fun _ _ => rfl]
        simp [splitMul]
      rwa [splitMul_cons, h0, zero_add] at h1

end SplitProduct
