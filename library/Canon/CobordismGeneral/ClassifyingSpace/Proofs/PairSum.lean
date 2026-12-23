import Canon.Lemmas.HigherCat.GammaMonoid
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Order
import Mathlib.Data.ZMod.Basic

/-!
# Sums over the ordered pairs of letters of a word, modulo two

For a word in coloured letters and a function `φ` of two colours, the sum of `φ` over the pairs of
letters in the order of the word.  When `φ` is symmetric and vanishes on the diagonal this sum
depends only on the parities of the numbers of letters of the colours.

## Main definitions

* `CobordismGeneral.parityVec w`: the parities of the numbers of letters of the colours.
* `CobordismGeneral.pairSum φ w`: the sum over the ordered pairs of letters.

## Main results

* `CobordismGeneral.pairSum_congr_parityVec`: the dependence on the parities alone.
-/

open HigherCat

namespace CobordismGeneral

variable {α β : Type*}

section Parity

variable [DecidableEq α]

/-- The parities of the numbers of letters of the colours in a word. -/
def parityVec (w : List α) (c : α) : ZMod 2 := (w.map fun a => if a = c then 1 else 0).sum

/-- The empty word has even numbers of letters. -/
@[simp] theorem parityVec_nil : parityVec ([] : List α) = 0 := rfl

/-- The parities after one more letter. -/
theorem parityVec_cons (a : α) (w : List α) :
    parityVec (a :: w) = Pi.single a 1 + parityVec w := by
  funext c
  simp [parityVec, Pi.single_apply, eq_comm (a := c)]

/-- A sum over the letters of a word is a sum over the colours weighted by the parities. -/
theorem sum_map_eq_sum_parityVec_mul [Fintype α] (g : α → ZMod 2) (w : List α) :
    (w.map g).sum = ∑ c, parityVec w c * g c := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp [parityVec_cons, add_mul, Finset.sum_add_distrib, Pi.single_apply, ih]

end Parity

/-- The sum of `φ` over the ordered pairs of letters of a word. -/
def pairSum (φ : α → α → ZMod 2) : List α → ZMod 2
  | [] => 0
  | a :: w => (w.map (φ a)).sum + pairSum φ w

/-- The sum over pairs is additive in the function. -/
theorem pairSum_add (φ ψ : α → α → ZMod 2) (w : List α) :
    pairSum (φ + ψ) w = pairSum φ w + pairSum ψ w := by
  induction w with
  | nil => simp [pairSum]
  | cons a w ih =>
    rw [pairSum, pairSum, pairSum, ih, show (φ + ψ) a = fun b => φ a b + ψ a b from rfl,
      List.sum_map_add, add_add_add_comm]

/-- The sum over pairs of a finite sum of functions. -/
theorem pairSum_sum {ι : Type*} (s : Finset ι) (φ : ι → α → α → ZMod 2) (w : List α) :
    pairSum (∑ i ∈ s, φ i) w = ∑ i ∈ s, pairSum (φ i) w :=
  map_sum (AddMonoidHom.mk' (fun φ => pairSum φ w) fun φ ψ => pairSum_add φ ψ w) φ s

/-- The zero function has sum zero. -/
theorem pairSum_eq_zero {φ : α → α → ZMod 2} {w : List α}
    (h : ∀ a ∈ w, ∀ b ∈ w, φ a b = 0) : pairSum φ w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [pairSum,
      List.map_eq_map_iff.2 fun b hb => h a List.mem_cons_self b (List.mem_cons_of_mem _ hb),
      ih fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)]
    simp

/-- A function of two new colours, read on the old colours through a partial map. -/
def pullPair (h : α → Option β) (φ : β → β → ZMod 2) (a b : α) : ZMod 2 :=
  (h a).elim 0 fun x => (h b).elim 0 (φ x)

/-- The sum over the pairs of a recoloured word. -/
theorem pairSum_filterMap (h : α → Option β) (φ : β → β → ZMod 2) (w : List α) :
    pairSum φ (w.filterMap h) = pairSum (pullPair h φ) w := by
  have hsum : ∀ (g : β → ZMod 2) (v : List α),
      ((v.filterMap h).map g).sum = (v.map fun a => (h a).elim 0 g).sum := by
    intro g v
    induction v with
    | nil => rfl
    | cons a v ih => cases ha : h a <;> simp [ha, ih]
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases ha : h a with
    | none =>
      have : pullPair h φ a = fun _ => 0 := funext fun b => by simp [pullPair, ha]
      simp [ha, pairSum, this, ih]
    | some x =>
      have : pullPair h φ a = fun b => (h b).elim 0 (φ x) := funext fun b => by simp [pullPair, ha]
      simp [ha, pairSum, this, ih, hsum]

variable [Fintype α] [LinearOrder α]

/-- The quadratic form of a function of two colours, on vectors indexed by the colours. -/
def pairForm (φ : α → α → ZMod 2) (u : α → ZMod 2) : ZMod 2 :=
  ∑ a, ∑ b, if a < b then φ a b * u a * u b else 0

/-- The quadratic form after one more letter. -/
theorem pairForm_single_add {φ : α → α → ZMod 2} (hs : ∀ a b, φ a b = φ b a)
    (hd : ∀ a, φ a a = 0) (a : α) (u : α → ZMod 2) :
    pairForm φ (Pi.single a 1 + u) = (∑ c, u c * φ a c) + pairForm φ u := by
  have key : ∀ c d : α,
      (if c < d then φ c d * (Pi.single a 1 + u : α → ZMod 2) c *
        (Pi.single a 1 + u : α → ZMod 2) d else 0) =
      ((if c = a ∧ c < d then φ c d * u d else 0) + if d = a ∧ c < d then φ c d * u c else 0) +
        if c < d then φ c d * u c * u d else 0 := by
    intro c d
    by_cases hcd : c < d
    · by_cases hc : c = a
      · subst hc
        simp [hcd, hcd.ne', add_mul, mul_add]
      · by_cases hd' : d = a
        · subst hd'
          simp [hcd, hc, mul_add]
        · simp [hcd, hc, hd']
    · simp [hcd]
  have h1 : ∀ c : α, ((if c < a then φ c a * u c else 0) + if a < c then φ a c * u c else 0) =
      u c * φ a c := by
    intro c
    rcases lt_trichotomy c a with h | h | h
    · simp [h, h.not_gt, hs c a, mul_comm]
    · simp [h, hd]
    · simp [h, h.not_gt, mul_comm]
  have e1 : (∑ c, ∑ d, if c = a ∧ c < d then φ c d * u d else 0) =
      ∑ d, if a < d then φ a d * u d else 0 := by
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have e2 : (∑ c, ∑ d, if d = a ∧ c < d then φ c d * u c else 0) =
      ∑ c, if c < a then φ c a * u c else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single a (fun d _ hd' => by simp [hd']) (by simp)]
    simp
  simp only [pairForm, key, Finset.sum_add_distrib]
  rw [e1, e2, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun c _ => (add_comm _ _).trans (h1 c)

/-- For a symmetric function vanishing on the diagonal the sum over pairs is the quadratic form
of the parities. -/
theorem pairSum_eq_pairForm {φ : α → α → ZMod 2} (hs : ∀ a b, φ a b = φ b a)
    (hd : ∀ a, φ a a = 0) (w : List α) : pairSum φ w = pairForm φ (parityVec w) := by
  induction w with
  | nil => simp [pairSum, pairForm]
  | cons a w ih =>
    rw [pairSum, ih, parityVec_cons, pairForm_single_add hs hd, sum_map_eq_sum_parityVec_mul]

/-- For a symmetric function vanishing on the diagonal, words with the same parities have the
same sum over pairs. -/
theorem pairSum_congr_parityVec {φ : α → α → ZMod 2} (hs : ∀ a b, φ a b = φ b a)
    (hd : ∀ a, φ a a = 0) {w w' : List α} (h : parityVec w = parityVec w') :
    pairSum φ w = pairSum φ w' := by
  rw [pairSum_eq_pairForm hs hd, pairSum_eq_pairForm hs hd, h]

end CobordismGeneral
