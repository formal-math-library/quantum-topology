import Canon.Export.FiniteType.CrossingCount
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# Crossing counts and linking matrices of closed braids

The crossing count of two different colours is the sum of the signed crossings of the pairs of
strands of these colours, hence twice an entry of the linking matrix of the word when the colours
name the components of the closure.

## Main results

* `Export.crossingCount_mk_eq`: the count may be taken on any word.
* `Export.two_mul_linkingMatrix_eq_crossingCount`: the entries of the linking matrix.
-/

namespace Export

open Braid Equiv
open ReshetikhinTuraev (Component linkingMatrix crossing crossingAux)

variable {n : ℕ} {κ : Type*}

open scoped Classical in
/-- The crossing count may be read on any word of the braid. -/
theorem crossingCount_mk_eq (w : List (Fin (n - 1) × Bool)) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (BraidGroup.mk n (FreeGroup.mk w)) f z =
      weightedExponent (fun x y => if s(x, y) = z then 1 else 0) w f := by
  unfold crossingCount
  refine weightedExponent_congr _ ?_ f
  rw [FreeGroup.mk_toWord]
  exact (BraidGroup.mk_surjective n (BraidGroup.mk n (FreeGroup.mk w))).choose_spec

open scoped Classical in
/-- The crossings of the strands of two different colours, summed over the pairs of strands,
make the weighted exponent sum of the pair of colours. -/
theorem sum_crossingAux_eq_weightedExponent (lab : Fin n → κ) {j k : κ} (hjk : j ≠ k)
    (w : List (Fin (n - 1) × Bool)) (p : Perm (Fin n)) :
    (∑ a, ∑ b, if lab a = j ∧ lab b = k then crossingAux w p a b else 0) =
      weightedExponent (fun x y => if s(x, y) = s(j, k) then 1 else 0) w (lab ∘ ⇑p) := by
  induction w generalizing p with
  | nil => simp [crossingAux, weightedExponent]
  | cons l w ih =>
    set P := p ⟨l.1.val, by omega⟩
    set Q := p ⟨l.1.val + 1, by omega⟩
    set s : ℤ := if l.2 then 1 else -1
    have hPQ : P ≠ Q := p.injective.ne (by simp [Fin.ext_iff])
    have hw : weightedExponent (fun x y => if s(x, y) = s(j, k) then (1 : ℤ) else 0) (l :: w)
        (lab ∘ ⇑p) = (if (lab P = j ∧ lab Q = k) ∨ (lab Q = j ∧ lab P = k) then s else 0) +
        weightedExponent (fun x y => if s(x, y) = s(j, k) then (1 : ℤ) else 0) w
          (lab ∘ ⇑(p * BraidGroup.adjSwap n l.1)) := by
      rw [weightedExponent_cons]
      congr 1
      have e1 : s(lab P, lab Q) = s(j, k) ↔ (lab P = j ∧ lab Q = k) ∨ (lab Q = j ∧ lab P = k) :=
        by rw [Sym2.eq_iff]; tauto
      have e2 : s(lab Q, lab P) = s(j, k) ↔ (lab P = j ∧ lab Q = k) ∨ (lab Q = j ∧ lab P = k) :=
        by rw [Sym2.eq_swap]; exact e1
      rcases hl : l.2 with _ | _ <;>
        by_cases h : (lab P = j ∧ lab Q = k) ∨ (lab Q = j ∧ lab P = k) <;>
        simp [s, hl, h, e1, e2, P, Q, Function.comp_apply] at *
    have hpt : ∀ a b, (if lab a = j ∧ lab b = k then crossingAux (l :: w) p a b else 0) =
        ((if a = P ∧ b = Q then (if lab P = j ∧ lab Q = k then s else 0) else 0) +
          (if a = Q ∧ b = P then (if lab Q = j ∧ lab P = k then s else 0) else 0)) +
        if lab a = j ∧ lab b = k then crossingAux w (p * BraidGroup.adjSwap n l.1) a b else 0 := by
      intro a b
      rw [crossingAux]
      by_cases h1 : a = P ∧ b = Q
      · obtain ⟨rfl, rfl⟩ := h1
        by_cases h : lab P = j ∧ lab Q = k <;> simp [h, hPQ, s, P, Q]
      · by_cases h2 : a = Q ∧ b = P
        · obtain ⟨rfl, rfl⟩ := h2
          by_cases h : lab Q = j ∧ lab P = k <;> simp [h, hPQ.symm, s, P, Q]
        · simp [h1, h2, P, Q]
    rw [hw]
    simp only [hpt, Finset.sum_add_distrib, ih]
    simp only [ite_and]
    congr 1
    split_ifs <;> simp_all

/-- **Twice a linking entry is a crossing count.** For colours that name the components of the
closure of a word, twice the entry of the linking matrix at two different components is the
crossing count of their colours. -/
theorem two_mul_linkingMatrix_eq_crossingCount (w : List (Fin (n - 1) × Bool)) {lab : Fin n → κ}
    (hlab : ∀ p q, lab p = lab q ↔ Component.mk w p = Component.mk w q) {a b : Fin n}
    (hab : lab a ≠ lab b) :
    2 * linkingMatrix w (Component.mk w a) (Component.mk w b) =
      crossingCount (BraidGroup.mk n (FreeGroup.mk w)) lab s(lab a, lab b) := by
  classical
  have h := sum_crossingAux_eq_weightedExponent lab hab w 1
  rw [Perm.coe_one, Function.comp_id] at h
  rw [ReshetikhinTuraev.two_mul_linkingMatrix, crossingCount_mk_eq, ← h]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [← hlab x a, ← hlab y b]
  rfl

end Export
