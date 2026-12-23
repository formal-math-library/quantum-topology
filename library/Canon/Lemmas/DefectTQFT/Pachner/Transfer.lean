/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.Pachner.Exchange
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Lattice

/-!
# The piecewise linear map of an exchange

Barycentric coordinates on a complex are functions of the vertices that are non-negative, live on
a face and sum to one. The exchange of `A` for `Q` moves the least coordinate on `A` evenly over
to `Q`; this identifies the points of the complex before with those after, and fixes the points
of the faces that the exchange keeps.

* `DefectTQFT.Away.InFaces`: the points of a complex.
* `DefectTQFT.Away.transfer`: the map.
* `DefectTQFT.Away.inFaces_transfer`, `DefectTQFT.Away.transfer_transfer`: it is a bijection.
* `DefectTQFT.Away.transfer_of_inFaces`: it fixes the common points.
-/

open Finset Function

noncomputable section

namespace DefectTQFT.Away

variable {V : Type*} {K : Set (Finset V)} {A Q : Finset V} {x : V → ℝ}

/-- Barycentric coordinates of a point of a complex. -/
def InFaces (K : Set (Finset V)) (x : V → ℝ) : Prop :=
  ∃ s ∈ K, (∀ v, 0 ≤ x v) ∧ (∀ v, v ∉ s → x v = 0) ∧ ∑ v ∈ s, x v = 1

variable [DecidableEq V]

omit [DecidableEq V] in
open Classical in
/-- The support of a point is a face. -/
theorem InFaces.exists_support (hK : Pachner.IsFiniteComplex K)
    (h : InFaces K x) :
    ∃ s ∈ K, (∀ v, v ∈ s ↔ x v ≠ 0) ∧ (∀ v, 0 ≤ x v) ∧ ∑ v ∈ s, x v = 1 := by
  obtain ⟨s, hs, h0, hsupp, hsum⟩ := h
  refine ⟨s.filter fun v => x v ≠ 0, hK.mem_of_subset hs (filter_subset _ _), fun v => ?_, h0, ?_⟩
  · simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hv => by_contra fun h => hv (hsupp v h)
  · rwa [sum_filter_ne_zero]

/-- The least coordinate on `A` is moved evenly over to `Q`. -/
def transfer (A Q : Finset V) (hA : A.Nonempty) (x : V → ℝ) (v : V) : ℝ :=
  x v + A.inf' hA x *
    ((if v ∈ Q then (A.card : ℝ) / Q.card else 0) - if v ∈ A then 1 else 0)

/-- The transfer is continuous. -/
theorem continuous_transfer (A Q : Finset V) (hA : A.Nonempty) :
    Continuous (transfer A Q hA) :=
  continuous_pi fun v => (continuous_apply v).add
    ((Continuous.finset_inf'_apply hA fun i _ => continuous_apply i).mul continuous_const)

omit [DecidableEq V] in
/-- The least coordinate is positive only on faces that contain `A`. -/
theorem subset_of_inf'_ne_zero {s : Finset V} (hA : A.Nonempty) (h0 : ∀ v, 0 ≤ x v)
    (hs : ∀ v, v ∈ s ↔ x v ≠ 0) (ht : A.inf' hA x ≠ 0) : A ⊆ s := fun v hv => (hs v).2 fun h =>
  ht (le_antisymm (h ▸ inf'_le _ hv) (le_inf' hA _ fun w _ => h0 w))

variable (hAQ : Pachner.IsExchange K A Q) (hK : Pachner.IsFiniteComplex K)
include hAQ hK

/-- The least coordinate on `Q` vanishes, as `Q` is no face. -/
theorem exists_eq_zero_right (hx : InFaces K x) : ∃ v ∈ Q, x v = 0 := by
  classical
  obtain ⟨s, hs, hsupp, -, -⟩ := hx.exists_support hK
  by_contra hne
  push Not at hne
  exact hAQ.not_mem (hK.mem_of_subset hs fun v hv => (hsupp v).2 (hne v hv))

/-- The transfer leads into the exchanged complex. -/
theorem inFaces_transfer (hx : InFaces K x) :
    InFaces (Pachner.exchange K A Q) (transfer A Q hAQ.nonempty_left x) := by
  classical
  obtain ⟨s, hs, hsupp, h0, hsum⟩ := hx.exists_support hK
  set t := A.inf' hAQ.nonempty_left x with ht
  have ht0 : 0 ≤ t := le_inf' _ _ fun v _ => h0 v
  by_cases htz : t = 0
  · have e : transfer A Q hAQ.nonempty_left x = x := funext fun v => by
      simp [transfer, ← ht, htz]
    rw [e]
    obtain ⟨a, ha, hat⟩ := A.exists_mem_eq_inf' hAQ.nonempty_left x
    refine ⟨s, ⟨fun h => (hsupp a).1 (h ha) ?_, Or.inl hs⟩, h0,
      fun v hv => by_contra fun h => hv ((hsupp v).2 h), hsum⟩
    rw [← hat, ← ht, htz]
  have hAs : A ⊆ s := subset_of_inf'_ne_zero hAQ.nonempty_left h0 hsupp htz
  obtain ⟨a, ha, hat⟩ := A.exists_mem_eq_inf' hAQ.nonempty_left x
  have haQ : a ∉ Q := disjoint_left.1 hAQ.disjoint ha
  have hq : (0 : ℝ) < Q.card := Nat.cast_pos.2 hAQ.nonempty_right.card_pos
  have hval : ∀ v, transfer A Q hAQ.nonempty_left x v =
      x v + t * ((if v ∈ Q then (A.card : ℝ) / Q.card else 0) - if v ∈ A then 1 else 0) :=
    fun _ => rfl
  refine ⟨(s ∪ Q).erase a, ⟨fun h => (mem_erase.1 (h ha)).1 rfl, Or.inr ?_⟩, fun v => ?_,
    fun v hv => ?_, ?_⟩
  · refine hK.mem_of_subset hs (union_subset hAs fun v hv => ?_)
    obtain ⟨hv, hvQ⟩ := mem_sdiff.1 hv
    exact (mem_union.1 (mem_of_mem_erase hv)).resolve_right hvQ
  · rw [hval]
    by_cases hvA : v ∈ A
    · rw [if_pos hvA, if_neg (disjoint_left.1 hAQ.disjoint hvA)]
      have : t ≤ x v := inf'_le _ hvA
      linarith
    · rw [if_neg hvA, sub_zero]
      split_ifs
      · exact add_nonneg (h0 v) (mul_nonneg ht0 (by positivity))
      · simpa using h0 v
  · rw [hval]
    by_cases hva : v = a
    · subst hva
      rw [if_pos ha, if_neg haQ, ← hat, ← ht]
      ring
    · simp only [mem_erase, ne_eq, hva, not_false_eq_true, mem_union, true_and, not_or] at hv
      rw [if_neg hv.2, if_neg fun h => hv.1 (hAs h),
        not_not.1 (mt (hsupp v).2 hv.1)]
      ring
  · rw [sum_erase _ (by rw [hval, if_pos ha, if_neg haQ, ← hat, ← ht]; ring)]
    simp only [hval, mul_sub, mul_ite, mul_zero, mul_one, sum_add_distrib, sum_sub_distrib,
      sum_ite_mem, sum_const, nsmul_eq_mul]
    have hQ : (s ∪ Q) ∩ Q = Q := inter_eq_right.2 subset_union_right
    have hA : (s ∪ Q) ∩ A = A := inter_eq_right.2 (hAs.trans subset_union_left)
    have hS : ∑ v ∈ s ∪ Q, x v = 1 := by
      rw [← hsum]
      exact (sum_subset subset_union_left fun v _ hv => not_not.1 (mt (hsupp v).2 hv)).symm
    rw [hQ, hA, hS]
    field_simp
    ring

/-- The reverse transfer undoes the transfer. -/
theorem transfer_transfer (hx : InFaces K x) :
    transfer Q A hAQ.nonempty_right (transfer A Q hAQ.nonempty_left x) = x := by
  classical
  obtain ⟨q, hq, hqx⟩ := exists_eq_zero_right hAQ hK hx
  obtain ⟨s, -, -, h0, -⟩ := hx.exists_support hK
  set t := A.inf' hAQ.nonempty_left x with ht
  have hval : ∀ v ∈ Q, transfer A Q hAQ.nonempty_left x v =
      x v + t * ((A.card : ℝ) / Q.card) := fun v hv => by
    simp [transfer, ← ht, hv, disjoint_right.1 hAQ.disjoint hv]
  have hinf : Q.inf' hAQ.nonempty_right (transfer A Q hAQ.nonempty_left x) =
      t * ((A.card : ℝ) / Q.card) := by
    refine le_antisymm ((inf'_le _ hq).trans (by rw [hval q hq, hqx, zero_add]))
      (le_inf' _ _ fun v hv => ?_)
    rw [hval v hv]
    linarith [h0 v]
  have hA0 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hAQ.nonempty_left.card_pos.ne'
  have hQ0 : (Q.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hAQ.nonempty_right.card_pos.ne'
  funext v
  show transfer A Q hAQ.nonempty_left x v + _ = x v
  rw [hinf]
  by_cases hvA : v ∈ A
  · simp only [transfer, ← ht, hvA, disjoint_left.1 hAQ.disjoint hvA, if_true, if_false]
    field_simp
    ring
  · by_cases hvQ : v ∈ Q
    · simp only [transfer, ← ht, hvA, hvQ, if_true, if_false]
      ring
    · simp [transfer, hvA, hvQ]

/-- The common points of the two complexes are fixed. -/
theorem transfer_of_inFaces (hx' : InFaces (Pachner.exchange K A Q) x) :
    transfer A Q hAQ.nonempty_left x = x := by
  classical
  obtain ⟨s, ⟨hAs, -⟩, hsupp, h0, -⟩ :=
    hx'.exists_support (hK.exchange hAQ.nonempty_left Q)
  have ht : A.inf' hAQ.nonempty_left x = 0 :=
    by_contra fun h => hAs (subset_of_inf'_ne_zero hAQ.nonempty_left h0 hsupp h)
  exact funext fun v => by simp [transfer, ht]

end DefectTQFT.Away

end
