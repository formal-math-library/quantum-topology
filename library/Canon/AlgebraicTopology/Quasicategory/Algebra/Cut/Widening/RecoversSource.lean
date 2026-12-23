import Canon.AlgebraicTopology.Quasicategory.Algebra.Cut.Sanity

universe u
open CategoryTheory Limits Simplicial Opposite SimplexCategory MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory
noncomputable section
namespace SSet.CutSanity

/-- The threshold cut relates `a` and `b` iff both or neither lie below `t`.
Catalogue: ht-def-cut-in-n. -/
theorem ofThreshold_rel_iff (n t : ℕ) (a b : Fin (n + 1)) :
    (Cut.ofThreshold n t).rel a b ↔ (a.val < t ↔ b.val < t) :=
  decide_eq_decide

/-- Off the source's regime `1 ≤ t ≤ n`: for `t > n` the threshold cut is the one-class cut, the
value that the source gives to the base point `∗` alone.
Catalogue: ht-def-cut-in-n. -/
theorem ofThreshold_of_lt (n t : ℕ) (h : n < t) :
    Cut.ofThreshold n t = Cut.ofFinPointed none := by
  refine Cut.ext (Setoid.ext fun a b => ?_)
  rw [Cut.ofFinPointed, Option.elim_none, ofThreshold_rel_iff, ofThreshold_rel_iff]
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- On the source's regime `1 ≤ t ≤ n` the threshold cut has two classes: `0` and `t` lie in
different ones, so it is not the one-class cut of `∗`.
Catalogue: ht-def-cut-in-n. -/
theorem ofThreshold_ne_ofFinPointed_none (n t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ n) :
    Cut.ofThreshold n t ≠ Cut.ofFinPointed none := by
  intro h
  have h0 : (Cut.ofFinPointed (n := n) none).rel 0 ⟨t, by omega⟩ :=
    (ofThreshold_rel_iff n 0 _ _).2 (iff_of_false (Nat.not_lt_zero _) (Nat.not_lt_zero _))
  rw [← h, ofThreshold_rel_iff] at h0
  change (0 < t ↔ t < t) at h0
  omega

/-- The printed formula of `Cut(α)`, for every `i`: `x` lies below `cutThreshold α i` iff
`α x < i`; so `j = cutThreshold α i` satisfies `α (j - 1) < i ≤ α j` whenever `0 < j ≤ m`.
Catalogue: ht-con-lift-of-the-cut-functor-to-the-associative-operad. -/
theorem lt_cutThreshold_iff {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (i : ℕ)
    (x : Fin (m + 1)) : x.val < cutThreshold α i ↔ (α x).val < i := by
  constructor
  · intro hx
    by_contra h
    have hle : cutThreshold α i ≤ x.val := by
      rw [cutThreshold, ← Fin.card_Iio x]
      refine Finset.card_le_card fun y hy => ?_
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_Iio]
      by_contra hxy
      exact h (lt_of_le_of_lt (Fin.le_def.1 (α.monotone (not_lt.1 hxy))) hy.2)
    omega
  · intro hx
    have hle : x.val + 1 ≤ cutThreshold α i := by
      rw [cutThreshold, ← Fin.card_Iic x]
      refine Finset.card_le_card fun y hy => ?_
      rw [Finset.mem_Iic] at hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        lt_of_le_of_lt (Fin.le_def.1 (α.monotone hy)) hx⟩
    omega

/-- Off the source's regime `1 ≤ i ≤ n`: `cutThreshold α 0 = 0` and `cutThreshold α i = m + 1`
for `i > n`; `cutMap` reads both as `∗`.
Catalogue: ht-con-lift-of-the-cut-functor-to-the-associative-operad. -/
theorem cutThreshold_off_regime {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) :
    cutThreshold α 0 = 0 ∧ ∀ i, n < i → cutThreshold α i = m + 1 := by
  refine ⟨Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ => Nat.not_lt_zero _),
    fun i hi => ?_⟩
  rw [cutThreshold, Finset.filter_true_of_mem fun x _ => by have := (α x).isLt; omega,
    Finset.card_univ, Fintype.card_fin]

/-- On the regime, a value that is neither `0` nor `m + 1`: for `δ⁰ : [1] → [2]` (image `{1, 2}`),
`cutThreshold δ⁰ 1 = 0` and `cutThreshold δ⁰ 2 = 1`.
Catalogue: ht-con-lift-of-the-cut-functor-to-the-associative-operad. -/
theorem cutThreshold_delta_zero :
    cutThreshold (SimplexCategory.δ (n := 1) 0).toOrderHom 1 = 0 ∧
      cutThreshold (SimplexCategory.δ (n := 1) 0).toOrderHom 2 = 1 := by
  decide

end SSet.CutSanity
end
