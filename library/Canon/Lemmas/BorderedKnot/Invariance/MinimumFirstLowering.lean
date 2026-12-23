/-
A full turn at the first point traded for the exterior generator there.
-/
import Canon.Lemmas.BorderedKnot.Duality.CanonicalDD
import Canon.Lemmas.BorderedKnot.Duality.Words

/-!
# A full turn at the first point traded for its exterior generator

An element with a full turn at the first point and no exterior generator there gives one with
that generator in place of the turn.  This commutes with products on either side and with the
derivatives away from the first point, and its derivative at the first point gives the element
back.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.lowered`, `BorderedKnot.lower`: the element with the generator.

## Main results

* `BorderedKnot.differential_lower`: its differential.
* `BorderedKnot.basisElem_mul_lower`, `BorderedKnot.lower_mul_basisElem`: its products.
-/

namespace BorderedKnot

open SliceState SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

/-- The weights with a full turn less at the first point. -/
def lowerWeight (W : ℕ → ℕ) : ℕ → ℕ :=
  fun t => if t = 1 then W t - 2 else W t

/-- The element of the given data with the exterior generator at the first point in place of a
full turn there, if the data have a turn and not the generator. -/
noncomputable def lowered (x y : IdemState m k) (W : ℕ → ℕ) (J : Finset ℕ) :
    SliceAlgebra m k S :=
  if 1 ∉ J ∧ 2 ≤ W 1 then ofOption (PureElement.ofData x y (lowerWeight W) (insert 1 J)) else 0

/-- The element with the exterior generator at the first point in place of a full turn there. -/
noncomputable def lower (a : PureElement m k S) : SliceAlgebra m k S :=
  lowered a.left a.right a.weight a.gens

/-- The product of two elements with the exterior generator at the first point in place of a full
turn there. -/
noncomputable def lowerPair (a b : PureElement m k S) : SliceAlgebra m k S :=
  if a.right = b.left ∧ Disjoint a.gens b.gens then
    lowered a.left b.right (fun t => a.weight t + b.weight t) (a.gens ∪ b.gens)
  else 0

/-- Elements without a turn or with the generator are not lowered. -/
theorem lower_eq_zero {a : PureElement m k S} (h : 1 ∈ a.gens ∨ a.weight 1 < 2) : lower a = 0 :=
  if_neg fun hh => h.elim hh.1 (not_lt.2 hh.2)

/-- The lowered element of an element with a turn and without the generator. -/
theorem exists_lower (h1 : 1 ∈ S) (hm : 1 ≤ m) (a : PureElement m k S) (hg : 1 ∉ a.gens)
    (hw : 2 ≤ a.weight 1) :
    ∃ c : PureElement m k S, lower a = basisElem c ∧ c.left = a.left ∧ c.right = a.right ∧
      c.weight = lowerWeight a.weight ∧ c.gens = insert 1 a.gens := by
  have hclose : Close a.left.1 a.right.1 :=
    Classical.not_not.1 fun h => a.not_vanishes (Or.inl h)
  have g := abs_le.1 (hclose.abs_gap_le 1)
  let c : PureElement m k S :=
    { left := a.left
      right := a.right
      weight := lowerWeight a.weight
      gens := insert 1 a.gens
      min_le := fun t => by
        by_cases ht : t = 1
        · subst ht
          have hp := a.parity 1
          rw [Int.even_iff] at hp
          simp only [lowerWeight, if_true]
          rw [abs_le]
          omega
        · simp only [lowerWeight, if_neg ht]; exact a.min_le t
      parity := fun t => by
        have hp := a.parity t
        rw [Int.even_iff] at hp ⊢
        by_cases ht : t = 1
        · subst ht; simp only [lowerWeight, if_true]; omega
        · simpa [lowerWeight, ht] using hp
      support := fun t ht => by
        simp only [lowerWeight, if_neg (show t ≠ 1 by omega)]; exact a.support t ht
      gens_subset := Finset.insert_subset (by simp [h1, hm]) a.gens_subset
      not_vanishes := fun hv => a.not_vanishes (hv.imp_right
        fun ⟨i, j, h1, h2, h3, h4, h5⟩ => ⟨i, j, h1, h2, h3, h4, fun t t1 t2 => by
          obtain ⟨e, w⟩ := h5 t t1 t2
          refine ⟨e, ?_⟩
          simp only [lowerWeight] at w
          split_ifs at w <;> omega⟩) }
  refine ⟨c, ?_, rfl, rfl, rfl, rfl⟩
  rw [lower, lowered, if_pos ⟨hg, hw⟩,
    PureElement.ofData_eq (p := c) rfl rfl rfl rfl]
  rfl

/-- A term of a lowered element. -/
theorem coeff_lowered {x y : IdemState m k} {W : ℕ → ℕ} {J : Finset ℕ} {c : PureElement m k S}
    (h : coeff (lowered x y W J) c ≠ 0) :
    1 ∉ J ∧ 2 ≤ W 1 ∧ c.left = x ∧ c.right = y ∧ c.weight = lowerWeight W ∧
      c.gens = insert 1 J := by
  unfold lowered at h
  split_ifs at h with hc
  · exact ⟨hc.1, hc.2, PureElement.data_of_ofData (eq_some_of_coeff_ne_zero h)⟩
  · exact absurd rfl h

/-- Data that vanish, and not with a full turn less at the first point, have exactly a full turn
there, between states without the interval `0`. -/
theorem full_turn_of_vanishes {x y : IdemState m k} {W : ℕ → ℕ}
    (hp : Even ((W 1 : ℤ) - (countFrom x.1 1 - countFrom y.1 1)))
    (hv : Vanishes m x.1 y.1 W) (hn : ¬ Vanishes m x.1 y.1 (lowerWeight W)) :
    W 1 = 2 ∧ 0 ∉ x.1 ∧ 0 ∉ y.1 := by
  rcases hv with hv | ⟨i, j, hij, hjm, hi, hj, hW⟩
  · exact absurd (Or.inl hv) hn
  obtain ⟨t, t1, t2, ht⟩ : ∃ t, i < t ∧ t ≤ j ∧ lowerWeight W t < 2 := by
    by_contra hh
    push Not at hh
    exact hn (Or.inr ⟨i, j, hij, hjm, hi, hj, fun t t1 t2 => ⟨(hW t t1 t2).1, hh t t1 t2⟩⟩)
  obtain ⟨e, w⟩ := hW t t1 t2
  obtain rfl : t = 1 := by
    by_contra h
    simp [lowerWeight, h] at ht
    omega
  obtain rfl : i = 0 := by omega
  simp [lowerWeight] at ht
  rw [Int.even_iff] at hp
  refine ⟨by omega, ?_⟩
  have hx := countFrom_eq_succ_add_ind x.1 0
  have hy := countFrom_eq_succ_add_ind y.1 0
  rw [countFrom_zero, x.card] at hx
  rw [countFrom_zero, y.card] at hy
  simp only [Nat.reduceAdd, ind] at hx hy
  rw [Finset.mem_inter] at hi
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos h] at hx
    split_ifs at hy with h'
    · exact hi ⟨h, h'⟩
    · omega
  · rw [if_pos h] at hy
    split_ifs at hx with h'
    · exact hi ⟨h', h⟩
    · omega

/-- The differential of a lowered element. -/
theorem differential_lower (h1 : 1 ∈ S) (hm : 1 ≤ m) (a : PureElement m k S) (hg : 1 ∉ a.gens)
    (hw : 2 ≤ a.weight 1) :
    differential (lower a) = basisElem a +
      ∑ j ∈ a.gens, lowered a.left a.right (SlicePure.raise j a.weight) (a.gens.erase j) := by
  obtain ⟨c, hc, e1, e2, e3, e4⟩ := exists_lower h1 hm a hg hw
  rw [hc, differential_basisElem, e4, Finset.sum_insert hg]
  congr 1
  · rw [PureElement.deriv, if_pos (e4 ▸ Finset.mem_insert_self 1 a.gens), e1, e2, e3, e4,
      Finset.erase_insert hg, PureElement.ofData_eq (p := a) rfl rfl (funext fun t => ?_) rfl]
    · rfl
    · simp only [SlicePure.raise, lowerWeight]
      split_ifs with ht
      · subst ht; omega
      · rfl
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : j ≠ 1 := fun e => hg (e ▸ hj)
    rw [PureElement.deriv, if_pos (e4 ▸ Finset.mem_insert_of_mem hj), e1, e2, e3, e4,
      Finset.erase_insert_of_ne (Ne.symm hj1), lowered,
      if_pos ⟨fun h => hg (Finset.mem_of_mem_erase h), by
        simp [SlicePure.raise, Ne.symm hj1, hw]⟩]
    congr 2
    funext t
    simp only [SlicePure.raise, lowerWeight]
    split_ifs <;> omega

/-- An element times a lowered one. -/
theorem basisElem_mul_lower (h1 : 1 ∈ S) (hm : 1 ≤ m) (a b : PureElement m k S)
    (hg : 1 ∉ b.gens) (hw : 2 ≤ b.weight 1) : basisElem a * lower b = lowerPair a b := by
  obtain ⟨c, hc, e1, e2, e3, e4⟩ := exists_lower h1 hm b hg hw
  rw [hc, mul_def, mulHom_basisElem, PureElement.mul, lowerPair, e1, e2, e3, e4]
  by_cases hd : a.right = b.left ∧ Disjoint a.gens b.gens ∧ 1 ∉ a.gens
  · rw [if_pos ⟨hd.1, Finset.disjoint_insert_right.2 ⟨hd.2.2, hd.2.1⟩⟩, if_pos ⟨hd.1, hd.2.1⟩,
      lowered, if_pos ⟨by simp [hd.2.2, hg], by omega⟩, Finset.union_insert]
    congr 2
    funext t
    simp only [lowerWeight]
    split_ifs with ht
    · subst ht; omega
    · rfl
  · rw [if_neg fun h => hd ⟨h.1, (Finset.disjoint_insert_right.1 h.2).2,
      (Finset.disjoint_insert_right.1 h.2).1⟩]
    split_ifs with h
    · rw [lowered, if_neg fun h' => hd ⟨h.1, h.2, fun ha => h'.1 (Finset.mem_union_left _ ha)⟩]
      rfl
    · rfl

/-- A lowered element times an element. -/
theorem lower_mul_basisElem (h1 : 1 ∈ S) (hm : 1 ≤ m) (a b : PureElement m k S)
    (hg : 1 ∉ a.gens) (hw : 2 ≤ a.weight 1) : lower a * basisElem b = lowerPair a b := by
  obtain ⟨c, hc, e1, e2, e3, e4⟩ := exists_lower h1 hm a hg hw
  rw [hc, mul_def, mulHom_basisElem, PureElement.mul, lowerPair, e1, e2, e3, e4]
  by_cases hd : a.right = b.left ∧ Disjoint a.gens b.gens ∧ 1 ∉ b.gens
  · rw [if_pos ⟨hd.1, Finset.disjoint_insert_left.2 ⟨hd.2.2, hd.2.1⟩⟩, if_pos ⟨hd.1, hd.2.1⟩,
      lowered, if_pos ⟨by simp [hd.2.2, hg], by omega⟩, Finset.insert_union]
    congr 2
    funext t
    simp only [lowerWeight]
    split_ifs with ht
    · subst ht; omega
    · rfl
  · rw [if_neg fun h => hd ⟨h.1, (Finset.disjoint_insert_left.1 h.2).2,
      (Finset.disjoint_insert_left.1 h.2).1⟩]
    split_ifs with h
    · rw [lowered, if_neg fun h' => hd ⟨h.1, h.2, fun hb => h'.1 (Finset.mem_union_right _ hb)⟩]
      rfl
    · rfl

/-- Two lowered elements multiply to zero. -/
theorem lower_mul_lower (h1 : 1 ∈ S) (hm : 1 ≤ m) (a b : PureElement m k S) :
    lower a * lower b = 0 := by
  by_cases ha : 1 ∉ a.gens ∧ 2 ≤ a.weight 1
  swap
  · rw [show lower a = 0 from if_neg ha, zero_mul]
  by_cases hb : 1 ∉ b.gens ∧ 2 ≤ b.weight 1
  swap
  · rw [show lower b = 0 from if_neg hb, mul_zero]
  obtain ⟨c, hc, -, -, -, e⟩ := exists_lower h1 hm a ha.1 ha.2
  obtain ⟨d, hd, -, -, -, e'⟩ := exists_lower h1 hm b hb.1 hb.2
  rw [hc, hd, mul_def, mulHom_basisElem, PureElement.mul, if_neg fun h =>
    Finset.disjoint_left.1 h.2 (e ▸ Finset.mem_insert_self _ _)
      (e' ▸ Finset.mem_insert_self _ _)]
  rfl

/-- The lowered element of a product. -/
theorem lower_of_mul {a b c : PureElement m k S} (h : PureElement.mul a b = some c) :
    lower c = lowerPair a b := by
  obtain ⟨e, hd, e1, e2, e3, e4⟩ := PureElement.of_mul_eq_some h
  rw [lowerPair, if_pos ⟨e, hd⟩, lower, e1, e2, e3, e4]

end BorderedKnot
