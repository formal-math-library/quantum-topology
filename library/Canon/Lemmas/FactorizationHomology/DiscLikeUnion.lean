/-
Unions of disc-like open subsets of the interval.
-/
import Canon.Lemmas.FactorizationHomology.ComponentsGluing

/-!
# Unions of disc-like sets

The disc-like open subsets of `[-1, 1]` are closed under disjoint unions, and the interval with
one or two inner closed intervals removed is disc-like.

## Main results

* `FactorizationHomology.IsExcisive.IsDiscLike.union_of_disjoint`: the union of two disjoint
  disc-like sets is disc-like.
* `FactorizationHomology.IsExcisive.isDiscLike_Ico_union_Ioc_of_le`: `[-1, a) ∪ (b, 1]` is
  disc-like for `-1 < a ≤ b < 1`.
* `FactorizationHomology.IsExcisive.isDiscLike_Ico_union_Ioo_union_Ioc`:
  `[-1, a) ∪ (b, c) ∪ (d, 1]` is disc-like for `-1 < a ≤ b < c ≤ d < 1`.
-/

namespace FactorizationHomology.IsExcisive

/-- The union of two disjoint disc-like sets is disc-like: the two families of basic
subintervals are put one after the other. -/
theorem IsDiscLike.union_of_disjoint {U U' : Set ℝ} (hU : IsDiscLike U) (hU' : IsDiscLike U')
    (h : Disjoint U U') : IsDiscLike (U ∪ U') := by
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  obtain ⟨k', I', hI', hd', rfl⟩ := hU'
  have hx : ∀ i j, Disjoint (I i) (I' j) := fun i j =>
    h.mono (Set.subset_iUnion I i) (Set.subset_iUnion I' j)
  refine ⟨k + k', Fin.append I I', fun i => ?_, fun i j hij => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hI i
    · rw [Fin.append_right]
      exact hI' i
  · change Disjoint (Fin.append I I' i) (Fin.append I I' j)
    revert hij
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij
      rw [Fin.append_left, Fin.append_left]
      exact hd fun e => hij (congrArg (Fin.castAdd k') e)
    · intro _
      rw [Fin.append_left, Fin.append_right]
      exact hx i j
    · intro _
      rw [Fin.append_right, Fin.append_left]
      exact (hx j i).symm
    · intro hij
      rw [Fin.append_right, Fin.append_right]
      exact hd' fun e => hij (congrArg (Fin.natAdd k) e)
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd k' i, by rw [Fin.append_left]; exact hi⟩
      · exact ⟨Fin.natAdd k j, by rw [Fin.append_right]; exact hj⟩
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact fun hi => Or.inl ⟨i, hi⟩
      · rw [Fin.append_right]
        exact fun hi => Or.inr ⟨i, hi⟩

/-- A collar `[-1, a)` of the left end point is disc-like. -/
theorem isDiscLike_Ico_of_lt {a : ℝ} (ha : -1 < a) (ha' : a ≤ 1) :
    IsDiscLike (Set.Ico (-1 : ℝ) a) :=
  isDiscLike_of_isCollarInterval (Or.inl ⟨a, ha, ha', rfl⟩)

/-- An open interval `(a, b)` inside `[-1, 1]` is disc-like. -/
theorem isDiscLike_Ioo_of_lt {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsDiscLike (Set.Ioo a b) :=
  isDiscLike_of_isCollarInterval (Or.inr (Or.inl ⟨a, b, ha, hab, hb, rfl⟩))

/-- A collar `(b, 1]` of the right end point is disc-like. -/
theorem isDiscLike_Ioc_of_lt {b : ℝ} (hb : -1 ≤ b) (hb' : b < 1) :
    IsDiscLike (Set.Ioc b (1 : ℝ)) :=
  isDiscLike_of_isCollarInterval (Or.inr (Or.inr ⟨b, hb, hb', rfl⟩))

/-- The interval with a closed inner interval `[a, b]` removed is disc-like: collars of the two
end points. -/
theorem isDiscLike_Ico_union_Ioc_of_le {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    IsDiscLike (Set.Ico (-1 : ℝ) a ∪ Set.Ioc b 1) :=
  (isDiscLike_Ico_of_lt ha (hab.trans hb.le)).union_of_disjoint
    (isDiscLike_Ioc_of_lt (ha.le.trans hab) hb)
    (Set.disjoint_left.2 fun _ hx hx' => absurd (hx.2.trans_le hab) (not_lt.2 hx'.1.le))

/-- The interval with two closed inner intervals `[a, b]` and `[c, d]` removed is disc-like:
collars of the two end points and an open interval between them. -/
theorem isDiscLike_Ico_union_Ioo_union_Ioc {a b c d : ℝ} (ha : -1 < a) (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hd : d < 1) :
    IsDiscLike (Set.Ico (-1 : ℝ) a ∪ Set.Ioo b c ∪ Set.Ioc d 1) := by
  refine ((isDiscLike_Ico_of_lt ha (by linarith)).union_of_disjoint
    (isDiscLike_Ioo_of_lt (by linarith) hbc (by linarith))
    (Set.disjoint_left.2 fun _ hx hx' => ?_)).union_of_disjoint
    (isDiscLike_Ioc_of_lt (by linarith) hd) (Set.disjoint_left.2 fun _ hx hx' => ?_)
  · linarith [hx.2, hx'.1]
  · rcases hx with hx | hx
    · linarith [hx.2, hx'.1]
    · linarith [hx.2, hx'.1]

end FactorizationHomology.IsExcisive
