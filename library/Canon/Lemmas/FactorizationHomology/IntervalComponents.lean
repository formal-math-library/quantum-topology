/-
Connected components of the disc-like open subsets of an interval.
-/
import Canon.Lemmas.FactorizationHomology.IntervalCoCartesian
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Connected components of disc-like open subsets of an interval

Two points of a set of real numbers lie in the same connected component of the set exactly
when the closed interval between them is contained in the set.  A connected set of real
numbers that is contained in a union of pairwise disjoint relatively open subsets of `J` lies
in one of them; so the connected components of a disjoint union of disc-like open subsets of
`J` are the connected components of its members.

## Main results

* `FactorizationHomology.IntervalOp.connectedComponents_mk_eq_mk_iff`: the criterion for two
  points to lie in the same connected component.
* `FactorizationHomology.IntervalOp.subset_of_isPreconnected_of_subset_iUnion`: a connected
  subset of a disjoint union of relatively open subsets lies in one of them.
* `FactorizationHomology.IntervalOp.Fam.subset_mem_of_isPreconnected`: the same for the union
  of the members of a family of disc-like open subsets along a map of index sets.
* `FactorizationHomology.IntervalOp.isDiscLike_Ico_union_Ioo_union_Ioc`,
  `FactorizationHomology.IntervalOp.IsDiscLike.exists_Ico_subset`,
  `FactorizationHomology.IntervalOp.IsDiscLike.exists_Ioc_subset`,
  `FactorizationHomology.IntervalOp.IsDiscLike.exists_Ioo_subset`: the disc-like open subsets
  of `[-1, 1]` with three components, and the intervals that a disc-like open subset contains
  around its points.
-/

open Set

namespace FactorizationHomology

namespace IntervalOp

variable {J : Set ℝ}

/-- Two points of a set `U` of real numbers lie in the same connected component of `U`
exactly when the closed interval between them is contained in `U`. -/
theorem connectedComponents_mk_eq_mk_iff {U : Set ℝ} (x y : U) :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔ uIcc (x : ℝ) y ⊆ U := by
  rw [ConnectedComponents.coe_eq_coe']
  constructor
  · intro h
    have hc : IsPreconnected ((fun z : U => (z : ℝ)) '' connectedComponent y) :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    refine (hc.ordConnected.uIcc_subset ⟨x, h, rfl⟩ ⟨y, mem_connectedComponent, rfl⟩).trans ?_
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  · intro h
    have hc : IsPreconnected ((fun z : U => (z : ℝ)) ⁻¹' uIcc (x : ℝ) y) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 h]
      exact isPreconnected_uIcc
    exact hc.subset_connectedComponent (x := y) right_mem_uIcc left_mem_uIcc

/-- A connected set of real numbers that is contained in the union of a finite family of
pairwise disjoint relatively open subsets of `J` is contained in the member of the family
that contains one of its points. -/
theorem subset_of_isPreconnected_of_subset_iUnion {k : ℕ} {W : Fin k → Set ℝ}
    (hW : ∀ i, ∃ O : Set ℝ, IsOpen O ∧ W i = O ∩ J) (hd : Pairwise (Function.onFun Disjoint W))
    {S : Set ℝ} (hS : IsPreconnected S) (hSW : S ⊆ ⋃ i, W i) {i : Fin k} {x : ℝ} (hx : x ∈ S)
    (hxi : x ∈ W i) : S ⊆ W i := by
  choose O hO hWO using hW
  have hJ : ∀ z ∈ S, z ∈ J := fun z hz => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hSW hz)
    exact (hWO l ▸ hl : z ∈ O l ∩ J).2
  have hmem : ∀ l, ∀ z ∈ S, z ∈ O l → z ∈ W l := fun l z hz hzl => by
    rw [hWO l]
    exact ⟨hzl, hJ z hz⟩
  have hcov : S ⊆ O i ∪ ⋃ l, ⋃ (_ : l ≠ i), O l := by
    intro z hz
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hSW hz)
    by_cases hli : l = i
    · subst hli
      exact Or.inl (hWO l ▸ hl : z ∈ O l ∩ J).1
    · exact Or.inr (mem_iUnion₂.2 ⟨l, hli, (hWO l ▸ hl : z ∈ O l ∩ J).1⟩)
  have hdis : S ∩ (O i ∩ ⋃ l, ⋃ (_ : l ≠ i), O l) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro z ⟨hz, hzi, hzl⟩
    obtain ⟨l, hli, hzl'⟩ := mem_iUnion₂.1 hzl
    exact Set.disjoint_left.1 (hd hli) (hmem l z hz hzl') (hmem i z hz hzi)
  rcases isPreconnected_iff_subset_of_disjoint.1 hS (O i) (⋃ l, ⋃ (_ : l ≠ i), O l) (hO i)
    (isOpen_iUnion fun l => isOpen_iUnion fun _ => hO l) hcov hdis with h | h
  · exact fun z hz => hmem i z hz (h hz)
  · obtain ⟨l, hli, hxl⟩ := mem_iUnion₂.1 (h hx)
    exact absurd hxi (Set.disjoint_left.1 (hd hli) (hmem l x hx hxl))

/-- For `-1 < a ≤ c < d ≤ b < 1` the set `[-1, a) ∪ (c, d) ∪ (b, 1]` is a disc-like open
subset of `[-1, 1]` with three components. -/
theorem isDiscLike_Ico_union_Ioo_union_Ioc {a c d b : ℝ} (ha : -1 < a) (hac : a ≤ c)
    (hcd : c < d) (hdb : d ≤ b) (hb : b < 1) :
    IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1) a ∪ Ioo c d ∪ Ioc b 1) := by
  refine ⟨3, ![Ico (-1) a, Ioo c d, Ioc b 1], fun i => ?_, fun i j hij => ?_, ?_⟩
  · fin_cases i
    · exact isBasic_Icc_iff.2 (Or.inl ⟨a, ha, by linarith, rfl⟩)
    · exact isBasic_Icc_iff.2 (Or.inr (Or.inl ⟨c, d, by linarith, hcd, by linarith, rfl⟩))
    · exact isBasic_Icc_iff.2 (Or.inr (Or.inr ⟨b, by linarith, hb, rfl⟩))
  · have h01 : Disjoint (Ico (-1 : ℝ) a) (Ioo c d) :=
      Set.disjoint_left.2 fun x hx hx' => absurd (hx.2.trans_le hac) (not_lt.2 hx'.1.le)
    have h02 : Disjoint (Ico (-1 : ℝ) a) (Ioc b 1) :=
      Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_lt.2 (by linarith [hx'.1]))
    have h12 : Disjoint (Ioo c d) (Ioc b 1) :=
      Set.disjoint_left.2 fun x hx hx' => absurd (hx.2.trans_le hdb) (not_lt.2 hx'.1.le)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h02
    · exact h01.symm
    · exact absurd rfl hij
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact absurd rfl hij
  · ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi

/-- A disc-like open subset of `[-1, 1]` that contains the end point `-1` contains an interval
`[-1, a)` with `-1 < a ≤ 0`. -/
theorem IsDiscLike.exists_Ico_subset {U : Set ℝ} (h : IsDiscLike (Icc (-1 : ℝ) 1) U)
    (h1 : (-1 : ℝ) ∈ U) : ∃ a, -1 < a ∧ a ≤ 0 ∧ Ico (-1) a ⊆ U := by
  obtain ⟨O, hO, rfl⟩ := h.exists_isOpen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO (-1) h1.1
  have h2 := min_le_left ε 1
  have h3 := min_le_right ε 1
  have h4 : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨-1 + min ε 1, by linarith, by linarith, fun y hy => ⟨hball ?_, hy.1, ?_⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  · linarith [hy.2]

/-- A disc-like open subset of `[-1, 1]` that contains the end point `1` contains an interval
`(b, 1]` with `0 ≤ b < 1`. -/
theorem IsDiscLike.exists_Ioc_subset {U : Set ℝ} (h : IsDiscLike (Icc (-1 : ℝ) 1) U)
    (h1 : (1 : ℝ) ∈ U) : ∃ b, 0 ≤ b ∧ b < 1 ∧ Ioc b 1 ⊆ U := by
  obtain ⟨O, hO, rfl⟩ := h.exists_isOpen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO 1 h1.1
  have h2 := min_le_left ε 1
  have h3 := min_le_right ε 1
  have h4 : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨1 - min ε 1, by linarith, by linarith, fun y hy => ⟨hball ?_, ?_, hy.2⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  · linarith [hy.1]

/-- A disc-like open subset of `[-1, 1]` contains, around each of its points other than the
end points, an open interval that stays away from the end points. -/
theorem IsDiscLike.exists_Ioo_subset {U : Set ℝ} (h : IsDiscLike (Icc (-1 : ℝ) 1) U) {x : ℝ}
    (hx : x ∈ U) (hx1 : -1 < x) (hx2 : x < 1) :
    ∃ ε, 0 < ε ∧ -1 < x - ε ∧ x + ε < 1 ∧ Ioo (x - ε) (x + ε) ⊆ U := by
  obtain ⟨O, hO, rfl⟩ := h.exists_isOpen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hx.1
  have h2 := min_le_left ε (min ((x + 1) / 2) ((1 - x) / 2))
  have h3 := (min_le_right ε (min ((x + 1) / 2) ((1 - x) / 2))).trans (min_le_left _ _)
  have h4 := (min_le_right ε (min ((x + 1) / 2) ((1 - x) / 2))).trans (min_le_right _ _)
  have h5 : 0 < min ε (min ((x + 1) / 2) ((1 - x) / 2)) :=
    lt_min hε (lt_min (by linarith) (by linarith))
  refine ⟨min ε (min ((x + 1) / 2) ((1 - x) / 2)), h5, by linarith, by linarith,
    fun y hy => ⟨hball ?_, ?_, ?_⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  · linarith [hy.1]
  · linarith [hy.2]

namespace Fam

universe u

/-- A connected set of real numbers that is contained in the union of the members of a family
of disc-like open subsets sent to one point by a map of index sets, under which these members
are pairwise disjoint, is contained in the member that contains one of its points. -/
theorem subset_mem_of_isPreconnected (X : Fam.{u} J) {l : ℕ} (α : Fin X.card → Option (Fin l))
    (hα : ∀ i i' j, α i = some j → α i' = some j → i ≠ i' → Disjoint (X.mem i) (X.mem i'))
    {i : Fin X.card} {j : Fin l} (hi : α i = some j) {S : Set ℝ} (hS : IsPreconnected S)
    (hSj : S ⊆ pushMem X α j) {x : ℝ} (hx : x ∈ S) (hxi : x ∈ X.mem i) : S ⊆ X.mem i := by
  rw [pushMem_eq_iUnion_ite] at hSj
  have key := subset_of_isPreconnected_of_subset_iUnion (J := J)
    (W := fun i => if α i = some j then X.mem i else ∅) (fun i' => ?_) (fun i' i'' hne => ?_)
    hS hSj (i := i) hx (by rwa [if_pos hi])
  · rwa [if_pos hi] at key
  · by_cases h : α i' = some j
    · rw [if_pos h]
      exact (X.down.2 i').2.exists_isOpen
    · rw [if_neg h]
      exact ⟨∅, isOpen_empty, (empty_inter J).symm⟩
  · change Disjoint (if α i' = some j then X.mem i' else ∅)
      (if α i'' = some j then X.mem i'' else ∅)
    by_cases h : α i' = some j
    · by_cases h' : α i'' = some j
      · rw [if_pos h, if_pos h']
        exact hα i' i'' j h h' hne
      · rw [if_neg h']
        exact disjoint_bot_right
    · rw [if_neg h]
      exact disjoint_bot_left

end Fam

end IntervalOp

end FactorizationHomology
