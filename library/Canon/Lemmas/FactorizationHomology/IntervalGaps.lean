/-
The gaps between the components of a disc-like open subset of the interval from -1 to 1.
-/
import Canon.Lemmas.FactorizationHomology.IntervalComponents
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Set.Card

/-!
# The gaps of a disc-like open subset of `[-1, 1]`

A point `x` of `[-1, 1]` outside a disc-like open subset `U` that is the right end of a short
interval in `U` is the left end of a gap of `U`.  There are finitely many such points, and when
`U` contains `-1`, every point outside `U` has one of them below it with no point of
`U` in between.
-/

open Set

namespace FactorizationHomology

namespace IntervalOp

variable {U : Set ℝ}

/-- A disc-like open subset of `[-1, 1]` has only finitely many left ends of gaps: each of them
is the supremum of one of its components. -/
theorem IsDiscLike.finite_setOf_leftEnd (hU : IsDiscLike (Icc (-1 : ℝ) 1) U) :
    {x : ℝ | x ∈ Icc (-1 : ℝ) 1 ∧ x ∉ U ∧ ∃ y < x, Ioo y x ⊆ U}.Finite := by
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  refine (finite_range fun i => sSup (I i)).subset ?_
  rintro x ⟨-, hxU, y, hyx, hsub⟩
  obtain ⟨z, hz⟩ : (Ioo y x).Nonempty := nonempty_Ioo.2 hyx
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hz)
  have hin : Ioo y x ⊆ I i :=
    subset_of_isPreconnected_of_subset_iUnion (fun l => (hI l).2.2.2.1) hd
      isPreconnected_Ioo hsub hz hi
  have hle : ∀ w ∈ I i, w ≤ x := fun w hw => by
    by_contra hlt
    exact hxU (mem_iUnion.2 ⟨i, (hI i).2.2.1.out hi hw ⟨hz.2.le, (not_le.1 hlt).le⟩⟩)
  refine ⟨i, csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨z, hi⟩ hle fun w hw => ?_⟩
  obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt hw hyx)
  exact ⟨v, hin ⟨(le_max_right _ _).trans_lt hv1, hv2⟩, (le_max_left _ _).trans_lt hv1⟩

/-- If `U` contains the end `-1`, a point `x` of `[-1, 1]` outside `U` lies above the left end
of a gap of `U`, with no point of `U` in between. -/
theorem IsDiscLike.exists_leftEnd (hU : IsDiscLike (Icc (-1 : ℝ) 1) U) (h : (-1 : ℝ) ∈ U) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hxU : x ∉ U) :
    ∃ s ∈ {x : ℝ | x ∈ Icc (-1 : ℝ) 1 ∧ x ∉ U ∧ ∃ y < x, Ioo y x ⊆ U},
      s ≤ x ∧ Disjoint (Icc s x) U := by
  have hne : (U ∩ Iic x).Nonempty := ⟨-1, h, hx.1⟩
  have hba : BddAbove (U ∩ Iic x) := ⟨x, fun w hw => hw.2⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sSup (U ∩ Iic x) := ⟨_, rfl⟩
  have hsx : s ≤ x := hs ▸ csSup_le hne fun w hw => hw.2
  have hs1 : -1 ≤ s := hs ▸ le_csSup hba ⟨h, hx.1⟩
  have hub : ∀ w ∈ U, w ≤ x → w ≤ s := fun w hw hwx => hs ▸ le_csSup hba ⟨hw, hwx⟩
  have hsU : s ∉ U := fun hsU => by
    rcases eq_or_lt_of_le hsx with rfl | hlt
    · exact hxU hsU
    obtain ⟨O, hO, hUO⟩ := hU.exists_isOpen
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO s (hUO ▸ hsU : s ∈ O ∩ Icc (-1 : ℝ) 1).1
    have hd1 : 0 < min (ε / 2) (x - s) := lt_min (by linarith) (by linarith)
    have hd2 := min_le_left (ε / 2) (x - s)
    have hd3 := min_le_right (ε / 2) (x - s)
    have hwU : s + min (ε / 2) (x - s) ∈ U := by
      rw [hUO]
      exact ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
        by linarith, by linarith [hx.2]⟩
    linarith [hub _ hwU (by linarith)]
  refine ⟨s, ⟨⟨hs1, hsx.trans hx.2⟩, hsU, ?_⟩, hsx, Set.disjoint_left.2 fun w hw hwU =>
    hsU (le_antisymm (hub w hwU hw.2) hw.1 ▸ hwU)⟩
  obtain ⟨k, I, hI, -, hUI⟩ := hU
  have hs' : s ∈ ⋃ i, closure (I i ∩ Iic x) := by
    rw [← closure_iUnion_of_finite, ← iUnion_inter, ← hUI, hs]
    exact csSup_mem_closure hne hba
  obtain ⟨i, hi⟩ := mem_iUnion.1 hs'
  obtain ⟨y, hyI, hyx⟩ : (I i ∩ Iic x).Nonempty := closure_nonempty_iff.1 ⟨s, hi⟩
  have hIU : I i ⊆ U := hUI ▸ subset_iUnion I i
  have hys : y < s := lt_of_le_of_ne (hub y (hIU hyI) hyx) fun e => hsU (e ▸ hIU hyI)
  refine ⟨y, hys, fun w hw => hIU ?_⟩
  obtain ⟨v, hv, hvd⟩ := Metric.mem_closure_iff.1 hi (s - w) (sub_pos.2 hw.2)
  rw [Real.dist_eq, abs_lt] at hvd
  exact (hI i).2.2.1.out hyI hv.1 ⟨hw.1.le, by linarith⟩

end IntervalOp

end FactorizationHomology
