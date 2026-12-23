/-
A simple edge and, above it, a simple Y-tree in `ℝ × ℂ`, for one set of vertical half-lines.
-/
import Canon.Lemmas.Clasper.StackedTrees

/-!
# A simple edge under a simple Y-tree

The set `Clasper.brokenLines` consists, below the height `3/2`, of the two vertical lines through
the centres of the disk-leaves of the edge between two disk-leaves, and, from the height `3/2`
on, of the three vertical lines through the centres of the disk-leaves of the Y-tree.  So the
edge is a simple tree clasper for this set, and so is the translate of the Y-tree by `3` upwards:
two simple tree claspers of degrees `1` and `2` for the same set, which are apart.

## Main definitions and results

* `Clasper.brokenLines`
* `Clasper.TreeClasper.brokenEdge`, `Clasper.TreeClasper.isSimple_brokenEdge`
* `Clasper.TreeClasper.brokenY`, `Clasper.TreeClasper.isSimple_brokenY`
* `Clasper.TreeClasper.apart_brokenEdge_raise_brokenY`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- Two vertical lines below the height `3/2`, through the points `0` and `26/5` of the plane,
and three vertical lines from that height on, through the points `26/5` in the directions of the
three slots. -/
def brokenLines : Set (ℝ × ℂ) :=
  {p | (p.1 < 3 / 2 ∧ (p.2 = 0 ∨ p.2 = 26 / 5)) ∨
    (3 / 2 ≤ p.1 ∧ ∃ d : Fin 3, p.2 = 26 / 5 * slotDir d)}

/-- Over the chart domain of a disk-leaf no point of the plane is the point `26/5`. -/
theorem snd_ne_of_mem_diskLeafDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) : p.2 ≠ 26 / 5 := by
  intro h
  rcases hp with ⟨-, h2⟩ | ⟨-, -, h3, -⟩
  · rw [h] at h2
    norm_num at h2
  · rw [h] at h3
    norm_num at h3

/-- In the chart of the first disk-leaf of the edge, the set `brokenLines` is the vertical
segment over the centre. -/
theorem mem_brokenLines_iff {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) : p ∈ brokenLines ↔ p.2 = 0 := by
  have h1 := abs_lt.1 (abs_fst_lt_one_of_mem_diskLeafDomain hp)
  constructor
  · rintro (⟨-, h | h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h (snd_ne_of_mem_diskLeafDomain hp)
    · linarith [h1.2]
  · exact fun h => Or.inl ⟨by linarith [h1.2], Or.inl h⟩

/-- In the chart of the second disk-leaf of the edge, the set `brokenLines` is the vertical
segment over the centre. -/
theorem stdFlip_mem_brokenLines_iff {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    stdFlip false p ∈ brokenLines ↔ p.2 = 0 := by
  have h1 := abs_lt.1 (abs_fst_lt_one_of_mem_diskLeafDomain hp)
  rw [stdFlip_false]
  constructor
  · rintro (⟨-, h | h⟩ | ⟨h, -⟩)
    · exact absurd (sub_eq_zero.1 h).symm (snd_ne_of_mem_diskLeafDomain hp)
    · exact sub_eq_self.1 h
    · exact absurd h (not_le.2 (by linarith [h1.2]))
  · intro h
    exact Or.inl ⟨by linarith [h1.2], Or.inr (by rw [h, sub_zero])⟩

/-- The directions of two different slots are at least at the distance `1` from each other. -/
theorem one_le_norm_slotDir_sub {d e : Fin 3} (h : d ≠ e) : 1 ≤ ‖slotDir d - slotDir e‖ := by
  have h3 : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.2 (by norm_num)
  have key : 1 ≤ |(slotDir d - slotDir e).re| ∨ 1 ≤ |(slotDir d - slotDir e).im| := by
    fin_cases d <;> fin_cases e <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, slotDir_zero, slotDir_one_eq,
        slotDir_two_eq, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        ne_eq, not_true_eq_false] at h ⊢
    · left; norm_num
    · left; norm_num
    · left; norm_num
    · right
      rw [abs_of_nonneg (by linarith)]
      linarith
    · left; norm_num
    · right
      rw [abs_of_nonpos (by linarith)]
      linarith
  rcases key with h1 | h1
  · exact h1.trans (Complex.abs_re_le_norm _)
  · exact h1.trans (Complex.abs_im_le_norm _)

/-- Below the height `1` in absolute value, a point belongs to the translate downwards of the set
`brokenLines` exactly when it lies over one of the three points `26/5` in the directions of the
slots. -/
theorem raiseMap_mem_brokenLines_iff {p : ℝ × ℂ} (hp : |p.1| < 1) :
    raiseMap p ∈ brokenLines ↔ ∃ d : Fin 3, p.2 = 26 / 5 * slotDir d := by
  have h1 := abs_lt.1 hp
  have h2 : (raiseMap p).1 = p.1 + 3 := rfl
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · linarith [h1.1]
    · exact h
  · exact fun h => Or.inr ⟨by linarith [h1.1], h⟩

/-- The translate downwards of the set `brokenLines` misses the chart of the node of the
Y-tree. -/
theorem raiseMap_notMem_brokenLines :
    ∀ p ∈ nodeDomain, p ∉ {x | raiseMap x ∈ brokenLines} := by
  intro p hp h
  have hc : p ∈ chartDomain (Sum.inr (Sum.inr (0 : Fin 1)) : Fin 0 ⊕ Fin 0 ⊕ Fin 1) := hp
  obtain ⟨d, hd⟩ := (raiseMap_mem_brokenLines_iff (abs_fst_lt_one_of_mem_chartDomain _ hc)).1 h
  have hn := norm_lt_of_mem_chartDomain _ hc
  rw [hd, norm_mul, norm_slotDir, mul_one] at hn
  norm_num at hn

/-- In the chart of each disk-leaf of the Y-tree, the translate downwards of the set
`brokenLines` is the vertical segment over the centre. -/
theorem slotRot_stdFlip_mem_brokenLines_iff (d : Fin 3) {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    slotRot d (stdFlip false p) ∈ {x | raiseMap x ∈ brokenLines} ↔ p.2 = 0 := by
  have hc : p ∈ chartDomain (Sum.inr (Sum.inl (0 : Fin 1)) : Fin 0 ⊕ Fin 1 ⊕ Fin 0) := hp
  have h1 : |(slotRot d (stdFlip false p)).1| < 1 := by
    rw [stdFlip_false]
    exact (abs_fst_lt_one_of_mem_diskLeafDomain hp : |p.1| < 1)
  have h2 : (slotRot d (stdFlip false p)).2 = slotDir d * (26 / 5 - p.2) := by
    rw [stdFlip_false]
    rfl
  have hd0 : slotDir d ≠ 0 := fun h => by
    have := norm_slotDir d
    rw [h, norm_zero] at this
    exact zero_ne_one this
  show raiseMap (slotRot d (stdFlip false p)) ∈ brokenLines ↔ p.2 = 0
  rw [raiseMap_mem_brokenLines_iff h1, h2]
  constructor
  · rintro ⟨e, he⟩
    by_cases hde : d = e
    · subst hde
      rw [mul_comm (26 / 5 : ℂ)] at he
      exact sub_eq_self.1 (mul_left_cancel₀ hd0 he)
    · exfalso
      have h3 : slotDir d * p.2 = 26 / 5 * (slotDir d - slotDir e) := by
        linear_combination -he
      have h4 := congrArg norm h3
      rw [norm_mul, norm_slotDir, one_mul, norm_mul] at h4
      have h5 := norm_lt_of_mem_chartDomain _ hc
      have h6 := one_le_norm_slotDir_sub hde
      have h7 : ‖(26 / 5 : ℂ)‖ = 26 / 5 := by norm_num
      rw [h4, h7] at h5
      nlinarith
  · intro h
    exact ⟨d, by rw [h]; ring⟩

/-- In the charts of the two disk-leaves of the edge, the set `brokenLines` is a vertical
segment. -/
theorem exChart_mem_brokenLines (d : Fin 2) : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ brokenLines ↔ p.2 ∈ F :=
  exChart_mem_iff_of_segments (fun _ hp => mem_brokenLines_iff hp)
    (fun _ hp => stdFlip_mem_brokenLines_iff hp) d

/-- In the charts of the three disk-leaves of the Y-tree, the translate downwards of the set
`brokenLines` is a vertical segment. -/
theorem slotRot_stdFlip_mem_brokenLines (d : Fin 3) :
    ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ ∀ p ∈ diskLeafDomain,
      slotRot d (stdFlip false p) ∈ {x | raiseMap x ∈ brokenLines} ↔ p.2 ∈ F :=
  ⟨{0}, by simp, fun p hp => by
    rw [Finset.mem_singleton]
    exact slotRot_stdFlip_mem_brokenLines_iff d hp⟩

namespace TreeClasper

/-- The edge between two disk-leaves, as a tree clasper for the set `brokenLines`. -/
def brokenEdge : TreeClasper stdOr brokenLines :=
  ⟨edgeTree brokenLines exChart_mem_brokenLines, isTree_edgeTree _ _⟩

/-- The edge between two disk-leaves is a simple tree clasper for the set `brokenLines`. -/
theorem isSimple_brokenEdge : brokenEdge.IsSimple :=
  ⟨⟨Nat.two_pos, rfl⟩, isSimple_edgeTree (fun _ hp => mem_brokenLines_iff hp)
    fun _ hp => stdFlip_mem_brokenLines_iff hp⟩

/-- The Y-tree, as a tree clasper for the translate downwards of the set `brokenLines`. -/
def brokenY : TreeClasper stdOr {x | raiseMap x ∈ brokenLines} :=
  ⟨yTree _ raiseMap_notMem_brokenLines slotRot_stdFlip_mem_brokenLines,
    isTree_yTree_of_starConvex⟩

/-- The Y-tree is a simple tree clasper for the translate downwards of the set `brokenLines`. -/
theorem isSimple_brokenY : brokenY.IsSimple :=
  ⟨⟨Nat.succ_pos 2, rfl⟩, fun d =>
    ⟨_, yTree_diskLeaf_inter (hn := raiseMap_notMem_brokenLines)
      (hd := slotRot_stdFlip_mem_brokenLines) d
      fun _ hp => slotRot_stdFlip_mem_brokenLines_iff d hp⟩⟩

/-- The edge between two disk-leaves, for the set `brokenLines`, is apart from the translate of
the Y-tree, which is a tree clasper for the same set. -/
theorem apart_brokenEdge_raise_brokenY :
    brokenEdge.toGraphClasper.Apart (brokenY.raise fun _ => Iff.rfl).toGraphClasper :=
  apart_raise _ (isSurgeryTube_edgeTree brokenLines exChart_mem_brokenLines)
    (isSurgeryTube_yTree (hn := raiseMap_notMem_brokenLines)
      (hd := slotRot_stdFlip_mem_brokenLines))
    (fun _ => abs_fst_lt_one_of_mem_edgeTree_nhd) fun p hp => by
      rcases hp with hp | hp
      · exact abs_fst_lt_one_of_mem_chartDomain (Sum.inr (Sum.inr (0 : Fin 1)) :
          Fin 0 ⊕ Fin 0 ⊕ Fin 1) hp
      · obtain ⟨d, q, hq, rfl⟩ := mem_iUnion.1 hp
        show |(slotRot d (stdFlip false q)).1| < 1
        rw [stdFlip_false]
        exact (abs_fst_lt_one_of_mem_diskLeafDomain hq : |q.1| < 1)

end TreeClasper

end Clasper
