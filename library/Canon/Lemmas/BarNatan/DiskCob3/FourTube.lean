/-
The surfaces of the relation `4Tu` are cobordisms.
-/
import Canon.BarNatan.Bracket.DiskCob3l
import Canon.Lemmas.BarNatan.DiskCob3.EqualOff
import Canon.Lemmas.TopManifold.InwardFrontier

/-!
# The surfaces of the relation `4Tu` are cobordisms

## Main results

* `BarNatan.DiskCob3.isCobordism_replaceInBall`: in the relation `4Tu` the surfaces in which two
  discs are replaced by a tube are cobordisms.
-/

open Set Metric Topology Filter TopManifold

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)

variable {B : Set ℂ} {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)}

theorem isClosed_blocks : IsClosed blocks :=
  (((isClosed_Icc.reProdIm isClosed_Icc).prod isClosed_Ici).union
    ((isClosed_Icc.reProdIm isClosed_Icc).prod isClosed_Iic)).union
      (((isClosed_Iic.reProdIm isClosed_univ).prod isClosed_univ).union
        ((isClosed_Ici.reProdIm isClosed_univ).prod isClosed_univ))

/-- The surface that arises from the cobordism `C` in the relation `4Tu` is a cobordism, if the
solid that joins two blocks is closed and stays away from the boundary of the ball, and if at every
point some direction points into the solid and the blocks. -/
theorem IsCobordism.replaceInBall (hC : IsCobordism S S' C) {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsOpenEmbedding e) (hball : e '' closedBall 0 4 ⊆ interior solidCylinder)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks)) {P : Set (ℂ × ℝ)}
    (hP : IsClosed P) {r : ℝ} (hr : r < 4) (hPr : P ⊆ closedBall 0 r)
    (hu : ∀ q, ∃ u, IsInwardAt (blocks ∪ P) q u) :
    IsCobordism S S' (DiskCob3.replaceInBall e (blocks ∪ P) C) := by
  have hfr : ∀ q ∉ closedBall (0 : ℂ × ℝ) r,
      (q ∈ frontier (blocks ∪ P) ↔ q ∈ frontier blocks) := fun q hq => by
    have h1 := frontier_inter_open_inter (s := blocks ∪ P)
      (isClosed_closedBall (x := (0 : ℂ × ℝ)) (ε := r)).isOpen_compl
    have h2 := frontier_inter_open_inter (s := blocks)
      (isClosed_closedBall (x := (0 : ℂ × ℝ)) (ε := r)).isOpen_compl
    rw [union_inter_distrib_right, (disjoint_compl_right_iff_subset.2 hPr).inter_eq,
      union_empty, h2] at h1
    exact (and_iff_left hq).symm.trans ((Set.ext_iff.1 h1 q).symm.trans (and_iff_left hq))
  have hmem : ∀ q ∈ closedBall (0 : ℂ × ℝ) 4,
      (e q ∈ DiskCob3.replaceInBall e (blocks ∪ P) C ↔ q ∈ frontier (blocks ∪ P)) := fun q hq => by
    rw [DiskCob3.replaceInBall, mem_union, he.injective.mem_set_image, or_iff_right]
    · exact and_iff_right hq
    · exact fun h => h.2 (mem_image_of_mem e hq)
  have hoff : ∀ p ∉ e '' closedBall (0 : ℂ × ℝ) r,
      (p ∈ DiskCob3.replaceInBall e (blocks ∪ P) C ↔ p ∈ C) := fun p hp => by
    by_cases hp' : p ∈ e '' closedBall (0 : ℂ × ℝ) 4
    · obtain ⟨q, hq, rfl⟩ := hp'
      have h := Set.ext_iff.1 hdiscs (e q)
      rw [he.injective.mem_set_image] at h
      rw [hmem q hq, hfr q fun h => hp (mem_image_of_mem e h)]
      exact (and_iff_right hq).symm.trans (h.symm.trans (and_iff_left (mem_image_of_mem e hq)))
    · rw [DiskCob3.replaceInBall, mem_union,
        or_iff_left fun h => hp' (image_mono inter_subset_left h)]
      exact and_iff_left hp'
  have hsub : closedBall (0 : ℂ × ℝ) r ⊆ closedBall 0 4 := closedBall_subset_closedBall hr.le
  refine hC.of_eq_off ((isCompact_closedBall _ _).image he.continuous)
    ((image_mono hsub).trans hball) hoff ?_ ?_
  · have : DiskCob3.replaceInBall e (blocks ∪ P) C =
        C ∩ (e '' ball 0 4)ᶜ ∪ e '' (closedBall 0 4 ∩ frontier (blocks ∪ P)) := by
      refine Subset.antisymm (union_subset_union_left _ fun p hp =>
        ⟨hp.1, fun h => hp.2 (image_mono ball_subset_closedBall h)⟩) ?_
      rintro p (hp | hp)
      · exact (hoff p fun h => hp.2 (image_mono (closedBall_subset_ball hr) h)).2 hp.1
      · exact Or.inr hp
    rw [this]
    exact (hC.isCompact.isClosed.inter (he.isOpenMap _ isOpen_ball).isClosed_compl).union
      (((isCompact_closedBall _ _).inter_right isClosed_frontier).image he.continuous).isClosed
  · rintro _ hp ⟨q, hq, rfl⟩
    obtain ⟨u, hu⟩ := hu q
    have := hu.hasFlatChartAt_frontier (k := 2) (by simp) (isClosed_blocks.union hP)
      ((hmem q (hsub hq)).1 hp)
    refine HasFlatChartAt.of_isOpenEmbedding he (this.of_inter_eq isOpen_ball
      (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hq).trans_lt hr)) ?_)
    ext q
    exact and_congr_left fun hq => (hmem q (ball_subset_closedBall hq)).symm

theorem isInwardAt_blocks {q : ℂ × ℝ} {x y t : ℝ} (h1 : q.1.re = 1 → x < 0)
    (h1' : q.1.re = -1 → 0 < x) (h2 : q.1.re = 2 → 0 < x) (h2' : q.1.re = -2 → x < 0)
    (h3 : q.1.im = 1 → y < 0) (h3' : q.1.im = -1 → 0 < y) (h4 : q.2 = 2 → 0 < t)
    (h4' : q.2 = -2 → t < 0) : IsInwardAt blocks q (⟨x, y⟩, t) :=
  ((((isInwardAt_Icc h1' h1).reProdIm (isInwardAt_Icc h3' h3)).prod (isInwardAt_Ici h4)).union
    (((isInwardAt_Icc h1' h1).reProdIm (isInwardAt_Icc h3' h3)).prod (isInwardAt_Iic h4'))).union
      ((((isInwardAt_Iic h2').reProdIm (isInwardAt_univ _ _)).prod (isInwardAt_univ _ _)).union
        (((isInwardAt_Ici h2).reProdIm (isInwardAt_univ _ _)).prod (isInwardAt_univ _ _)))

/-- A direction for a number: downwards at `1`, at `-2`, at `3` and at `c`, upwards elsewhere. -/
noncomputable def direction (c x : ℝ) : ℝ := if x = 1 ∨ x = -2 ∨ x = 3 ∨ x = c then -1 else 1

/-- A box that fits to the blocks has with them an inward direction at every point. -/
theorem exists_isInwardAt_box {a b a' b' c d : ℝ} (k l : ℝ) (hk : k = 0 ∨ k = 1)
    (hl : l = 1 ∨ l = 2) (ha : direction k a = 1) (hb : direction k b = -1)
    (ha' : direction l a' = 1) (hb' : direction l b' = -1) (hc : direction 1 c = 1)
    (hd : direction 1 d = -1) (q : ℂ × ℝ) :
    ∃ u, IsInwardAt (blocks ∪ (Icc a b ×ℂ Icc a' b') ×ˢ Icc c d) q u := by
  refine ⟨(⟨direction k q.1.re, direction l q.1.im⟩, direction 1 q.2),
    (isInwardAt_blocks ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).union
      (((isInwardAt_Icc ?_ ?_).reProdIm (isInwardAt_Icc ?_ ?_)).prod (isInwardAt_Icc ?_ ?_))⟩
  all_goals
    intro h
    rw [h]
    first
      | exact one_pos.trans_eq ha.symm
      | exact hb.trans_lt neg_one_lt_zero
      | exact one_pos.trans_eq ha'.symm
      | exact hb'.trans_lt neg_one_lt_zero
      | exact one_pos.trans_eq hc.symm
      | exact hd.trans_lt neg_one_lt_zero
      | rcases hk with rfl | rfl <;> norm_num [direction]; done
      | rcases hl with rfl | rfl <;> norm_num [direction]

/-- In the relation `4Tu` the surface in which two discs are replaced by a tube is a cobordism. -/
theorem isCobordism_replaceInBall (hC : IsCobordism S S' C) {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsOpenEmbedding e) (hball : e '' closedBall 0 4 ⊆ interior solidCylinder)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks)) {P : Set (ℂ × ℝ)}
    (hP : P = box₁₂ ∨ P = box₃₄ ∨ P = box₁₃ ∨ P = box₂₄) :
    IsCobordism S S' (DiskCob3.replaceInBall e (blocks ∪ P) C) := by
  have key : ∀ {a b a' b' c d : ℝ}, -3 ≤ a → b ≤ 3 → -2 ≤ a' → b' ≤ 2 → -3 ≤ c → d ≤ 3 →
      ∀ k l, k = 0 ∨ k = 1 → l = 1 ∨ l = 2 → direction k a = 1 → direction k b = -1 →
        direction l a' = 1 → direction l b' = -1 → direction 1 c = 1 → direction 1 d = -1 →
          IsCobordism S S' (DiskCob3.replaceInBall e
            (blocks ∪ (Icc a b ×ℂ Icc a' b') ×ˢ Icc c d) C) := by
    intro a b a' b' c d ha hb ha' hb' hc hd k l hk hl h1 h2 h1' h2' h3 h4
    refine hC.replaceInBall he hball hdiscs ((isClosed_Icc.reProdIm isClosed_Icc).prod isClosed_Icc)
      (r := 19 / 5) (by norm_num) (fun q hq => ?_)
      (exists_isInwardAt_box k l hk hl h1 h2 h1' h2' h3 h4)
    obtain ⟨⟨hx, hy⟩, ht⟩ := hq
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Complex.norm_def]
    refine ⟨Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
    · rw [Complex.normSq_apply]
      have h5 := abs_le.2 ⟨ha.trans hx.1, hx.2.trans hb⟩
      have h6 := abs_le.2 ⟨ha'.trans hy.1, hy.2.trans hb'⟩
      nlinarith [abs_mul_abs_self q.1.re, abs_mul_abs_self q.1.im, abs_nonneg q.1.re,
        abs_nonneg q.1.im]
    · linarith [ht.1]
    · linarith [ht.2]
  rcases hP with rfl | rfl | rfl | rfl
  · exact key (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      1 1 (Or.inr rfl) (Or.inl rfl) (by norm_num [direction]) (by norm_num [direction])
      (by norm_num [direction]) (by norm_num [direction]) (by norm_num [direction])
      (by norm_num [direction])
  · exact key (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      1 2 (Or.inr rfl) (Or.inr rfl) (by norm_num [direction]) (by norm_num [direction])
      (by norm_num [direction]) (by norm_num [direction]) (by norm_num [direction])
      (by norm_num [direction])
  · exact key (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 1 (Or.inl rfl) (Or.inl rfl) (by norm_num [direction]) (by norm_num [direction])
      (by norm_num [direction]) (by norm_num [direction]) (by norm_num [direction])
      (by norm_num [direction])
  · exact key (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      1 1 (Or.inr rfl) (Or.inl rfl) (by norm_num [direction]) (by norm_num [direction])
      (by norm_num [direction]) (by norm_num [direction]) (by norm_num [direction])
      (by norm_num [direction])

end BarNatan.DiskCob3
