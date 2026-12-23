/-
Where the parts of an unnested spine that carry the states lie.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.TreeSqueeze

/-!
# The filled and the punctured parts

The rigid part of an unnested spine is the squares off the loops, sticks and regions between the
gauges at the loops, and the middles of all bands.  It misses the holes, makes the body with
them, and contains the inner rectangles, the arms of the used slots and the cores of the bands.

## Main results

* `Standardisation.PlanarSpine.IsUnnested.rigid_notMem_hole`, `body_subset_rigid_union_hole`.
* `Standardisation.PlanarSpine.stateRect_subset_rigidSquare`, `armRect_subset_rigidSquare`.
-/

noncomputable section

open Set Filter Complex
open scoped Topology

namespace Standardisation

/-- Below the height `1 / 2` the inner gauge is more than `1`. -/
theorem one_lt_innerGauge {z : ℂ} (h : z.im ≤ 1 / 2) : 1 < innerGauge z := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨hx, hy⟩ := innerGauge_le_one_bounds hle
  set u : ℂ := z - ((4 / 5 : ℝ) : ℂ) * I with hu
  have hre : u.re = z.re := by simp [hu]
  have him : u.im = z.im - 4 / 5 := by simp [hu]
  have hu0 : u ≠ 0 := fun h0 => by rw [h0] at him; simp at him; linarith
  have hn : ‖u‖ ≤ 2 * -u.im := by
    have hsq := Complex.sq_norm u
    rw [Complex.normSq_apply] at hsq
    have hxx : u.re * u.re ≤ 49 / 400 := by
      rw [hre]
      nlinarith [sq_abs z.re, abs_nonneg z.re]
    nlinarith [norm_nonneg u]
  have hside : sideWeight u = 0 := sideWeight_eq_zero hu0 (by linarith)
  obtain ⟨hf0, hf1⟩ := flatWeight_mem u
  have hlow := Complex.abs_im_le_norm u
  rw [abs_of_neg (show u.im < 0 by linarith)] at hlow
  rw [innerGauge, ← hu] at hle
  simp only [uGauge, hside, zero_mul, zero_add, sub_zero, one_mul] at hle
  rw [div_le_one (by norm_num)] at hle
  nlinarith

/-- Near the middle the outer gauge is less than `1`. -/
theorem outerGauge_lt_one {z : ℂ} (hx : |z.re| ≤ 3 / 5) (hn : z.im < 0 → ‖z‖ < 4 / 5) :
    outerGauge z < 1 := by
  rcases le_or_gt 0 z.im with h | h
  · rw [outerGauge_of_im_nonneg h, div_lt_one (by norm_num)]
    linarith
  obtain ⟨hs0, hs1⟩ := sideWeight_mem z
  obtain ⟨hf0, hf1⟩ := flatWeight_mem z
  have hlow := Complex.abs_im_le_norm z
  rw [abs_of_neg h] at hlow
  have h1 : |z.re| / (13 / 20) ≤ 12 / 13 := by rw [div_le_iff₀ (by norm_num)]; linarith
  have h2 : (flatWeight z * -z.im + (1 - flatWeight z) * ‖z‖) / (4 / 5) < 1 := by
    rw [div_lt_one (by norm_num)]
    nlinarith [hn h]
  simp only [outerGauge, uGauge]
  rcases hs0.lt_or_eq with hp | hp
  · have h3 := mul_le_mul_of_nonneg_left h1 hs0
    have h4 := mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 hs1)
    linarith
  · simp only [← hp, zero_mul, zero_add, sub_zero, one_mul]
    exact h2

namespace PlanarSpine

variable {nV nE g : ℕ} (S : PlanarSpine nV nE g)

/-- The rigid part of the square of a vertex. -/
def rigidSquare (v : Fin nV) : Set ℂ :=
  open Classical in if v ∈ range S.leaf then stickPiece ∪ leafRegion else stdSquare

/-- The rigid part of a spine. -/
def rigid : Set ℂ :=
  (⋃ v, S.chart v '' S.rigidSquare v) ∪ ⋃ e, S.band e '' bandMiddle

variable {S}

/-- The rigid part of a square is in the square. -/
theorem rigidSquare_subset (v : Fin nV) : S.rigidSquare v ⊆ stdSquare := by
  unfold rigidSquare
  split_ifs
  · exact union_subset stickPiece_subset fun z hz => hz.1
  · exact subset_rfl

/-- The rigid part of a square is compact. -/
theorem isCompact_rigidSquare (v : Fin nV) : IsCompact (S.rigidSquare v) := by
  refine (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset ?_ (rigidSquare_subset v)
  have hc : Continuous outerGauge := continuous_uGauge (by norm_num) (by norm_num)
  have hc' : Continuous innerGauge :=
    (continuous_uGauge (by norm_num) (by norm_num)).comp (continuous_id.sub continuous_const)
  unfold rigidSquare
  split_ifs
  · exact (isClosed_Icc.reProdIm isClosed_Icc).union (((isCompact_Icc.reProdIm isCompact_Icc)
      |>.isClosed).inter ((isClosed_le hc continuous_const).inter
        (isClosed_le continuous_const hc')))
  · exact isClosed_Icc.reProdIm isClosed_Icc

/-- The rigid part is compact. -/
theorem isCompact_rigid : IsCompact S.rigid :=
  (isCompact_iUnion fun v => (isCompact_rigidSquare v).image (S.chart v).continuous).union
    (isCompact_iUnion fun e => isCompact_bandMiddle e)

/-- The petal is in the rigid part. -/
theorem petal_subset_rigid (i : Fin g) : S.petal i ⊆ S.rigid := by
  classical
  rintro x (hx | ⟨w, hw, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨_, hx⟩)
  · refine Or.inl (mem_iUnion.2 ⟨_, w, ?_, rfl⟩)
    rw [rigidSquare, if_pos (mem_range_self i)]
    exact Or.inr hw

/-- The inner rectangle is in the rigid part of every square. -/
theorem stateRect_subset_rigidSquare (v : Fin nV) : stateRect ⊆ S.rigidSquare v := by
  intro z hz
  rw [stateRect, mem_reProdIm] at hz
  have hs : z ∈ stdSquare := mem_reProdIm.2
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  unfold rigidSquare
  split_ifs
  · refine Or.inr ⟨hs, (outerGauge_lt_one (abs_le.2 hz.1) fun h => ?_).le,
      (one_lt_innerGauge hz.2.2).le⟩
    have hsq := Complex.sq_norm z
    rw [Complex.normSq_apply] at hsq
    nlinarith [hz.1.1, hz.1.2, hz.2.1, norm_nonneg z]
  · exact hs

/-- The arm of a slot is in the rigid part of every square. -/
theorem armRect_subset_rigidSquare (v : Fin nV) (k : Fin 3) : armRect k ⊆ S.rigidSquare v := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hz
  have hs : z ∈ stdSquare := by
    rw [stdSquare, mem_reProdIm]
    rw [abs_le] at h1
    fin_cases k <;> simp [slotX, slotSign] at h1 h2 h3 ⊢ <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  unfold rigidSquare
  split_ifs
  · fin_cases k
    · simp [slotX, slotSign] at h1 h2 h3
      rcases le_or_gt z.im (-(4 / 5)) with h | h
      · exact Or.inl (mem_reProdIm.2
          ⟨abs_le.1 (h1.trans (by norm_num)), by linarith, h⟩)
      refine Or.inr ⟨hs, ?_, (one_lt_innerGauge (by linarith)).le⟩
      rcases le_or_gt z.im (-(27 / 50)) with h' | h'
      · rw [outerGauge_stick (by linarith) (h1.trans (by linarith)), div_le_one (by norm_num)]
        linarith
      · refine (outerGauge_lt_one (h1.trans (by norm_num)) fun _ => ?_).le
        refine (Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_
        rw [abs_of_neg (show z.im < 0 by linarith)]
        linarith
    all_goals
      simp [slotX, slotSign] at h1 h2 h3
      refine Or.inr ⟨hs, ?_, le_of_not_gt fun hin => ?_⟩
      · refine (outerGauge_lt_one ?_ fun h => absurd h (by linarith)).le
        rw [abs_le] at h1 ⊢
        constructor <;> linarith
      · have := abs_le.1 (innerGauge_le_one_bounds hin.le).1
        rw [abs_le] at h1
        linarith
  · exact hs

/-- The cores of the bands are in their middles. -/
theorem bandCore_subset_bandMiddle : bandCore ⊆ bandMiddle := by
  intro z hz
  rw [bandCore, mem_reProdIm] at hz
  rw [bandMiddle, mem_reProdIm]
  exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩

namespace IsUnnested

variable (hS : S.IsUnnested)

include hS

/-- **The rigid part misses the holes.** -/
theorem rigid_notMem_hole (i : Fin g) : Disjoint S.rigid (S.hole i) := by
  classical
  have hsub : S.hole i ⊆ S.disc i := by
    rw [closure_insideOuter_eq (hS.centre_mem i)]
    exact subset_union_right
  rw [disjoint_left]
  rintro x (hx | hx) hxh
  · simp only [mem_iUnion] at hx
    obtain ⟨v, w, hw, rfl⟩ := hx
    by_cases hv : v = S.leaf i
    · subst hv
      rw [rigidSquare, if_pos (mem_range_self i)] at hw
      rcases hw with hw | hw
      · by_cases hy : w.im = -(4 / 5)
        · refine disjoint_left.1 (disjoint_petal_insideInner (hS.centre_mem i))
            (Or.inr ⟨w, ⟨stickPiece_subset hw, ?_, ?_⟩, rfl⟩) hxh
          · obtain ⟨h1, -⟩ := mem_reProdIm.1 hw
            rw [outerGauge_stick (by linarith) (by
              rw [hy]; exact (abs_le.2 h1).trans (by norm_num)), hy]
            norm_num
          · exact (one_lt_innerGauge (by linarith)).le
        · obtain ⟨h1, h2⟩ := mem_reProdIm.1 hw
          exact chart_notMem_disc (hS.centre_mem i) (stickPiece_subset hw)
            (one_lt_outerGauge ((abs_le.2 h1).trans (by norm_num)) (lt_of_le_of_ne h2.2 hy))
            (hsub hxh)
      · exact disjoint_left.1 (disjoint_petal_insideInner (hS.centre_mem i))
          (Or.inr ⟨w, hw, rfl⟩) hxh
    · exact disjoint_left.1 (hS.square_disjoint_disc hv) ⟨w, rigidSquare_subset v hw, rfl⟩
        (hsub hxh)
  · simp only [mem_iUnion] at hx
    obtain ⟨e, z, hz, rfl⟩ := hx
    by_cases he : e = S.loop i
    · subst he
      exact disjoint_left.1 (disjoint_petal_insideInner (hS.centre_mem i))
        (Or.inl ⟨z, hz, rfl⟩) hxh
    · exact disjoint_left.1 (hS.band_disjoint_disc he) ⟨z, bandMiddle_subset hz, rfl⟩ (hsub hxh)

/-- **The body is the rigid part and the holes.** -/
theorem body_subset_rigid_union_hole : S.body ⊆ S.rigid ∪ ⋃ i, S.hole i := by
  classical
  rintro x (hx | hx)
  · simp only [mem_iUnion] at hx
    obtain ⟨v, hx⟩ := hx
    by_cases hv : v ∈ range S.leaf
    · obtain ⟨i, rfl⟩ := hv
      rw [piece_leaf] at hx
      rcases hx with ⟨w, hw, rfl⟩ | hx
      · refine Or.inl (Or.inl (mem_iUnion.2 ⟨_, w, ?_, rfl⟩))
        rw [rigidSquare, if_pos (mem_range_self i)]
        exact Or.inl hw
      · rw [closure_insideOuter_eq (hS.centre_mem i)] at hx
        exact hx.imp (fun h => petal_subset_rigid i h) fun h => mem_iUnion.2 ⟨i, h⟩
    · rw [piece_of_notMem hv] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      refine Or.inl (Or.inl (mem_iUnion.2 ⟨_, w, ?_, rfl⟩))
      rw [rigidSquare, if_neg hv]
      exact hw
  · simp only [mem_iUnion] at hx
    obtain ⟨e, -, hx⟩ := hx
    exact Or.inl (Or.inr (mem_iUnion.2 ⟨e, hx⟩))

/-- The rigid part is in the body. -/
theorem rigid_subset_body : S.rigid ⊆ S.body := by
  classical
  have hdisc : ∀ i, S.petal i ⊆ S.body := fun i x hx => by
    refine Or.inl (mem_iUnion.2 ⟨S.leaf i, ?_⟩)
    rw [piece_leaf, closure_insideOuter_eq (hS.centre_mem i)]
    exact Or.inr (Or.inl hx)
  rintro x (hx | hx)
  · simp only [mem_iUnion] at hx
    obtain ⟨v, w, hw, rfl⟩ := hx
    by_cases hv : v ∈ range S.leaf
    · obtain ⟨i, rfl⟩ := hv
      rw [rigidSquare, if_pos (mem_range_self i)] at hw
      rcases hw with hw | hw
      · refine Or.inl (mem_iUnion.2 ⟨S.leaf i, ?_⟩)
        rw [piece_leaf]
        exact Or.inl ⟨w, hw, rfl⟩
      · exact hdisc i (Or.inr ⟨w, hw, rfl⟩)
    · rw [rigidSquare, if_neg hv] at hw
      refine Or.inl (mem_iUnion.2 ⟨v, ?_⟩)
      rw [piece_of_notMem hv]
      exact ⟨w, hw, rfl⟩
  · simp only [mem_iUnion] at hx
    obtain ⟨e, hx⟩ := hx
    by_cases he : e ∈ range S.loop
    · obtain ⟨i, rfl⟩ := he
      exact hdisc i (Or.inl hx)
    · exact Or.inr (mem_iUnion₂.2 ⟨e, he, hx⟩)

end IsUnnested

end PlanarSpine

end Standardisation
