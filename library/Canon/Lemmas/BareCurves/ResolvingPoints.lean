/-
Finitely many points in the plane that resolve a finite measure.
-/
import Canon.Lemmas.BareCurves.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Points that resolve a measure

For a finite measure on the plane there are finitely many points, their number bounded by the mass,
such that discs and annuli without these points have small mass, up to a margin.

## Main result

* `BareCurves.exists_isResolved`
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace BareCurves

/-- The smallest disc of a given mass. -/
private theorem exists_minimal_closedBall (μ : Measure ℂ) [IsFiniteMeasure μ] {m : ℝ≥0∞}
    (hm : m ≠ 0) {x₀ : ℂ} {r₀ : ℝ} (h0 : 0 ≤ r₀) (h : m ≤ μ (closedBall x₀ r₀)) :
    ∃ x r, 0 ≤ r ∧ m ≤ μ (closedBall x r) ∧ ∀ y s, 0 ≤ s → m ≤ μ (closedBall y s) → r ≤ s := by
  let S : Set ℝ := {r | 0 ≤ r ∧ ∃ x, m ≤ μ (closedBall x r)}
  have hS : S.Nonempty := ⟨r₀, h0, x₀, h⟩
  have hb : BddBelow S := ⟨0, fun r hr => hr.1⟩
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf hS hb
  choose hu0 x hx using huS
  -- the centres stay in a compact set
  obtain ⟨R, hR⟩ : ∃ R : ℝ, μ (closedBall 0 R)ᶜ < m := by
    have h1 : Tendsto (fun n : ℕ => μ (closedBall (0 : ℂ) n)ᶜ) atTop
        (𝓝 (μ (⋂ n : ℕ, (closedBall 0 n)ᶜ))) :=
      tendsto_measure_iInter_atTop
        (fun n => (isClosed_closedBall.measurableSet.compl).nullMeasurableSet)
        (fun a b hab => compl_subset_compl.2 (closedBall_subset_closedBall (by exact_mod_cast hab)))
        ⟨0, measure_ne_top _ _⟩
    rw [← compl_iUnion, iUnion_closedBall_nat, compl_univ, measure_empty] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hm))).exists
    exact ⟨n, hn⟩
  obtain ⟨U, hU⟩ := hu.bddAbove_range
  have h1 (n : ℕ) : x n ∈ closedBall (0 : ℂ) (R + U) := by
    have h2 : ¬ closedBall (x n) (u n) ⊆ (closedBall 0 R)ᶜ := fun h3 =>
      ((hx n).trans (measure_mono h3)).not_gt hR
    obtain ⟨z, hz, hz'⟩ := not_subset.1 h2
    rw [mem_compl_iff, not_not, mem_closedBall] at hz'
    rw [mem_closedBall'] at hz
    have h3 := dist_triangle (x n) z 0
    have h4 : u n ≤ U := hU (mem_range_self n)
    rw [mem_closedBall]
    linarith
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_closedBall (0 : ℂ) (R + U)).tendsto_subseq h1
  refine ⟨a, sInf S, Real.sInf_nonneg fun r hr => hr.1, ?_, fun y s hs hy =>
    csInf_le hb ⟨hs, y, hy⟩⟩
  have h2 := tendsto_measure_biInter_gt (μ := μ) (s := fun r => closedBall a r) (a := sInf S)
    (fun r _ => isClosed_closedBall.measurableSet.nullMeasurableSet)
    (fun i j _ hij => closedBall_subset_closedBall hij) ⟨sInf S + 1, by simp, measure_ne_top _ _⟩
  rw [biInter_gt_closedBall] at h2
  refine ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun r hr => ?_)
  have h3 : Tendsto (fun n => dist (x (φ n)) a + u (φ n)) atTop (𝓝 (0 + sInf S)) :=
    (tendsto_iff_dist_tendsto_zero.1 ha).add (hu.comp hφ.tendsto_atTop)
  rw [zero_add] at h3
  obtain ⟨n, hn⟩ := (h3.eventually (gt_mem_nhds hr)).exists
  exact (hx (φ n)).trans (measure_mono (closedBall_subset_closedBall' (by linarith)))

/-- Points near all discs of a given mass. -/
private theorem exists_points_closedBall {m : ℝ≥0∞} (hm : m ≠ 0) (n : ℕ) : ∀ (μ : Measure ℂ)
    [IsFiniteMeasure μ], μ univ < n * m → ∃ Z : Finset ℂ, Z.card ≤ n ∧
      ∀ p r, 0 ≤ r → m ≤ μ (closedBall p r) → ∃ z ∈ Z, dist z p ≤ 2 * r := by
  induction n with
  | zero => exact fun μ _ h => absurd h (by simp)
  | succ n ih =>
    intro μ _ hμ
    by_cases h0 : ∃ p r, 0 ≤ r ∧ m ≤ μ (closedBall p r)
    · obtain ⟨p, r, hr, h0⟩ := h0
      obtain ⟨x, s, hs, hx, hmin⟩ := exists_minimal_closedBall μ hm hr h0
      have h1 := measure_add_measure_compl (μ := μ) (s := closedBall x s)
        isClosed_closedBall.measurableSet
      obtain ⟨Z, hZ, h2⟩ := ih (μ.restrict (closedBall x s)ᶜ) (by
        rw [Measure.restrict_apply_univ]
        rw [← h1, Nat.cast_succ, add_mul, one_mul, add_comm] at hμ
        have h3 : m ≠ ∞ := (hx.trans_lt (measure_lt_top _ _)).ne
        exact (ENNReal.add_lt_add_iff_right h3).1 ((add_le_add_right hx _).trans_lt hμ))
      refine ⟨insert x Z, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hZ),
        fun q t ht hq => ?_⟩
      by_cases hd : Disjoint (closedBall q t) (closedBall x s)
      · obtain ⟨z, hz, h3⟩ := h2 q t ht (by
          rwa [Measure.restrict_apply isClosed_closedBall.measurableSet,
            inter_eq_left.2 hd.subset_compl_right])
        exact ⟨z, Finset.mem_insert_of_mem hz, h3⟩
      · obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.1 hd
        have h3 := hmin q t ht hq
        rw [mem_closedBall] at hw
        rw [mem_closedBall'] at hw'
        exact ⟨x, Finset.mem_insert_self _ _, (dist_triangle x w q).trans (by linarith)⟩
    · push Not at h0
      exact ⟨∅, Nat.zero_le _, fun p r hr h => absurd h (h0 p r hr).not_ge⟩

/-- Points that cut the line in pieces of small mass. -/
private theorem exists_cuts {m : ℝ≥0∞} (hm : m ≠ 0) (n : ℕ) : ∀ (ν : Measure ℝ)
    [IsFiniteMeasure ν], ν univ < n * m → ∃ T : Finset ℝ, T.card ≤ n ∧
      ∀ s : Set ℝ, s.OrdConnected → Disjoint s T → ν s ≤ m := by
  induction n with
  | zero => exact fun μ _ h => absurd h (by simp)
  | succ n ih =>
    intro ν _ hν
    let S : Set ℝ := {t | m ≤ ν (Iic t)}
    by_cases hS : S.Nonempty
    · -- the first point to which the mass is at least `m`
      have hb : BddBelow S := by
        have h1 := tendsto_measure_iInter_atBot (μ := ν) (s := fun t : ℝ => Iic t)
          (fun t => measurableSet_Iic.nullMeasurableSet) (fun a b h => Iic_subset_Iic.2 h)
          ⟨0, measure_ne_top _ _⟩
        rw [iInter_Iic_eq_empty_iff.2 (by simp [not_bddBelow_univ]), measure_empty] at h1
        obtain ⟨a, ha⟩ := (h1.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hm))).exists
        refine ⟨a, fun t ht => le_of_not_gt fun h => ?_⟩
        exact (ht.trans (measure_mono (Iic_subset_Iic.2 h.le))).not_gt ha
      have h1 : m ≤ ν (Iic (sInf S)) := by
        have h2 := tendsto_measure_biInter_gt (μ := ν) (s := fun r => Iic r) (a := sInf S)
          (fun r _ => measurableSet_Iic.nullMeasurableSet)
          (fun i j _ hij => Iic_subset_Iic.2 hij) ⟨sInf S + 1, by simp, measure_ne_top _ _⟩
        have h3 : ⋂ r > sInf S, Iic r = Iic (sInf S) := by
          ext t
          simp only [mem_iInter, mem_Iic]
          exact ⟨fun h => le_of_forall_gt_imp_ge_of_dense h, fun h r hr => h.trans hr.le⟩
        rw [h3] at h2
        refine ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun r hr => ?_)
        obtain ⟨t, ht, htr⟩ := (csInf_lt_iff hb hS).1 hr
        exact ht.trans (measure_mono (Iic_subset_Iic.2 htr.le))
      have h2 : ν (Iio (sInf S)) ≤ m := by
        obtain ⟨u, hu, hu1, hu2⟩ := exists_seq_strictMono_tendsto (sInf S)
        have h3 : Iio (sInf S) = ⋃ n, Iic (u n) := by
          ext t
          simp only [mem_iUnion, mem_Iic, mem_Iio]
          exact ⟨fun h => ((hu2.eventually (lt_mem_nhds h)).exists).imp fun n h => h.le,
            fun ⟨n, h⟩ => h.trans_lt (hu1 n)⟩
        rw [h3]
        refine le_of_tendsto (tendsto_measure_iUnion_atTop
          (fun a b h => Iic_subset_Iic.2 (hu.monotone h))) (Eventually.of_forall fun n => ?_)
        exact (not_le.1 fun h => (hu1 n).not_ge (csInf_le hb h)).le
      obtain ⟨T, hT, h3⟩ := ih (ν.restrict (Ioi (sInf S))) (by
        have h4 := measure_add_measure_compl (μ := ν) (s := Iic (sInf S)) measurableSet_Iic
        rw [Measure.restrict_apply_univ, ← compl_Iic]
        rw [← h4, Nat.cast_succ, add_mul, one_mul, add_comm] at hν
        have h3 : m ≠ ∞ := (h1.trans_lt (measure_lt_top _ _)).ne
        exact (ENNReal.add_lt_add_iff_right h3).1 ((add_le_add_right h1 _).trans_lt hν))
      refine ⟨insert (sInf S) T, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hT),
        fun s hs hd => ?_⟩
      rw [Finset.coe_insert, disjoint_insert_right] at hd
      by_cases h4 : s ⊆ Iio (sInf S)
      · exact (measure_mono h4).trans h2
      · obtain ⟨x, hx, hx'⟩ := not_subset.1 h4
        rw [mem_Iio, not_lt] at hx'
        have h5 : s ⊆ Ioi (sInf S) := fun y hy => by
          by_contra h6
          exact hd.1 (hs.out hy hx ⟨not_lt.1 h6, hx'⟩)
        have h6 := h3 s hs hd.2
        rwa [Measure.restrict_apply hs.measurableSet, inter_eq_left.2 h5] at h6
    · refine ⟨∅, Nat.zero_le _, fun s _ _ => (measure_mono (subset_univ s)).trans ?_⟩
      rw [← iUnion_Iic (α := ℝ)]
      have h1 := tendsto_measure_iUnion_atTop (μ := ν) (s := fun t : ℝ => Iic t)
        (fun a b h => Iic_subset_Iic.2 h)
      exact le_of_tendsto h1 (Eventually.of_forall fun t => (not_le.1 fun h => hS ⟨t, h⟩).le)

/-- **Points that resolve a measure.**  The number of points is bounded by the mass. -/
theorem exists_isResolved {ħ : ℝ} (hħ : 0 < ħ) (a : ℝ) :
    ∃ N : ℕ, ∀ ν : Measure ℂ, IsFiniteMeasure ν → ν.real univ ≤ a →
      ∃ Z : Finset ℂ, Z.card ≤ N ∧ IsResolved ħ Z ν := by
  have hm : ENNReal.ofReal ħ ≠ 0 := (ENNReal.ofReal_pos.2 hħ).ne'
  obtain ⟨n, hn⟩ := exists_nat_gt (a / ħ)
  refine ⟨n + n * n, fun ν _ hν => ?_⟩
  replace hν : ν univ < n * ENNReal.ofReal ħ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg,
      ← ofReal_measureReal (measure_ne_top ν univ)]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg measureReal_nonneg).2 (hν.trans_lt ?_)
    rwa [div_lt_iff₀ hħ] at hn
  obtain ⟨Z, hZ, h1⟩ := exists_points_closedBall hm n ν hν
  have h2 (z : ℂ) : ∃ T : Finset ℝ, T.card ≤ n ∧ ∀ s : Set ℝ, s.OrdConnected → Disjoint s T →
      ν {w | ‖w - z‖ ∈ s} ≤ ENNReal.ofReal ħ := by
    have hf : Measurable fun w : ℂ => ‖w - z‖ := by fun_prop
    have := Measure.isFiniteMeasure_map ν fun w : ℂ => ‖w - z‖
    obtain ⟨T, hT, h⟩ := exists_cuts hm n (ν.map fun w => ‖w - z‖) (by
      rwa [Measure.map_apply hf .univ, preimage_univ])
    refine ⟨T, hT, fun s hs hd => ?_⟩
    have h3 := h s hs hd
    rwa [Measure.map_apply hf hs.measurableSet] at h3
  choose T hT h2 using h2
  refine ⟨Z ∪ Z.biUnion fun z => (T z).image fun t : ℝ => z + t, ?_, fun p r R h => ?_⟩
  · refine (Finset.card_union_le _ _).trans (add_le_add hZ (Finset.card_biUnion_le.trans
      ((Finset.sum_le_card_nsmul _ _ n fun z _ => Finset.card_image_le.trans (hT z)).trans ?_)))
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right n hZ
  by_cases h0 : ∃ w : ℂ, r < ‖w - p‖ ∧ ‖w - p‖ < R
  swap
  · rw [show {w : ℂ | r < ‖w - p‖ ∧ ‖w - p‖ < R} = ∅ from
      eq_empty_of_forall_notMem fun w hw => h0 ⟨w, hw⟩, measure_empty]
    exact zero_le
  obtain ⟨w₀, hr, hR⟩ := h0
  have hR0 := (norm_nonneg _).trans_lt hR
  by_cases h3 : ∃ z ∈ Z, ‖z - p‖ ≤ r / 4
  · -- round a centre near `p` the annulus meets none of the cuts
    obtain ⟨z, hz, hzp⟩ := h3
    have hr0 := (norm_nonneg _).trans hzp
    refine (measure_mono fun w hw => ?_).trans (h2 z (Ioo (3 / 4 * r) (R + r / 4)) ordConnected_Ioo
      (disjoint_left.2 fun t ht htT => ?_))
    · have h4 := norm_sub_le_norm_sub_add_norm_sub w z p
      have h5 := norm_sub_le_norm_sub_add_norm_sub w p z
      rw [norm_sub_rev p z] at h5
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · have h4 := h (z + t) (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨z, hz, Finset.mem_image_of_mem _ htT⟩))
      have h5 : ‖(t : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
      have h6 := norm_add_le (z - p) t
      have h7 := norm_sub_le_norm_add (t : ℂ) (z - p)
      rw [add_comm (t : ℂ)] at h7
      rw [h5, ← add_sub_right_comm] at h6 h7
      rcases h4 with h4 | h4
      · linarith [ht.1]
      · linarith [ht.2]
  · -- without a centre near `p` the disc has small mass
    push Not at h3
    refine (measure_mono fun w hw => ?_).trans
      (le_of_not_ge fun h4 => ?_ : ν (closedBall p R) ≤ ENNReal.ofReal ħ)
    · exact mem_closedBall_iff_norm.2 hw.2.le
    · obtain ⟨z, hz, h5⟩ := h1 p R hR0.le h4
      rw [dist_eq_norm] at h5
      rcases h z (Finset.mem_union_left _ hz) with h6 | h6
      · exact (h3 z hz).not_ge h6
      · linarith

end BareCurves
