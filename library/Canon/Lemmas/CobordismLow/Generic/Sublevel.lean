import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sublevel sets of families of functions of one variable

When every function of a continuous family over a compact set of parameters has a null zero set
in an interval, the parts of the interval where their absolute values are small have uniformly
small measure. The points of a window where one function has absolute value below a level then
lie in finitely many short intervals with the level attained at their ends.

## Main results

* `CobordismLow.exists_pos_forall_volume_sublevel_lt`: small sublevel sets.
* `CobordismLow.exists_sublevel_intervals`: the intervals.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace CobordismLow

/-- If the zeros in an interval of each function of a continuous family are a null set, then,
uniformly over a compact set of parameters, the sets where the absolute values are at most `b`
have measure below any bound for small `b`. -/
theorem exists_pos_forall_volume_sublevel_lt {Z : Type*} [TopologicalSpace Z] {f : ℝ × Z → ℝ}
    (hf : Continuous f) {O : Set Z} (hO : IsCompact O) {R : ℝ}
    (hnull : ∀ z ∈ O, volume {s | s ∈ Icc (-R) R ∧ f (s, z) = 0} = 0) {η : ENNReal} (hη : 0 < η) :
    ∃ b > 0, ∀ z ∈ O, volume {s | s ∈ Icc (-R) R ∧ |f (s, z)| ≤ b} < η := by
  have key : ∀ z ∈ O, ∃ b > 0, ∀ᶠ z' in 𝓝 z,
      volume {s | s ∈ Icc (-R) R ∧ |f (s, z')| ≤ b} < η := by
    intro z hz
    let A : ℕ → Set ℝ := fun k ↦ {s | s ∈ Icc (-R) R ∧ |f (s, z)| ≤ 2 / ((k : ℝ) + 1)}
    have hA : ∀ k, MeasurableSet (A k) := fun k ↦ ((isClosed_Icc (a := -R) (b := R)).inter
      (isClosed_le ((hf.comp (Continuous.prodMk_left z)).abs) continuous_const)).measurableSet
    have hanti : Antitone A := fun k l hkl s hs ↦ ⟨hs.1, hs.2.trans
      (div_le_div_of_nonneg_left zero_le_two (by positivity) (by gcongr))⟩
    have hinter : ⋂ k, A k = {s | s ∈ Icc (-R) R ∧ f (s, z) = 0} := by
      ext s
      simp only [A, mem_iInter]
      refine ⟨fun h ↦ ⟨(h 0).1, abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))⟩,
        fun h k ↦ ⟨h.1, ?_⟩⟩
      · refine ge_of_tendsto' (x := atTop) (f := fun k : ℕ ↦ 2 / ((k : ℝ) + 1)) ?_
          fun k ↦ (h k).2
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ) |>.congr
          fun k ↦ by ring
      · rw [h.2, abs_zero]; positivity
    have ht := tendsto_measure_iInter_atTop (μ := volume) (fun k ↦ (hA k).nullMeasurableSet)
      hanti ⟨0, (measure_mono (fun s hs ↦ hs.1 : A 0 ⊆ Icc (-R) R)).trans_lt
        measure_Icc_lt_top |>.ne⟩
    rw [hinter, hnull z hz] at ht
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hη)).exists
    refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
    have hclose : ∀ᶠ z' in 𝓝 z, ∀ s ∈ Icc (-R) R, |f (s, z') - f (s, z)| < 1 / ((k : ℝ) + 1) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ ↦ ?_
      have hc : Continuous fun q : Z × ℝ ↦ |f (q.2, q.1) - f (q.2, z)| := by fun_prop
      exact (hc.tendsto (z, s)).eventually_lt_const
        (by simp only [sub_self, abs_zero]; positivity)
    filter_upwards [hclose] with z' hz'
    refine (measure_mono fun s hs ↦ ?_).trans_lt hk
    refine ⟨hs.1, ?_⟩
    have := abs_le.1 hs.2
    have := abs_lt.1 (hz' s hs.1)
    have : (2 : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
    exact abs_le.2 ⟨by linarith, by linarith⟩
  choose b hb hev using key
  obtain ⟨t, ht⟩ := hO.elim_nhds_subcover' (fun z hz ↦ {z' | volume
    {s | s ∈ Icc (-R) R ∧ |f (s, z')| ≤ b z hz} < η}) fun z hz ↦ hev z hz
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun z hz ↦ absurd (ht hz) (by simp)⟩
  refine ⟨t.inf' hne fun x ↦ b x.1 x.2, (Finset.lt_inf'_iff hne).2 fun x _ ↦ hb x.1 x.2,
    fun z hz ↦ ?_⟩
  obtain ⟨x, hx, hz'⟩ := mem_iUnion₂.1 (ht hz)
  exact (measure_mono fun s hs ↦
    show s ∈ Icc (-R) R ∧ _ from ⟨hs.1, hs.2.trans (Finset.inf'_le _ hx)⟩).trans_lt hz'

/-- If a function is at most `lvl` in absolute value only on a set of measure below the margin
between two windows, then the points of the inner window at most `lo < lvl` lie in finitely many
disjoint open intervals inside the outer one, below `lvl` and attaining it at their ends. -/
theorem exists_sublevel_intervals {φ : ℝ → ℝ} (hφ : Continuous φ) {lo lvl r r' : ℝ}
    (hlo : lo < lvl)
    (hmeas : volume {s | s ∈ Icc (-r') r' ∧ |φ s| ≤ lvl} < ENNReal.ofReal (r' - r)) :
    ∃ J : Finset (ℝ × ℝ),
      (∀ j ∈ J, -r' ≤ j.1 ∧ j.2 ≤ r' ∧ j.1 < j.2) ∧
      (J : Set (ℝ × ℝ)).PairwiseDisjoint (fun j ↦ Ioo j.1 j.2) ∧
      (∀ j ∈ J, ∀ s ∈ Ioo j.1 j.2, |φ s| < lvl) ∧
      (∀ j ∈ J, lvl ≤ |φ j.1| ∧ lvl ≤ |φ j.2|) ∧
      ∀ s ∈ Icc (-r) r, |φ s| ≤ lo → ∃ j ∈ J, s ∈ Ioo j.1 j.2 := by
  have hrr : 0 < r' - r := ENNReal.ofReal_pos.1 (bot_lt_of_lt hmeas)
  let C : Set ℝ := {s | s ∈ Icc (-r) r ∧ |φ s| ≤ lo}
  have hC : IsCompact C := isCompact_Icc.inter_right (isClosed_le hφ.abs continuous_const)
  -- the component of the part below the level around each point
  have comp : ∀ s ∈ C, ∃ j : ℝ × ℝ, -r' ≤ j.1 ∧ j.2 ≤ r' ∧ s ∈ Ioo j.1 j.2 ∧
      (∀ u ∈ Ioo j.1 j.2, |φ u| < lvl) ∧ lvl ≤ |φ j.1| ∧ lvl ≤ |φ j.2| := by
    rintro s ⟨hs, hsl⟩
    let L : Set ℝ := {u | u ∈ Icc (-r') s ∧ lvl ≤ |φ u|}
    let U : Set ℝ := {u | u ∈ Icc s r' ∧ lvl ≤ |φ u|}
    have hlong : ∀ a b, -r' ≤ a → b ≤ r' → r' - r ≤ b - a →
        ∃ u ∈ Icc a b, lvl ≤ |φ u| := fun a b ha hb hab ↦ by
      by_contra! h
      refine absurd ((measure_mono fun u hu ↦ ?_).trans_lt hmeas : volume (Icc a b) < _) ?_
      · exact ⟨⟨ha.trans hu.1, hu.2.trans hb⟩, (h u hu).le⟩
      · rw [Real.volume_Icc, not_lt]
        exact ENNReal.ofReal_le_ofReal hab
    have hLc : IsCompact L := isCompact_Icc.inter_right (isClosed_le continuous_const hφ.abs)
    have hUc : IsCompact U := isCompact_Icc.inter_right (isClosed_le continuous_const hφ.abs)
    obtain ⟨u, hu, hu'⟩ := hlong (-r') s le_rfl (by linarith [hs.2]) (by linarith [hs.1])
    obtain ⟨w, hw, hw'⟩ := hlong s r' (by linarith [hs.1]) le_rfl (by linarith [hs.2])
    obtain ⟨⟨hl, hlv⟩, hlmax⟩ := hLc.isGreatest_sSup ⟨u, hu, hu'⟩
    obtain ⟨⟨hh, hhv⟩, hhmin⟩ := hUc.isLeast_sInf ⟨w, hw, hw'⟩
    have hne : ∀ x, lvl ≤ |φ x| → x ≠ s := fun x hx h ↦ by rw [h] at hx; linarith
    refine ⟨(sSup L, sInf U), hl.1, hh.2,
      ⟨hl.2.lt_of_ne (hne _ hlv), hh.1.lt_of_ne (hne _ hhv).symm⟩, fun u hu ↦ ?_, hlv, hhv⟩
    by_contra! h
    rcases le_total u s with hus | hus
    · exact absurd (hlmax ⟨⟨hl.1.trans hu.1.le, hus⟩, h⟩) (not_le.2 hu.1)
    · exact absurd (hhmin ⟨⟨hus, hu.2.le.trans hh.2⟩, h⟩) (not_le.2 hu.2)
  choose j hj₁ hj₂ hjs hjlt hjl hjr using comp
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C ↦ Ioo (j x.1 x.2).1 (j x.1 x.2).2)
    (fun _ ↦ isOpen_Ioo) fun s hs ↦ mem_iUnion.2 ⟨⟨s, hs⟩, hjs s hs⟩
  classical
  refine ⟨t.image fun x ↦ j x.1 x.2, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun x _ ↦ ⟨hj₁ _ x.2, hj₂ _ x.2, (hjs _ x.2).1.trans (hjs _ x.2).2⟩
  · intro p hp q hq hne
    simp only [Finset.coe_image, mem_image] at hp hq
    obtain ⟨x, -, rfl⟩ := hp
    obtain ⟨y, -, rfl⟩ := hq
    refine Set.disjoint_left.2 fun u hu hu' ↦ hne ?_
    -- two intervals below the level, ending at it, which meet are equal
    refine Prod.ext (le_antisymm ?_ ?_) (le_antisymm ?_ ?_) <;> by_contra! h
    · exact absurd (hjlt _ y.2 _ ⟨h, hu.1.trans hu'.2⟩) (not_lt.2 (hjl _ x.2))
    · exact absurd (hjlt _ x.2 _ ⟨h, hu'.1.trans hu.2⟩) (not_lt.2 (hjl _ y.2))
    · exact absurd (hjlt _ x.2 _ ⟨hu.1.trans hu'.2, h⟩) (not_lt.2 (hjr _ y.2))
    · exact absurd (hjlt _ y.2 _ ⟨hu'.1.trans hu.2, h⟩) (not_lt.2 (hjr _ x.2))
  · simp only [Finset.forall_mem_image]
    exact fun x _ ↦ hjlt _ x.2
  · simp only [Finset.forall_mem_image]
    exact fun x _ ↦ ⟨hjl _ x.2, hjr _ x.2⟩
  · intro s hs hsl
    obtain ⟨x, hx, hsx⟩ := mem_iUnion₂.1 (ht (show s ∈ C from ⟨hs, hsl⟩))
    exact ⟨_, Finset.mem_image_of_mem _ hx, hsx⟩

end CobordismLow
