/-
The hollow ball with the columns over the saddles of index two.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Columns

/-!
# The hollow ball with columns

The union of the hollow ball of a low region and of thin columns is compact, the flow carries it
backwards into its open version, which is open, it lies below the upper level, and it holds every
orbit that does not rise above that level.

## Main definitions

* `Kirby.columnRegion`, `Kirby.openColumnRegion`.

## Main results

* `Kirby.IsColumns.flow_mem_openColumnRegion`, `Kirby.IsColumns.closure_compl_columnRegion`,
  `Kirby.IsColumns.mem_openColumnRegion_of_tendsto`.
-/

open Set Filter Metric Topology Function Canon Canon.FlowHandle
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {W : Type} {φ : ℝ → W → W} {k m : ℕ} {c : Fin k → ℂ} {ε δ ρ r : ℝ} {Φ : E4 → W}
  {B : Fin m → ℂ × ℂ → W}

/-- The hollow ball with the columns of radius `r` and height `ρ`. -/
def columnRegion (φ : ℝ → W → W) (Φ : E4 → W) (c : Fin k → ℂ) (ε : ℝ) (B : Fin m → ℂ × ℂ → W)
    (r ρ : ℝ) : Set W :=
  Φ '' squeezedHollow c ε 1 ∪ ⋃ j, boxExtend φ (B j) '' {q | ‖q.1‖ ≤ ρ ∧ ‖q.2‖ ≤ r}

/-- The open hollow ball with the open columns of radius `r` and height `ρ`. -/
def openColumnRegion (φ : ℝ → W → W) (Φ : E4 → W) (c : Fin k → ℂ) (ε : ℝ)
    (B : Fin m → ℂ × ℂ → W) (r ρ : ℝ) : Set W :=
  Φ '' openSqueezedHollow c ε 1 ∪ ⋃ j, boxExtend φ (B j) '' {q | ‖q.1‖ < ρ ∧ ‖q.2‖ < r}

/-- The open region lies in the region. -/
theorem openColumnRegion_subset :
    openColumnRegion φ Φ c ε B r ρ ⊆ columnRegion φ Φ c ε B r ρ :=
  union_subset_union (image_mono openSqueezedHollow_subset)
    (iUnion_mono fun _ => image_mono fun _ hq => ⟨hq.1.le, hq.2.le⟩)

variable [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] [T2Space W]
  {o : Manifold.Orientation (𝓡 4) W} {f : W → ℝ} {X : W → E4} {a b : ℝ}
  {U : Set E4}

/-- A point of a column is in the hollow ball where the exit time is not negative, and in the open
one where it is positive; the cocore is in neither. -/
theorem IsBoxSystem.mem_image_iff (hB : IsBoxSystem f X φ a B) (h : IsHandleOrder f X φ a b)
    (hR : IsLowRegion o f φ a c ε Φ U) (j : Fin m) {q : ℂ × ℂ} (hq : q ∈ boxOrbits)
    (hw : ‖q.2‖ < 2) :
    (boxExtend φ (B j) q ∈ Φ '' squeezedHollow c ε 1 ↔
      q.1 ≠ 0 ∧ 0 ≤ sideTime φ Φ c ε (B j) q) ∧
    (boxExtend φ (B j) q ∈ Φ '' openSqueezedHollow c ε 1 ↔
      q.1 ≠ 0 ∧ 0 < sideTime φ Φ c ε (B j) q) := by
  by_cases hu : q.1 = 0
  · have hnot : boxExtend φ (B j) q ∉ Φ '' squeezedHollow c ε 1 := by
      rintro ⟨p, hp, hpe⟩
      have h1 := hB.above h j hw 0
      rw [h.isFlow.map_zero, show ((0 : ℂ), q.2) = q from Prod.ext hu.symm rfl,
        ← (hB.box j).boxExtend_of_mem h.isFlow hq ⟨by simp [hu], hw⟩, ← hpe] at h1
      exact h1.not_gt (hR.below p (hR.hollow_subset hp))
    exact ⟨iff_of_false hnot fun h' => h'.1 hu,
      iff_of_false (fun h' => hnot (image_mono openSqueezedHollow_subset h')) fun h' => h'.1 hu⟩
  · have h1 := hR.exit_spec h (hB.mem_levelReach h j hq hu) 0
    rw [h.isFlow.map_zero] at h1
    exact ⟨h1.1.trans ⟨fun h' => ⟨hu, h'⟩, And.right⟩, h1.2.trans ⟨fun h' => ⟨hu, h'⟩, And.right⟩⟩

namespace IsColumns

variable (hC : IsColumns f φ b Φ c ε B δ ρ) (h : IsHandleOrder f X φ a b)
  (hR : IsLowRegion o f φ a c ε Φ U) (hB : IsBoxSystem f X φ a B)

include hC h hR hB

/-- Beyond their height the columns are in the open hollow ball. -/
theorem mem_open_of_le (j : Fin m) {q : ℂ × ℂ} (hρ : ρ ≤ ‖q.1‖)
    (hq : ‖q.1‖ * ‖q.2‖ ≤ ρ * δ) : boxExtend φ (B j) q ∈ Φ '' openSqueezedHollow c ε 1 := by
  have h1 : (0 : ℝ) < ρ := zero_lt_one.trans_le hC.one_le
  refine (hB.mem_image_iff h hR j (hq.trans_lt hC.thin) ?_).2.2
    ⟨norm_pos_iff.1 (h1.trans_le hρ), hC.pos_of_le j q hρ hq⟩
  nlinarith [hC.thin, hC.one_le, mul_le_mul_of_nonneg_right (hC.one_le.trans hρ) (norm_nonneg q.2)]

/-- The flow carries the region backwards into its open version. -/
theorem flow_mem_openColumnRegion (hr : 0 < r) (hrδ : r ≤ δ) {x : W}
    (hx : x ∈ columnRegion φ Φ c ε B r ρ) {t : ℝ} (ht : t < 0) :
    φ t x ∈ openColumnRegion φ Φ c ε B r ρ := by
  rcases hx with hx | hx
  · exact Or.inl (hR.flow_mem_open h.isFlow.continuous h.isFlow.map_zero h.isFlow.map_add
      ⟨one_pos, le_rfl⟩ hx ht)
  obtain ⟨j, q, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hx
  have hqo := (hC.mem_boxOrbits h1 (h2.trans hrδ)).1
  rw [(hB.box j).flow_boxExtend h.isFlow hqo]
  have hn : ‖(boxFlow t q).2‖ = Real.exp t * ‖q.2‖ :=
    norm_smul_of_nonneg (Real.exp_pos _).le _
  rcases lt_or_ge ‖(boxFlow t q).1‖ ρ with hlt | hge
  · refine Or.inr (mem_iUnion.2 ⟨j, _, ⟨hlt, hn ▸ ?_⟩, rfl⟩)
    exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos t).le).trans_lt
      (mul_lt_of_lt_one_left hr (Real.exp_lt_one_iff.2 ht))
  · refine Or.inl (hC.mem_open_of_le h hR hB j hge ?_)
    have hn1 : ‖(boxFlow t q).1‖ = Real.exp (-t) * ‖q.1‖ :=
      norm_smul_of_nonneg (Real.exp_pos _).le _
    rw [hn, hn1, mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    exact mul_le_mul h1 (h2.trans hrδ) (norm_nonneg _) (zero_le_one.trans hC.one_le)

omit [T2Space W] in
/-- The region is compact. -/
theorem isCompact_columnRegion (hrδ : r ≤ δ) : IsCompact (columnRegion φ Φ c ε B r ρ) := by
  refine (hR.isCompact_image ⟨one_pos, le_rfl⟩).union (isCompact_iUnion fun j => ?_)
  have hS : {q : ℂ × ℂ | ‖q.1‖ ≤ ρ ∧ ‖q.2‖ ≤ r} = closedBall 0 ρ ×ˢ closedBall 0 r := by
    ext q
    simp
  exact (hS ▸ (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
    fun q hq => ((hB.box j).isLocalDiffeomorphAt_boxExtend h.isFlow
      (hC.mem_boxOrbits hq.1 (hq.2.trans hrδ)).1).contMDiffAt.continuousAt.continuousWithinAt

omit [T2Space W] in
/-- The open version is open. -/
theorem isOpen_openColumnRegion (hrδ : r ≤ δ) : IsOpen (openColumnRegion φ Φ c ε B r ρ) := by
  refine (hR.isOpen_image_open ⟨one_pos, le_rfl⟩).union (isOpen_iUnion fun j => ?_)
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨L, hL, he⟩ := (hB.box j).isLocalDiffeomorphAt_boxExtend h.isFlow
    (hC.mem_boxOrbits hq.1.le (hq.2.le.trans hrδ)).1
  refine mem_of_superset ((L.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (L.open_source.inter ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))) inter_subset_left).mem_nhds
        ⟨q, ⟨hL, hq⟩, (he hL).symm⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy.2, he hy.1⟩

/-- The closure of the complement of the region is the complement of its open version. -/
theorem closure_compl_columnRegion (hr : 0 < r) (hrδ : r ≤ δ) :
    closure (columnRegion φ Φ c ε B r ρ)ᶜ = (openColumnRegion φ Φ c ε B r ρ)ᶜ := by
  refine subset_antisymm (closure_minimal (compl_subset_compl.2 openColumnRegion_subset)
    (hC.isOpen_openColumnRegion h hR hB hrδ).isClosed_compl) fun x hx => ?_
  have hlim : Tendsto (fun t : ℝ => φ t x) (𝓝[>] 0) (𝓝 x) := by
    simpa [h.isFlow.map_zero] using ((show Continuous fun t : ℝ => φ t x from
      h.isFlow.continuous.comp (continuous_id.prodMk continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) hmem
  have := hC.flow_mem_openColumnRegion h hR hB hr hrδ hmem (neg_lt_zero.2 ht)
  rw [← h.isFlow.map_add, neg_add_cancel, h.isFlow.map_zero] at this
  exact hx this

omit [T2Space W] hB in
/-- The region is below the upper level. -/
theorem height_lt (hrδ : r ≤ δ) {x : W} (hx : x ∈ columnRegion φ Φ c ε B r ρ) : f x < b := by
  rcases hx with ⟨p, hp, rfl⟩ | hx
  · exact (hR.below p (hR.hollow_subset hp)).trans h.lt
  · obtain ⟨j, q, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hx
    exact hC.below j q h1 (h2.trans hrδ)

/-- An orbit whose limit at either end is below the upper level is eventually in the open
region. -/
theorem eventually_mem_openColumnRegion (hr : 0 < r) (hrδ : r ≤ δ) {l : Filter ℝ} {x q : W}
    (hq : IsCriticalPoint (𝓡 4) f q) (hqb : f q < b)
    (hlim : Tendsto (fun t => φ t x) l (𝓝 q)) :
    ∀ᶠ t in l, φ t x ∈ openColumnRegion φ Φ c ε B r ρ := by
  refine hlim.eventually ((hC.isOpen_openColumnRegion h hR hB hrδ).mem_nhds ?_)
  by_cases hqa : f q < a
  · obtain ⟨t, -, ht⟩ := hR.backward 1 ⟨one_pos, le_rfl⟩ q hqa.le
    exact Or.inl (h.isGradientLike.flow_eq_self h.isFlow hq t ▸ ht)
  · obtain ⟨i, hi⟩ := h.isCriticalPoint_iff.1 hq
    obtain rfl : i = 2 := by
      rcases lt_trichotomy i 2 with hi2 | hi2 | hi2
      · exact absurd (h.index_low q i hi (by omega)) hqa
      · exact hi2
      · exact absurd (h.index_high q i hi (by omega)) hqb.not_gt
    obtain ⟨j, rfl⟩ := (hB.centre q).1 hi
    refine Or.inr (mem_iUnion.2 ⟨j, 0, ⟨by simpa using zero_lt_one.trans_le hC.one_le,
      by simpa using hr⟩, (hB.box j).boxExtend_of_mem h.isFlow ?_ ?_⟩)
    · simp [boxOrbits]
    · simp [boxDomain]

/-- An orbit that does not end above the upper level stays in the open region. -/
theorem mem_openColumnRegion_of_tendsto (hr : 0 < r) (hrδ : r ≤ δ) {x q : W}
    (hq : IsCriticalPoint (𝓡 4) f q) (hqb : f q < b)
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 q)) : x ∈ openColumnRegion φ Φ c ε B r ρ := by
  obtain ⟨t, ht, ht0⟩ := ((hC.eventually_mem_openColumnRegion h hR hB hr hrδ hq hqb hlim).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have := hC.flow_mem_openColumnRegion h hR hB hr hrδ (openColumnRegion_subset ht)
    (neg_lt_zero.2 ht0)
  rwa [← h.isFlow.map_add, neg_add_cancel, h.isFlow.map_zero] at this

end IsColumns

end Kirby

end
