/-
The bands of a boundary tangle are made vertical near the ends and thin enough to miss a closed
set off their cores.
-/
import Canon.Lemmas.Skein.EndNormal.Main

/-!
# Narrow bands with vertical ends off a closed set

The cores of a boundary tangle are kept, the bands are made vertical ribbons near the ends
(`Skein.IsTangleParam.exists_isotopicB_verticalEnds_cores`) and then narrowed by one factor: a
closed set which misses some of the cores then misses these bands.

## Main results

* `Skein.IsTangleParam.exists_isotopicB_verticalEnds_disjoint`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Skein.KRel

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

namespace IntervalMain

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- A band whose core over `[0, 1]` misses a closed set misses it after a small narrowing. -/
theorem eventually_forall_notMem_thin {T : Set ℝ} {b : ℝ × ℝ → S × ℝ}
    (hb : ContinuousOn b (T ×ˢ Icc (-1 : ℝ) 1)) (hT : Icc (0 : ℝ) 1 ⊆ T)
    {K : Set (S × ℝ)} (hK : IsClosed K) (hcore : ∀ t ∈ Icc (0 : ℝ) 1, b (t, 0) ∉ K) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      ε * s ∈ Icc (-1 : ℝ) 1 → b (t, ε * s) ∉ K := by
  have hN : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), q),
      z.2.1 ∈ Icc (0 : ℝ) 1 → z.1 * z.2.2 ∈ Icc (-1 : ℝ) 1 → b (z.2.1, z.1 * z.2.2) ∉ K := by
    intro q hq
    have hmem : ((q.1, 0) : ℝ × ℝ) ∈ T ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hT hq.1, by norm_num, by norm_num⟩
    have h1 : ∀ᶠ p in 𝓝[T ×ˢ Icc (-1 : ℝ) 1] ((q.1, 0) : ℝ × ℝ), b p ∈ Kᶜ :=
      (hb _ hmem).eventually (hK.isOpen_compl.mem_nhds (hcore q.1 hq.1))
    rw [eventually_nhdsWithin_iff] at h1
    have hg : Tendsto (fun z : ℝ × ℝ × ℝ => ((z.2.1, z.1 * z.2.2) : ℝ × ℝ)) (𝓝 ((0 : ℝ), q))
        (𝓝 ((q.1, 0) : ℝ × ℝ)) := by
      have hc : Continuous fun z : ℝ × ℝ × ℝ => ((z.2.1, z.1 * z.2.2) : ℝ × ℝ) := by fun_prop
      simpa using hc.tendsto ((0 : ℝ), q)
    filter_upwards [hg.eventually h1] with z hz ht hs using hz ⟨hT ht, hs⟩
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      q.1 ∈ Icc (0 : ℝ) 1 → ε * q.2 ∈ Icc (-1 : ℝ) 1 → b (q.1, ε * q.2) ∉ K :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun ε (q : ℝ × ℝ) =>
        q.1 ∈ Icc (0 : ℝ) 1 → ε * q.2 ∈ Icc (-1 : ℝ) 1 → b (q.1, ε * q.2) ∉ K) hN
  filter_upwards [h] with ε hε t ht s hs hεs using hε (t, s) ⟨ht, hs⟩ ht hεs

end IntervalMain

open IntervalMain in
/-- **Narrow vertical ends off a closed set.**  A boundary tangle is isotopic to one with the
same cores whose bands with ends are vertical ribbons of one half-height near the ends, and whose
bands miss a closed set `K`, apart from the bands with ends in `P` whose cores may meet `K`. -/
theorem IsTangleParam.exists_isotopicB_verticalEnds_disjoint
    (hp : IsTangleParam I (I.boundary S) c a) (P : Set (Fin m)) {K : Set (S × ℝ)}
    (hK : IsClosed K) (hc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, c i (t, 0) ∉ K)
    (ha : ∀ k, k ∉ P → ∀ t ∈ Icc (0 : ℝ) 1, a k (t, 0) ∉ K) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
      (h' : IsTangleParam I (I.boundary S) c' a') (ρ w : ℝ), 0 < ρ ∧ 0 < w ∧ w ≤ 1 / 4 ∧
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
      (∀ k t, a' k (t, 0) = a k (t, 0)) ∧ (∀ k e, KRel.IsRibbonEnd ρ (a' k) e w) ∧
      (∀ i, Disjoint (c' i '' (univ ×ˢ Icc (-1) 1)) K) ∧
      ∀ k, k ∉ P → Disjoint (a' k '' bandRect) K := by
  obtain ⟨c', a', h', ρ, w, hρ, hw, hw4, hiso, hcc, hac, hrib⟩ :=
    hp.exists_isotopicB_verticalEnds_cores
  -- one factor
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      ε * s ∈ Icc (-1 : ℝ) 1 → c' i (t, ε * s) ∉ K) ∧
      ∀ k, k ∉ P → ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
        ε * s ∈ Icc (-1 : ℝ) 1 → a' k (t, ε * s) ∉ K := by
    refine (eventually_all.2 fun i => eventually_forall_notMem_thin (T := univ)
      ((h'.1.1.1 i).continuous.continuousOn) (subset_univ _) hK fun t ht => by
        rw [hcc]; exact hc i t ht).and (eventually_all.2 fun k => ?_)
    by_cases hk : k ∈ P
    · exact Eventually.of_forall fun ε h => absurd hk h
    · exact (eventually_forall_notMem_thin (T := Icc (0 : ℝ) 1) (h'.1.2.1 k).continuousOn
        Subset.rfl hK fun t ht => by rw [hac]; exact ha k hk t ht).mono fun ε h _ => h
  obtain ⟨ε, hε, hε1, hcε, haε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
        ε * s ∈ Icc (-1 : ℝ) 1 → c' i (t, ε * s) ∉ K) ∧
      ∀ k, k ∉ P → ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
        ε * s ∈ Icc (-1 : ℝ) 1 → a' k (t, ε * s) ∉ K := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, min_le_right _ _, hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hδ) one_pos)]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hmul : ∀ s ∈ Icc (-1 : ℝ) 1, ε * s ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have h'' := h'.thinBand hε hε1
  refine ⟨_, _, h'', ρ * ε, w, mul_pos hρ hε, hw, hw4, fun σ => ?_, fun k t => ?_,
    fun k e τ hτ s => ?_, fun i => ?_, fun k hk => ?_⟩
  · exact (hiso σ).trans (h'.isotopicB_thinBand σ hε hε1 rfl rfl)
  · rw [thinBand_apply, mul_zero, hac]
  · have ht : fromEnd e τ ∈ Icc (0 : ℝ) 1 := fromEnd_mem_Icc e ⟨hτ.1, by linarith [hτ.2]⟩
    have hn : fromEnd e τ ≤ w ∨ 1 - w ≤ fromEnd e τ := by
      cases e
      · exact Or.inl hτ.2
      · exact Or.inr (by simp only [fromEnd_true]; linarith [hτ.2])
    rw [thinBand_apply, thinBand_apply, mul_zero, hrib k _ ht hn (ε * s), hac]
    exact Prod.ext rfl (by show _ + ρ * (ε * s) = _ + ρ * ε * s; ring)
  · rw [disjoint_left]
    rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    rw [thinBand_apply]
    have hper : c' i (t, ε * s) = c' i (Int.fract t, ε * s) := by
      have h := apply_add_int_of_periodic (h'.1.1.2.1 i) ⌊t⌋ (Int.fract t) (ε * s)
      rwa [Int.fract_add_floor] at h
    rw [hper]
    exact hcε i _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ s hs (hmul s hs)
  · rw [disjoint_left]
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    rw [thinBand_apply]
    exact haε k hk t ht s hs (hmul s hs)

end Skein
