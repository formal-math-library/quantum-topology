/-
The maximum principle on parts of a compact Riemann surface.
-/
import Canon.Lemmas.BareCurves.Sheets.Embedding

/-!
# The maximum principle on parts of a surface

## Main definition

* `BareCurves.Sheets.IsSubAt s p`: the function `s` is continuous near `p` and subharmonic at `p`.

## Main results

* `BareCurves.Sheets.le_zero_of_frontier`: the maximum principle on an open set.
* `BareCurves.Sheets.le_zero_off`: the maximum principle off a small set.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] {s s' : S → ℝ} {p : S}

/-- The function `s` is continuous near `p` and subharmonic at `p`. -/
structure IsSubAt (s : S → ℝ) (p : S) : Prop where
  continuousAt : ∀ᶠ q in 𝓝 p, ContinuousAt s q
  isSubmean : IsSubmean s p

theorem isSubAt_const (a : ℝ) : IsSubAt (fun _ : S => a) p :=
  ⟨Eventually.of_forall fun _ => continuousAt_const, isSubmean_const a⟩

namespace IsSubAt

theorem add (h : IsSubAt s p) (h' : IsSubAt s' p) : IsSubAt (fun q => s q + s' q) p :=
  ⟨(h.1.and h'.1).mono fun _ hq => hq.1.add hq.2, h.2.add h'.2 h.1 h'.1⟩

theorem of_le (h : IsSubAt s p) (hs' : ∀ᶠ q in 𝓝 p, ContinuousAt s' q)
    (hle : ∀ᶠ q in 𝓝 p, s q ≤ s' q) (hp : s' p ≤ s p) : IsSubAt s' p :=
  ⟨hs', h.2.of_le h.1 hs' hle hp⟩

theorem congr (h : IsSubAt s p) (h' : s =ᶠ[𝓝 p] s') : IsSubAt s' p :=
  h.of_le ((h.1.and h'.eventually_nhds).mono fun _ hq => hq.1.congr hq.2)
    (h'.mono fun _ hq => hq.le) h'.self_of_nhds.ge

theorem const_mul (h : IsSubAt s p) {a : ℝ} (ha : 0 ≤ a) : IsSubAt (fun q => a * s q) p := by
  refine ⟨h.1.mono fun _ hq => continuousAt_const.mul hq, ?_⟩
  rintro γ hγ rfl
  filter_upwards [h.2 γ hγ rfl] with r h1
  have h2 := Real.circleAverage_smul (a := a) (f := s ∘ γ) (c := 0) (R := r)
  have h3 : (fun q => a * s q) ∘ γ = a • (s ∘ γ) := rfl
  rw [h3, h2]
  exact mul_le_mul_of_nonneg_left h1 ha

/-- A subharmonic function composed with a holomorphic embedding is subharmonic. -/
theorem comp [BorderedRiemannSurface S] {O : Opens S} {ψ : S → T}
    (hψ : IsOpenEmbedding fun p : O => ψ p) (hψ' : IsHolomorphic fun p : O => ψ p) {s : T → ℝ}
    (h : IsSubAt s (ψ p)) (hp : p ∈ O) : IsSubAt (fun q => s (ψ q)) p := by
  refine ⟨?_, h.2.comp hψ hψ' hp⟩
  have hψc : ContinuousOn ψ O := continuousOn_iff_continuous_domRestrict.2 hψ.continuous
  have hO := O.isOpen.mem_nhds hp
  filter_upwards [(hψc.continuousAt hO).eventually h.1, O.isOpen.mem_nhds hp] with q hq hqO
  exact hq.comp (hψc.continuousAt (O.isOpen.mem_nhds hqO))

end IsSubAt

variable [BorderedRiemannSurface S] [CompactSpace S] {D : S → ℝ}

/-- **The maximum principle on an open set.** -/
theorem le_zero_of_frontier {N : Set S} (hN : IsOpen N) (hD : ContinuousOn D (closure N))
    (hfr : ∀ p ∈ frontier N, D p ≤ 0)
    (hs : ∀ p ∈ N, 0 < D p → p ∈ (𝓡∂ 2).interior S ∧ IsSubAt D p)
    (hc : ∀ p ∈ N, ∃ q ∈ connectedComponent p, q ∈ N → D q ≤ 0) (hp : p ∈ closure N) :
    D p ≤ 0 := by
  classical
  let t : S → ℝ := N.indicator fun q => max (D q) 0
  have ht1 {q : S} (hq : q ∈ N) : t q = max (D q) 0 := indicator_of_mem hq _
  have ht2 {q : S} (hq : q ∉ N) : t q = 0 := indicator_of_notMem hq _
  have ht0 (q : S) : 0 ≤ t q := indicator_nonneg (fun y _ => le_max_right _ _) q
  have htc : Continuous t := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hq : q ∈ N
    · have h1 : ContinuousAt D q := (hD q (subset_closure hq)).continuousAt
        (mem_of_superset (hN.mem_nhds hq) subset_closure)
      exact ContinuousAt.congr (h1.max continuousAt_const)
        (mem_of_superset (hN.mem_nhds hq) fun y hy => (ht1 hy).symm)
    by_cases hq' : q ∈ closure N
    · have h1 : D q ≤ 0 := hfr q ⟨hq', fun h => hq (interior_subset h)⟩
      rw [ContinuousAt, ht2 hq, Metric.tendsto_nhds]
      intro ε hε
      have h2 := (hD q hq').eventually (gt_mem_nhds (h1.trans_lt hε))
      filter_upwards [eventually_nhdsWithin_iff.1 h2] with y hy
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ht0 y)]
      by_cases hyN : y ∈ N
      · rw [ht1 hyN]
        exact max_lt (hy (subset_closure hyN)) hε
      · rwa [ht2 hyN]
    · exact (continuousAt_const (y := (0 : ℝ))).congr (mem_of_superset
        (isClosed_closure.isOpen_compl.mem_nhds hq') fun y hy =>
          (ht2 fun h => hy (subset_closure h)).symm)
  have hle {q : S} : t q ≤ 0 := by
    refine le_zero_of_isSubmean htc (fun q hq => ?_) (fun q => ?_) q
    · have hqN : q ∈ N := by
        by_contra h
        exact hq.ne' (ht2 h)
      have hqD : 0 < D q := by
        rw [ht1 hqN] at hq
        exact (lt_max_iff.1 hq).resolve_right (lt_irrefl _)
      obtain ⟨h1, h2⟩ := hs q hqN hqD
      refine ⟨h1, (h2.of_le (s' := t) (Eventually.of_forall fun y => htc.continuousAt)
        (mem_of_superset (hN.mem_nhds hqN) fun y hy => ?_) ?_).2⟩
      · show D y ≤ t y
        rw [ht1 hy]
        exact le_max_left _ _
      · rw [ht1 hqN]
        exact max_le le_rfl hqD.le
    · by_cases hqN : q ∈ N
      · obtain ⟨y, hy, hy'⟩ := hc q hqN
        refine ⟨y, hy, ?_⟩
        by_cases h : y ∈ N
        · exact (ht1 h).trans_le (max_le (hy' h) le_rfl)
        · exact (ht2 h).le
      · exact ⟨q, mem_connectedComponent, (ht2 hqN).le⟩
  by_cases hpN : p ∈ N
  · exact (le_max_left _ _).trans ((ht1 hpN).symm.trans_le hle)
  · exact hfr p ⟨hp, fun h => hpN (interior_subset h)⟩

/-- **The maximum principle off a small set** `W`, near which there is nothing to prove, and off a
closed set `C`. -/
theorem le_zero_off {W W₁ C : Set S} (hW₁ : IsOpen W₁) (hW : closure W ⊆ W₁) (hC : IsClosed C)
    (h1 : ∀ p ∈ W₁ \ W, D p ≤ 0) (h2 : ∀ p ∈ frontier C, D p ≤ 0)
    (hD : ∀ p ∉ closure W, p ∉ interior C → ContinuousAt D p)
    (hs : ∀ p ∉ W₁, p ∉ C → 0 < D p → p ∈ (𝓡∂ 2).interior S ∧ IsSubAt D p)
    (hc : ∀ p, ∃ q ∈ connectedComponent p, q ∉ W → q ∉ C → D q ≤ 0) (hp : p ∉ W)
    (hp' : p ∉ interior C) : D p ≤ 0 := by
  obtain ⟨W₂, hW₂, h3, h4⟩ := normal_exists_closure_subset isClosed_closure hW₁ hW
  by_cases hp2 : p ∈ closure W₂
  · exact h1 p ⟨h4 hp2, hp⟩
  by_cases hpC : p ∈ C
  · exact h2 p ⟨subset_closure hpC, hp'⟩
  have hW' {q : S} (h : q ∉ closure W₂) : q ∉ W := fun hq => h (subset_closure (h3
    (subset_closure hq)))
  have hcl : closure (closure W₂ ∪ C)ᶜ ⊆ W₂ᶜ ∩ (interior C)ᶜ := by
    refine closure_minimal ?_ (hW₂.isClosed_compl.inter isOpen_interior.isClosed_compl)
    exact fun q hq => ⟨fun h => hq (Or.inl (subset_closure h)), fun h =>
      hq (Or.inr (interior_subset h))⟩
  refine le_zero_of_frontier (isClosed_closure.union hC).isOpen_compl (fun q hq => (hD q (fun h =>
    (hcl hq).1 (h3 h)) (hcl hq).2).continuousWithinAt) (fun q hq => ?_) (fun q hq hqD => ?_)
    (fun q hq => ?_) (subset_closure (by simp [hp2, hpC]))
  · rw [frontier_compl] at hq
    rcases frontier_union_subset _ _ hq with h | h
    · refine h1 q ⟨h4 (isClosed_closure.frontier_subset h.1), fun hqW => ?_⟩
      have h5 : q ∈ W₂ᶜ := closure_minimal (compl_subset_compl.2 subset_closure)
        hW₂.isClosed_compl (frontier_compl (closure W₂) ▸ h.1 : q ∈ frontier (closure W₂)ᶜ).1
      exact h5 (h3 (subset_closure hqW))
    · exact h2 q h.2
  · rw [mem_compl_iff, mem_union, not_or] at hq
    by_cases h5 : q ∈ W₁
    · exact absurd hqD (h1 q ⟨h5, hW' hq.1⟩).not_gt
    · exact hs q h5 hq.2 hqD
  · obtain ⟨y, hy, hy'⟩ := hc q
    refine ⟨y, hy, fun h => ?_⟩
    rw [mem_compl_iff, mem_union, not_or] at h
    exact hy' (hW' h.1) h.2

end BareCurves.Sheets
