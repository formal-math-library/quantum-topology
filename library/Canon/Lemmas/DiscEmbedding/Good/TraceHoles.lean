import Canon.Lemmas.DiscEmbedding.Good.TraceConnected

/-!
# Parallels in the holes of a disc

In each hole of a planar disc the disc there is replaced by a parallel, which sinks to the disc
in a thin band.

## Main results

* `DiscEmbedding.exists_parallelHoles`: the new disc.
-/

open Set Metric Function Filter
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] {ι κ : Type*} [Finite κ]

/-- **Parallels in the holes.** A disc which in the holes is the discs `q i (·, 0)` changes to
one which in the hole `k` is the disc at a height between `0` and `v k`, equal to `v k` where the
chart is at most `1 - δ`. -/
theorem exists_parallelHoles {h : κ → Hole ι} (hgood : ∀ k, (h k).IsGood)
    (hdisj : Pairwise fun k l => Disjoint (h k).region (h l).region) {q : ι → ℂ × ℂ → M} {θ : ℝ}
    (hq : ∀ i, ContinuousOn (q i) (closedBall 0 1 ×ˢ closedBall 0 θ)) {f : ℂ → M}
    (hf : Continuous f) (hfq : ∀ k, ∀ x ∈ (h k).region, f x = q (h k).index ((h k).chart x, 0))
    {v : κ → ℂ} (hv : ∀ k, ‖v k‖ ≤ θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℂ → M, Continuous g ∧ (∀ x, (∀ k, x ∉ (h k).region) → g x = f x) ∧
      (∀ k, ∀ x ∈ (h k).region, ∃ w : ℂ, ‖w‖ ≤ θ ∧ g x = q (h k).index ((h k).chart x, w)) ∧
      ∀ k, ∀ x ∈ (h k).core δ, g x = q (h k).index ((h k).chart x, v k) := by
  classical
  set β : ℂ → ℝ := fun y => max 0 (min 1 ((1 - ‖y‖) / δ)) with hβdef
  have hβc : Continuous β := by fun_prop
  have hβ : ∀ y (k : κ), ‖(β y : ℂ) * v k‖ ≤ θ := fun y k => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _))).trans (hv k)
  set g : ℂ → M := fun x => if hx : ∃ k, x ∈ (h k).region
    then q (h hx.choose).index ((h hx.choose).chart x,
      (β ((h hx.choose).chart x) : ℂ) * v hx.choose)
    else f x with hg
  have hgk : ∀ k, ∀ x ∈ (h k).region,
      g x = q (h k).index ((h k).chart x, (β ((h k).chart x) : ℂ) * v k) := fun k x hx => by
    have hx' : ∃ k, x ∈ (h k).region := ⟨k, hx⟩
    simp only [hg, dif_pos hx']
    have : hx'.choose = k := by
      by_contra hne
      exact (hdisj hne).le_bot ⟨hx'.choose_spec, hx⟩
    rw [this]
  have hout : ∀ x, (∀ k, x ∉ (h k).region) → g x = f x := fun x hx => by
    simp only [hg, dif_neg (not_exists.2 hx)]
  refine ⟨g, continuous_iff_continuousAt.2 fun x => ?_, hout,
    fun k x hx => ⟨_, hβ _ k, hgk k x hx⟩, fun k x hx => ?_⟩
  swap
  · have h1 : β ((h k).chart x) = 1 := by
      simp only [hβdef]
      rw [min_eq_left, max_eq_right zero_le_one]
      rw [le_div_iff₀ hδ]
      linarith [mem_closedBall_zero_iff.1 hx.2]
    rw [hgk k x hx.1, h1, Complex.ofReal_one, one_mul]
  have hqk : ∀ k y, y ∈ (h k).region → ((h k).chart y, (β ((h k).chart y) : ℂ) * v k) ∈
      closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) θ := fun k y hy =>
    ⟨(hgood k).bijOn.mapsTo hy, mem_closedBall_zero_iff.2 (hβ _ k)⟩
  have hcont : ∀ k, ContinuousOn
      (fun y => q (h k).index ((h k).chart y, (β ((h k).chart y) : ℂ) * v k)) (h k).region :=
    fun k => (hq _).comp ((hgood k).contDiff.continuous.prodMk ((Complex.continuous_ofReal.comp
      (hβc.comp (hgood k).contDiff.continuous)).mul continuous_const)).continuousOn (hqk k)
  by_cases hin : ∃ k, x ∈ (h k).region ∩ (h k).chart ⁻¹' ball 0 1
  · obtain ⟨k, hk⟩ := hin
    have hn := ((hgood k).isOpen_inter le_rfl).mem_nhds hk
    refine ((hcont k).continuousAt (Filter.mem_of_superset hn inter_subset_left)).congr ?_
    filter_upwards [hn] with y hy using (hgk k y hy.1).symm
  -- elsewhere the height is zero
  have hedge : ∀ k, x ∈ (h k).region →
      q (h k).index ((h k).chart x, (β ((h k).chart x) : ℂ) * v k) = f x := fun k hk => by
    have h1 : β ((h k).chart x) = 0 := by
      have h1 : 1 ≤ ‖(h k).chart x‖ := not_lt.1 fun hlt => hin ⟨k, hk, mem_ball_zero_iff.2 hlt⟩
      have h2 : (1 - ‖(h k).chart x‖) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      simp only [hβdef]
      rw [max_eq_left ((min_le_right _ _).trans h2)]
    rw [h1, Complex.ofReal_zero, zero_mul, hfq k x hk]
  have hgx : g x = f x := by
    by_cases hk : ∃ k, x ∈ (h k).region
    · obtain ⟨k, hk⟩ := hk
      rw [hgk k x hk, hedge k hk]
    · exact hout x (not_exists.1 hk)
  rw [ContinuousAt, hgx, tendsto_def]
  intro O hO
  have h1 : ∀ k, ∀ᶠ y in 𝓝 x, y ∈ (h k).region → g y ∈ O := fun k => by
    by_cases hk : x ∈ (h k).region
    · have h2 := (hcont k x hk).preimage_mem_nhdsWithin (t := O) (by rwa [hedge k hk])
      filter_upwards [eventually_nhdsWithin_iff.1 h2] with y hy hyk
      rw [hgk k y hyk]
      exact hy hyk
    · filter_upwards [(hgood k).isCompact_region.isClosed.isOpen_compl.mem_nhds hk] with y hy hyk
      exact absurd hyk hy
  filter_upwards [eventually_all.2 h1, hf.continuousAt.preimage_mem_nhds hO] with y hy hyf
  by_cases hk : ∃ k, y ∈ (h k).region
  · obtain ⟨k, hk⟩ := hk
    exact hy k hk
  · show g y ∈ O
    rw [hout y (not_exists.1 hk)]
    exact hyf

end DiscEmbedding
