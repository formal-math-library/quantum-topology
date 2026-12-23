/-
Limits of disks in one piece.
-/
import Canon.Lemmas.FloerAnalysis.TR.Pieces

/-!
# Limits of disks in one piece

If the strip forms of Whitney disks in the piece of level `K`, read in the embedding `e`, converge
locally uniformly on the strip with their gradients, then the disks converge uniformly on the
closed disk to a Whitney disk of the same piece: the exponential bounds hold the ends.

## Main results

* `FloerAnalysis.exists_pieceDisk_limit`
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Limits in a piece.**  Whitney disks of one piece whose strip forms converge locally
uniformly with their gradients converge uniformly to a Whitney disk of the piece. -/
theorem exists_pieceDisk_limit {e : X → W} (he : IsClosedEmbedding e) {T₁ T₀ : Set X}
    (h₁ : IsClosed T₁) (h₀ : IsClosed T₀) {x y : X} (hx : x ∈ T₁ ∩ T₀) (hy : y ∈ T₁ ∩ T₀)
    {K : ℝ} (hK : 0 < K) {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hW : ∀ n, HeegaardFloer.IsWhitneyDisk T₁ T₀ x y (u n))
    (hu : ∀ n, IsPieceDisk e x y K (u n)) {g : ℝ × ℝ → W}
    (hg : TendstoLocallyUniformlyOn (fun n => e ∘ stripForm (u n)) g atTop
      (Icc (0 : ℝ) 1 ×ˢ univ))
    (hdg : TendstoLocallyUniformlyOn
      (fun n => fderivWithin ℝ (e ∘ stripForm (u n)) (Icc (0 : ℝ) 1 ×ˢ univ))
      (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ univ)) atTop (Icc (0 : ℝ) 1 ×ˢ univ)) :
    ∃ v : C(closedBall (0 : ℂ) 1, X), HeegaardFloer.IsWhitneyDisk T₁ T₀ x y v ∧
      Tendsto u atTop (𝓝 v) ∧ IsPieceDisk e x y K v ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, e (stripForm v z) = g z := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hgc : ContinuousOn g S := hg.continuousOn (Eventually.of_forall fun n =>
    he.continuous.comp_continuousOn (StripDisc.continuousOn_stripForm (u n))).frequently
  have hpt : ∀ z ∈ S, Tendsto (fun n => e (stripForm (u n) z)) atTop (𝓝 (g z)) :=
    fun z hz => hg.tendsto_at hz
  have hrange : ∀ z ∈ S, g z ∈ range e := fun z hz =>
    he.isClosed_range.mem_of_tendsto (hpt z hz) (Eventually.of_forall fun n => mem_range_self _)
  have : Nonempty X := ⟨x⟩
  set w : ℝ × ℝ → X := fun z => Function.invFun e (g z) with hw
  have hew : ∀ z ∈ S, e (w z) = g z := fun z hz => Function.invFun_eq (hrange z hz)
  have hwc : ContinuousOn w S :=
    he.isInducing.continuousOn_iff.2 (hgc.congr fun z hz => hew z hz)
  have hedge : ∀ (T : Set X), IsClosed T → ∀ z ∈ S, (∀ n, stripForm (u n) z ∈ T) → w z ∈ T := by
    intro T hT z hz h
    obtain ⟨p, hp, hpe⟩ := (he.isClosedMap _ hT).mem_of_tendsto (hpt z hz)
      (Eventually.of_forall fun n => ⟨_, h n, rfl⟩)
    rwa [← he.injective (hpe.trans (hew z hz).symm)]
  have hS0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ S := fun t => ⟨by simp, trivial⟩
  have hS1 : ∀ t : ℝ, ((1 : ℝ), t) ∈ S := fun t => ⟨by simp, trivial⟩
  have hleft : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (0 : ℝ),
      dist (g z) (e x) ≤ K * Real.exp (z.2 / K) := fun z hz =>
    le_of_tendsto ((hpt z ⟨hz.1, trivial⟩).dist tendsto_const_nhds)
      (Eventually.of_forall fun n => (hu n).dist_left_le z hz)
  have hright : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ),
      dist (g z) (e y) ≤ K * Real.exp (-z.2 / K) := fun z hz =>
    le_of_tendsto ((hpt z ⟨hz.1, trivial⟩).dist tendsto_const_nhds)
      (Eventually.of_forall fun n => (hu n).dist_right_le z hz)
  have htail : ∀ ε > 0, ∃ R : ℝ, 0 ≤ R ∧ ∀ a ≥ R, K * Real.exp (-a / K) < ε := by
    intro ε hε
    have : Tendsto (fun a : ℝ => K * Real.exp (-a / K)) atTop (𝓝 0) := by
      simpa [neg_div] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hK)).const_mul K
    obtain ⟨R, hR⟩ := eventually_atTop.1 (this.eventually (Iio_mem_nhds hε))
    exact ⟨max R 0, le_max_right _ _, fun a ha => hR a ((le_max_left _ _).trans ha)⟩
  obtain ⟨v, hv, hvw⟩ := exists_whitneyDisk_of_strip he.isInducing hx hy hwc
    (fun t => hedge T₀ h₀ _ (hS0 t) fun n => StripDisc.stripForm_mem_of_zero (hW n) t)
    (fun t => hedge T₁ h₁ _ (hS1 t) fun n => StripDisc.stripForm_mem_of_one (hW n) t)
    (fun ε hε => by
      obtain ⟨R, hR0, hR⟩ := htail ε hε
      refine ⟨R, fun z hz => ?_⟩
      rw [hew z ⟨hz.1, trivial⟩]
      have h : z.2 ≤ -R := hz.2
      have h' := hR (-z.2) (by linarith)
      rw [neg_neg] at h'
      exact (hleft z ⟨hz.1, h.trans (neg_nonpos.2 hR0)⟩).trans_lt h')
    (fun ε hε => by
      obtain ⟨R, hR0, hR⟩ := htail ε hε
      refine ⟨R, fun z hz => ?_⟩
      rw [hew z ⟨hz.1, trivial⟩]
      exact (hright z ⟨hz.1, hR0.trans hz.2⟩).trans_lt (hR z.2 hz.2))
  have hev : ∀ z ∈ S, e (stripForm v z) = g z := fun z hz => by rw [hvw z hz, hew z hz]
  have hlim : Tendsto u atTop (𝓝 v) := by
    refine (tendsto_iff_forall_dist_stripForm he.isInducing).2 fun ε hε => ?_
    obtain ⟨R, hR0, hR⟩ := htail (ε / 2) (half_pos hε)
    have hmid : ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R,
        dist (g z) (e (stripForm (u n) z)) < ε :=
      Metric.tendstoUniformlyOn_iff.1
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
          (isCompact_Icc.prod isCompact_Icc)).1 (hg.mono (prod_mono_right (subset_univ _)))) ε hε
    filter_upwards [hmid] with n hn z hz
    rw [hev z hz, dist_comm]
    rcases le_or_gt R z.2 with h | h
    · calc dist (g z) (e (stripForm (u n) z))
          ≤ dist (g z) (e y) + dist (e (stripForm (u n) z)) (e y) := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add
            ((hright z ⟨hz.1, hR0.trans h⟩).trans_lt (hR _ h))
            (((hu n).dist_right_le z ⟨hz.1, hR0.trans h⟩).trans_lt (hR _ h))
        _ = ε := add_halves ε
    rcases le_or_gt z.2 (-R) with h' | h'
    · have hb : K * Real.exp (z.2 / K) < ε / 2 := by
        simpa using hR (-z.2) (by linarith)
      have hz' : z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (0 : ℝ) := ⟨hz.1, h'.trans (neg_nonpos.2 hR0)⟩
      calc dist (g z) (e (stripForm (u n) z))
          ≤ dist (g z) (e x) + dist (e (stripForm (u n) z)) (e x) := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add ((hleft z hz').trans_lt hb)
            (((hu n).dist_left_le z hz').trans_lt hb)
        _ = ε := add_halves ε
    · exact hn z ⟨hz.1, h'.le, h.le⟩
  refine ⟨v, hv, hlim, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, ?_⟩, hev⟩
  · rw [fderivWithin_congr (f₁ := e ∘ stripForm v) (fun p hp => hev p hp) (hev z hz)]
    exact le_of_tendsto (hdg.tendsto_at hz).norm
      (Eventually.of_forall fun n => (hu n).norm_fderiv_le z hz)
  · rw [hev z ⟨hz.1, trivial⟩]
    exact hleft z hz
  · rw [hev z ⟨hz.1, trivial⟩]
    exact hright z hz
  · choose p hp using fun n => (hu n).exists_far
    obtain ⟨q, -, φ, hφ, hq⟩ := isCompact_univ.tendsto_subseq (x := p) fun n => mem_univ (p n)
    refine ⟨q, ge_of_tendsto (x := atTop) (f := fun n => dist (e (u (φ n) (p (φ n)))) (e x)) ?_
      (Eventually.of_forall fun n => hp (φ n))⟩
    exact ((he.continuous.tendsto _).comp ((continuous_eval.tendsto (v, q)).comp
      ((hlim.comp hφ.tendsto_atTop).prodMk_nhds hq))).dist tendsto_const_nhds

end FloerAnalysis
