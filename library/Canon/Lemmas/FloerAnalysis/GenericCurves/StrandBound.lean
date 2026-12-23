/-
Bounds for the velocity of variations that come from a move of the points of the manifold.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Strand
import Canon.Lemmas.FloerAnalysis.TR.NearbySections

/-!
# A bound for the velocity of variations

When the variations of a disc come from a compact family of curves in the manifold, their velocity
in a chart family along the disc is bounded over the strip, since the chart family does not change
near the ends.

## Main results

* `FloerAnalysis.GenericCurves.exists_bound_fderiv`: compact families.
* `FloerAnalysis.GenericCurves.exists_bound_strandField`: variations that come from a smooth move of
  the points of a closed set.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis.TR
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}

omit [T2Space X] in
/-- The chart family does not depend on the time beyond `R`. -/
private theorem exists_time (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u)
    {q : ℝ × ℝ} (hq : q ∈ strip) : ∃ t ∈ Icc (-(R + 1)) (R + 1),
      Φ ((q.1, t), CR.rep ξ q) = stripForm u q ∧ ∀ z, (q, z) ∈ W → Ψ (q, z) = Ψ ((q.1, t), z) := by
  have hqV : (q, CR.rep ξ q) ∈ V := h.subset_source ⟨hq, hξ.mem_ball q⟩
  have hqu : Φ (q, CR.rep ξ q) = stripForm u q := (hξ.2 q hq).symm
  have hR := h.time_nonneg
  rcases lt_or_ge (R + 1) q.2 with hq2 | hq2
  · refine ⟨R + 1, ⟨by linarith, le_rfl⟩, ?_, fun z hz =>
      (h.inverse_static_pos (s := q.1) (t := q.2) hz (by linarith) (by linarith)).2.symm⟩
    rw [← hqu, (h.static_pos (q, CR.rep ξ q) (R + 1) hqV (by simp only; linarith)
      (by linarith)).2]
  rcases lt_or_ge q.2 (-(R + 1)) with hq3 | hq3
  · refine ⟨-(R + 1), ⟨le_rfl, by linarith⟩, ?_, fun z hz =>
      (h.inverse_static_neg (s := q.1) (t := q.2) hz (by linarith) (by linarith)).2.symm⟩
    rw [← hqu, (h.static_neg (q, CR.rep ξ q) (-(R + 1)) hqV (by simp only; linarith)
      (by linarith)).2]
  · exact ⟨q.2, ⟨hq3, hq2⟩, hqu, fun _ _ => rfl⟩

/-- **Compact families of curves** through the points of a disc have bounded velocities. -/
theorem exists_bound_fderiv {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold J ∞ N] (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u)
    {m : N → ℂ → X} {K : Set N}
    (hK : IsCompact K) (hm : ∀ n ∈ K, ContMDiffAt (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : N × ℂ => m a.1 a.2) (n, 0)) :
    ∃ C, ∀ q ∈ strip, ∀ n ∈ K, m n 0 = stripForm u q →
      ‖fderiv ℝ (fun z => Ψ (q, m n z)) 0‖ ≤ C := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  set B₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) ×ˢ closedBall 0 r
  have hB₀c : IsCompact B₀ := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall 0 r)
  have hB₀V : B₀ ⊆ V := fun b hb => h.subset_source
    ⟨⟨hb.1.1, mem_univ _⟩, closedBall_subset_ball hr hb.2⟩
  have hBc : IsCompact {a ∈ B₀ ×ˢ K | Φ a.1 = m a.2 0} := by
    have h1 : CompactSpace (B₀ ×ˢ K : Set (((ℝ × ℝ) × (Fin d → ℂ)) × N)) :=
      isCompact_iff_compactSpace.1 (hB₀c.prod hK)
    have h2 : ContinuousOn (fun n => m n 0) K := fun n hn => ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (g := fun a : N × ℂ => m a.1 a.2) (f := fun n : N => (n, (0 : ℂ)))
        (hm n hn).continuousAt (by fun_prop))
    have h3 : ContinuousOn (fun a : ((ℝ × ℝ) × (Fin d → ℂ)) × N => Φ a.1) (B₀ ×ˢ K) :=
      (h.contMDiffOn.continuousOn.mono hB₀V).comp continuousOn_fst fun a ha => ha.1
    have h4 : ContinuousOn (fun a : ((ℝ × ℝ) × (Fin d → ℂ)) × N => m a.2 0) (B₀ ×ˢ K) :=
      h2.comp continuousOn_snd fun a ha => ha.2
    convert (isClosed_eq h3.domRestrict h4.domRestrict).isCompact.image
      continuous_subtype_val using 1
    ext a
    refine ⟨fun ⟨ha, h5⟩ => ⟨⟨a, ha⟩, h5, rfl⟩, ?_⟩
    rintro ⟨⟨a, ha⟩, h5, rfl⟩
    exact ⟨ha, h5⟩
  have hH : ContinuousOn (fun a : ((ℝ × ℝ) × (Fin d → ℂ)) × N =>
      fderiv ℝ (fun z => Ψ (a.1.1, m a.2 z)) 0) {a ∈ B₀ ×ˢ K | Φ a.1 = m a.2 0} := by
    rintro ⟨b, n⟩ ⟨⟨hb, hn⟩, hbn⟩
    have h1 : (b.1, m n 0) ∈ W := by
      rw [← hbn]
      exact (h.left_inv b (hB₀V hb)).1
    have h2 : ContMDiffAt ((𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)).prod J).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
        (Function.uncurry fun (a : ((ℝ × ℝ) × (Fin d → ℂ)) × N) (z : ℂ) => Ψ (a.1.1, m a.2 z))
        ((b, n), 0) :=
      ContMDiffAt.comp (g := Ψ) ((b, n), (0 : ℂ))
        (h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds h1))
        ((contDiff_fst.contMDiff.contMDiffAt.comp _ (contMDiffAt_fst.comp _ contMDiffAt_fst)).prodMk
          ((hm n hn).comp ((b, n), (0 : ℂ))
            ((contMDiffAt_snd.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)))
    have h3 := (ContMDiffAt.mfderiv (m := 0) _ (fun _ => (0 : ℂ)) h2 contMDiffAt_const
      (by simp)).continuousAt
    simp only [mfderiv_eq_fderiv] at h3
    erw [inTangentCoordinates_model_space] at h3
    exact h3.continuousWithinAt
  obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn hH
  refine ⟨C, fun q hq n hn hnq => ?_⟩
  obtain ⟨t, ht, hΦ, hΨ⟩ := exists_time h hξ hq
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), Ψ (q, m n z) = Ψ ((q.1, t), m n z) := by
    have h2 : ContinuousAt (fun z => m n z) 0 :=
      ContinuousAt.comp (g := fun a : N × ℂ => m a.1 a.2) (f := fun z => (n, z))
        (hm n hn).continuousAt (by fun_prop)
    refine ((continuousAt_const.prodMk h2).eventually (h.isOpen_target.mem_nhds ?_)).mono
      fun z hz => hΨ _ hz
    simp only [hnq]
    exact (hξ.eq_inverse h hq).1
  rw [Filter.EventuallyEq.fderiv_eq h1]
  exact hC (((q.1, t), CR.rep ξ q), n)
    ⟨⟨⟨⟨hq.1, ht⟩, mem_closedBall_zero_iff.2 (hle q)⟩, hn⟩, hΦ.trans hnq.symm⟩

/-- Where the variations of a disc come from a smooth move of the points of a closed set their
velocity is bounded. -/
theorem exists_bound_strandField (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {m : ℂ → X → X} {K : Set X} (hK : IsClosed K)
    (hm0 : ∀ s ∈ K, m 0 s = s)
    (hm : ∀ s ∈ K, ContMDiffAt (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : X × ℂ => m a.2 a.1) (s, 0)) :
    ∃ C, ∀ q ∈ strip, stripForm u q ∈ K →
      ‖strandField Ψ (fun q z => m z (stripForm u q)) q‖ ≤ C := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  set B₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) ×ˢ closedBall 0 r
  have hB₀c : IsCompact B₀ := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall 0 r)
  have hB₀V : B₀ ⊆ V := fun b hb => h.subset_source
    ⟨⟨hb.1.1, mem_univ _⟩, closedBall_subset_ball hr hb.2⟩
  have hBc : IsCompact (B₀ ∩ Φ ⁻¹' K) := hB₀c.of_isClosed_subset
    ((h.contMDiffOn.continuousOn.mono hB₀V).preimage_isClosed_of_isClosed hB₀c.isClosed hK)
    inter_subset_left
  obtain ⟨C, hC⟩ := exists_bound_fderiv h hξ (m := fun b z => m z (Φ b)) hBc fun b hb =>
    (hm _ hb.2).comp (b, (0 : ℂ)) (((h.contMDiffOn.contMDiffAt
      (h.isOpen_source.mem_nhds (hB₀V hb.1))).comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  refine ⟨C, fun q hq hqK => ?_⟩
  obtain ⟨t, ht, hΦ, -⟩ := exists_time h hξ hq
  have h1 := hC q hq ((q.1, t), CR.rep ξ q) ⟨⟨⟨hq.1, ht⟩, mem_closedBall_zero_iff.2 (hle q)⟩, by
    rwa [mem_preimage, hΦ]⟩ (by rw [hΦ, hm0 _ hqK])
  simp only [hΦ] at h1
  exact h1

end FloerAnalysis.GenericCurves
