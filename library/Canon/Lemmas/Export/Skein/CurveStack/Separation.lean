/-
Self-crossings in a family of arcs.
-/
import Canon.Lemmas.Export.Skein.BoundaryPush.Family
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Self-crossings in a family of arcs

The two parameters of a self-crossing of an arc in a smooth family of immersed arcs are not
close to each other, uniformly in the family.

## Main results

* `Export.BoundaryPush.IsCurveFamily.exists_pos_lt_abs_sub`
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.BoundaryPush

open Skein.HomotopicMulticurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {M : Set S} {p q : S} {G : ℝ → ℝ → S}

/-- A smooth map of a rectangle whose derivative along the second variable does not vanish at a
point is injective in the second variable near this point. -/
theorem exists_pos_forall_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ → V} {C D : Set ℝ} (hC : Convex ℝ C) (hD : Convex ℝ D) {z : ℝ × ℝ}
    (hz : z ∈ C ×ˢ D) (hzD : UniqueDiffWithinAt ℝ D z.2) (hf : ContDiffWithinAt ℝ 1 f (C ×ˢ D) z)
    (hne : derivWithin (fun t => f (z.1, t)) D z.2 ≠ 0) :
    ∃ r > 0, ∀ s t t', (s, t) ∈ (C ×ˢ D) ∩ ball z r → (s, t') ∈ (C ×ˢ D) ∩ ball z r →
      f (s, t) = f (s, t') → t = t' := by
  obtain ⟨u, hu, -, -, f', hf', hc⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (n := 0) (by simp)).1 (by simpa using hf)
  rw [insert_eq_of_mem hz] at hu
  have hφ : HasFDerivWithinAt f (f' z) (C ×ˢ D) z := hf' z (mem_of_mem_nhdsWithin hz hu)
  have h1 : HasDerivWithinAt (fun t => f (z.1, t)) (f' z (0, 1)) D z.2 :=
    HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun t => (z.1, t)) z.2 hφ
      ((hasDerivWithinAt_const z.2 D z.1).prodMk (hasDerivWithinAt_id z.2 D))
      fun t ht => mk_mem_prod hz.1 ht
  rw [h1.derivWithin hzD] at hne
  have hpos : 0 < ‖f' z (0, 1)‖ := norm_pos_iff.2 hne
  have h2 : ∀ᶠ w in 𝓝[C ×ˢ D] z, ‖f' w - f' z‖ < ‖f' z (0, 1)‖ / 2 := by
    have h3 := hc.continuousWithinAt.eventually (ball_mem_nhds (f' z) (half_pos hpos))
    exact h3.mono fun w hw => by rwa [dist_eq_norm] at hw
  obtain ⟨r, hr, h3⟩ := mem_nhdsWithin_iff.1 (h2.and hu)
  refine ⟨r, hr, fun s t t' ht ht' e => by_contra fun hne' => ?_⟩
  have h4 := ((hC.prod hD).inter (convex_ball z r)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun w hw => (hf' w (h3 ⟨hw.2, hw.1⟩).2).mono inter_subset_left)
    (fun w hw => (h3 ⟨hw.2, hw.1⟩).1.le) ht ht'
  have h5 : ((s, t') : ℝ × ℝ) - (s, t) = (t' - t) • (0, 1) := by simp
  have h6 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp
  rw [e, sub_self, zero_sub, norm_neg, h5, map_smul, norm_smul, norm_smul, h6] at h4
  have h7 : 0 < ‖t' - t‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne'))
  nlinarith

/-- **The parameters of a self-crossing are apart**, uniformly in a family of arcs. -/
theorem IsCurveFamily.exists_pos_lt_abs_sub (hG : IsCurveFamily M false p q G) :
    ∃ ρ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t ≠ t' →
      G s t = G s t' → ρ < |t - t'| := by
  have hloc : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∃ r > 0, ∀ s t t',
      (s, t) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ ball z r →
      (s, t') ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ ball z r → G s t = G s t' → t = t' := by
    intro z hz
    have hs : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun w : ℝ × ℝ => G w.1 w.2)
      (Icc 0 1 ×ˢ Icc 0 1) z := hG.contMDiffOn z hz
    have hb := mem_extChartAt_source (I := 𝓡∂ 2) (G z.1 z.2)
    have hf : ContDiffWithinAt ℝ 1 (fun w : ℝ × ℝ => extChartAt (𝓡∂ 2) (G z.1 z.2) (G w.1 w.2))
        (Icc 0 1 ×ˢ Icc 0 1) z :=
      (contMDiffAt_extChartAt.comp_contMDiffWithinAt z hs).contDiffWithinAt.of_le (by simp)
    have hpair : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => (z.1, t)) (Icc 0 1) z.2 :=
      ((contDiff_const.prodMk contDiff_id).contMDiff z.2).contMDiffWithinAt
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) z.2 := uniqueDiffOn_Icc one_pos z.2 hz.2
    have hg : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (G z.1) (Icc 0 1) z.2 :=
      (ContMDiffWithinAt.comp z.2 (g := fun w : ℝ × ℝ => G w.1 w.2) hs hpair
        fun t ht => mk_mem_prod hz.1 ht).mdifferentiableWithinAt (by simp)
    obtain ⟨r, hr, h⟩ := exists_pos_forall_eq (convex_Icc 0 1) (convex_Icc 0 1) hz hu hf
      fun h0 => hG.immersed z.1 hz.1 z.2 hz.2 ((mfderivWithin_eq_zero_iff hu hg hb).2 h0)
    exact ⟨r, hr, fun s t t' ht ht' e => h s t t' ht ht' (by simp only [e])⟩
  choose! r hr h using hloc
  obtain ⟨δ, hδ, hδ'⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (c := fun z : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 => ball z.1 (r z)) (fun _ => isOpen_ball)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr z hz)⟩
  refine ⟨δ / 2, half_pos hδ, fun s hs t ht t' ht' hne e => lt_of_not_ge fun hle => hne ?_⟩
  obtain ⟨z, hz⟩ := hδ' (s, t) ⟨hs, ht⟩
  refine h z z.2 s t t' ⟨⟨hs, ht⟩, hz (mem_ball_self hδ)⟩ ⟨⟨hs, ht'⟩, hz ?_⟩ e
  rw [mem_ball, Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, abs_sub_comm]
  exact ⟨hδ, hle.trans_lt (half_lt_self hδ)⟩

end Export.BoundaryPush
