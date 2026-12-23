/-
Framed links of bands that miss a given point, from links of the other part of the library.
-/
import Canon.Bridge.Proofs.Bordism.Links

/-!
# Framed links missing a point

A link of the other part of the library whose curves miss a point of a bordism comes from a framed link whose
bands miss the point.

## Main results

* `Export.exists_isBandFamily_thinBand_notMem`: thin bands of a germ avoid a point off the cores.
* `Export.exists_toOtherLink_isIsotopic_notMem`: the framed link.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB Skein Skein.OtherBridge

noncomputable section

namespace Export

/-- A germ whose cores miss a point has thin bands, of some admissible width, which miss it. -/
theorem exists_isBandFamily_thinBand_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandGerm I b) {z : M} (hz : ∀ i s, b i (s, 0) ≠ z) :
    ∃ w : ℝ, 0 < w ∧ IsBandFamily I (thinBand w b) ∧ z ∉ bandSet (thinBand w b) := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_isBandFamily hb
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, b i (s, t) ≠ z := by
    refine Filter.eventually_all.2 fun i => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Continuous fun q : ℝ × ℝ => b i (q.2, q.1) :=
      (hb.1 i).continuous.comp continuous_swap
    exact hc.continuousAt.eventually_ne (hz i s)
  obtain ⟨δ, hδ, hδz⟩ := Metric.eventually_nhds_iff.1 hev
  have hw : 0 < min ε (δ / 2) := lt_min hε (by linarith)
  refine ⟨min ε (δ / 2), hw, h _ hw (min_le_left _ _), ?_⟩
  rintro ⟨i, s, t, ht, hst⟩
  have hper : Function.Periodic (fun r => thinBand (min ε (δ / 2)) b i (r, t)) 1 := fun r =>
    (h _ hw (min_le_left _ _)).2.1 i r t
  have h1 : thinBand (min ε (δ / 2)) b i (Int.fract s, t) = z := by
    rw [← hst]
    have h2 := hper.sub_int_mul_eq (x := s) ⌊s⌋
    simp only [mul_one, Int.self_sub_floor] at h2
    exact h2
  rw [thinBand_apply] at h1
  refine hδz ?_ i _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ h1
  rw [dist_zero_right, norm_mul, Real.norm_of_nonneg hw.le]
  calc min ε (δ / 2) * ‖t‖ ≤ δ / 2 * 1 :=
        mul_le_mul (min_le_right _ _) ht (norm_nonneg _) (by linarith)
    _ < δ := by linarith

/-- A link of the other part of the library whose curves miss a point is, up to isotopy, the copy of a
framed link whose bands miss the point. -/
theorem exists_toOtherLink_isIsotopic_notMem {S T : ExtendedSurface} (W : ExtendedBordismB S T)
    (L : Canon.FramedLink (Canon.collarModel 2) W.toBordismB.toOther.carrier)
    (hL : IsInterior L) (z : W.toBordismB.carrier)
    (hz : ∀ i t, L.curve i t ≠ W.toBordismB.toOtherDiffeomorph z) :
    ∃ K : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier,
      z ∉ K ∧ L.IsIsotopic (W.toBordismB.toOtherLink K) := by
  obtain ⟨b, hb⟩ := exists_isGermOf hL
  obtain ⟨w, hw, hfam, hzb⟩ := exists_isBandFamily_thinBand_notMem hb.1
    (z := W.toBordismB.toOtherDiffeomorph z) fun i s => by rw [hb.core]; exact hz i s
  let K' : Skein.FramedLink (Canon.collarModel 2) W.toBordismB.toOther.carrier :=
    ⟨bandSet (thinBand w b), _, _, hfam, rfl⟩
  obtain ⟨K, hK⟩ := W.toBordismB.exists_framedLink_eq_preimage K'
  refine ⟨K, fun h => hzb ?_, W.toBordismB.isIsotopic_toOtherLink hK hL ?_⟩
  · have : W.toBordismB.toOtherDiffeomorph z ∈ (K' : Set W.toBordismB.toOther.carrier) := by
      rw [hK]; exact ⟨z, h, rfl⟩
    exact this
  · rw [linkClass_eq_germClass hb]
    exact germClass_eq hb.1 hw hfam K' rfl

end Export

end
