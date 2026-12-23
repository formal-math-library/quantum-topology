/-
The pushed kinky handle in the shadow and over the closed fill.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.BodyChart
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Fronts
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.KinkFill
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Shadow

/-!
# The pushed kinky handle in the shadow

The kinky handle pushed by any time lies over the closed fill of its outline, and in the chart in
the shadow of the front of its corner.  So what is done before the rise to the sockets is in the
shadows, which are apart for different pairs.

## Main results

* `DiscEmbedding.CapModel.thicken_kinkPlace_fst_mem_closure`: over the closed fill.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_shadowed_pushedBody`: in the shadow.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.eq_of_shadowed_quadrant_eq`: the shadows are apart.
-/

open Set Metric Complex Filter
open scoped Manifold Topology

noncomputable section

namespace DiscEmbedding

namespace CapModel

open StageHandle

/-- The band, closed, is in the closed fill. -/
theorem bandPoint_mem_closure_kinkFill {l φ : ℝ} (hl : l ∈ Icc (-3 : ℝ) 3)
    (hφ : |φ| ≤ Real.arctan 4) : bandPoint l φ ∈ closure kinkFill := by
  have he : bandPoint l = fun ψ : ℝ =>
      ((if l ≤ 0 then bandPlace l ψ else -bandPlace (-l) ψ : ℝ) : ℂ) +
        ((-(bandGrowth (-|l|) * Real.sin ψ) : ℝ) : ℂ) * I := by
    funext ψ
    apply Complex.ext <;> simp [bandPoint, Complex.sin_ofReal_re]
  have hc : Continuous (bandPoint l) := by
    rw [he]
    unfold bandPlace
    split_ifs <;> fun_prop
  have h4 := arctan_four_pos
  have ht : Tendsto (fun t : ℝ => bandPoint l (t * φ)) (𝓝[<] (1 : ℝ)) (𝓝 (bandPoint l φ)) :=
    Tendsto.mono_left ((hc.comp (continuous_id.mul continuous_const)).tendsto' (1 : ℝ) _
      (show bandPoint l (1 * φ) = bandPoint l φ by rw [one_mul])) nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  refine band_mem_kinkFill hl ?_
  rw [abs_mul, abs_of_pos ht.1]
  nlinarith [abs_nonneg φ, ht.2, ht.1]

/-- **The pushed kinky handle is over the closed fill.** -/
theorem thicken_kinkPlace_fst_mem_closure {n : ℤ} (hn : n = 1 ∨ n = -1) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) {w : ℂ × ℂ} (hw : w ∈ kinkBody n) :
    (thicken s (kinkPlace n w)).1 ∈ closure kinkFill := by
  rcases mem_kinkBody_cases hn hw with ⟨a, ha, -, he, -⟩ | ⟨p, hp, hA, e, -, -, he⟩
  · rw [he, thicken_boxPlace s ha]
    show -4 + pushBall s a.1 ∈ closure kinkFill
    refine closure_mono (fun z hz => disc_mem_kinkFill (Or.inl ?_)) (show -4 + pushBall s a.1 ∈
      closure (ball (-4 : ℂ) 1) from ?_)
    · rwa [mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
    · rw [closure_ball _ one_ne_zero, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact norm_pushBall_le_one hs ha
  · obtain ⟨g1, g2⟩ := one_lt_norm_bandPoint hp hA
    have hb := surface_cases hp hA
    rw [he]
    show pushDisc s (bandPoint (bandCoord p).1 (bandCoord p).2) ∈ closure kinkFill
    rw [pushDisc_of_far s g1.le g2.le]
    refine bandPoint_mem_closure_kinkFill (bandCoord_mem hb).1 ?_
    show |-Real.arctan (4 * p.1)| ≤ _
    have hp1 : |p.1| ≤ 1 := hb.1.1
    obtain ⟨p1, p2⟩ := abs_le.1 hp1
    rw [abs_neg, abs_le]
    exact ⟨by rw [← Real.arctan_neg]; exact Real.arctan_strictMono.monotone (by linarith),
      Real.arctan_strictMono.monotone (by linarith)⟩

end CapModel

namespace PlumbedDiscs.CornerPlan

open CapModel StageHandle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq pq' : (ι × ℂ) × (ι × ℂ)} {R e X₀ : ℝ}

/-- **The pushed kinky handle is in the shadow.** -/
theorem exists_shadowed_pushedBody (he : 0 < e) (h6 : 6 * e ≤ P.scale) (h16 : 16 * e ≤ X₀)
    (hX : X₀ ≤ P.scale) (h : pq ∈ C.pairs) (r : Bool) {n : ℤ} (hn : n = 1 ∨ n = -1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 4)) {w : ℂ × ℂ} (hw : w ∈ kinkBody n) :
    ∃ y : (ℝ × ℝ) × ℂ, P.IsShadowed e X₀ y ∧
      P.quadrant pq y = P.rowPlumbing pq e r (thicken s (kinkPlace n w)) := by
  set z := thicken s (kinkPlace n w)
  have hz : z ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 :=
    mapsTo_thicken ⟨hs.1, by linarith [hs.2]⟩ (mem_domain_kinkPlace hn hw)
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := P.rowChart_bounds (pq := pq) he h6 r hz
  set x := P.rowChart pq e r z
  obtain ⟨a, ha, f1, f2⟩ := P.exists_rowChart_le_loopFront (pq := pq) he h6 r hn hs hw
    (B := (x.2.re / e, (if r then 1 else -1) * (x.2.im / e)))
    (show _ = x.2 by
      cases r <;> apply Complex.ext <;> simp [chartFibre] <;> field_simp)
  have ht := P.scale_pos
  have hl : 0 < P.len := by linarith
  have hδ : X₀ / (8 * P.len) ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos (by linarith) (by linarith), by rw [div_le_iff₀ (by linarith)]; linarith⟩
  obtain ⟨g1, g2, -, -⟩ := P.loopFront_le_pulledFront he h6 (B :=
    (x.2.re / e, (if r then 1 else -1) * (x.2.im / e))) hδ ha
  obtain ⟨k1, k2, -, -⟩ := P.pulledFront_le_cornerPlaces he h16 hX ha
  exact ⟨x, ⟨b1, b2, b3, b4, _, socketParam_mem ha, (f1.trans g1).trans k1,
    (f2.trans g2).trans k2⟩, P.quadrant_rowChart he h6 r h hz⟩

/-- **Shadows of different pairs are apart.** -/
theorem eq_of_shadowed_quadrant_eq (hR : 8 * R ≤ P.scale) (hrow : P.RowsIn (2 * R))
    (he : 6 * e ≤ R) (hX : |X₀| ≤ R) (h : pq ∈ C.pairs) (h' : pq' ∈ C.pairs)
    {y y' : (ℝ × ℝ) × ℂ} (hy : P.IsShadowed e X₀ y) (hy' : P.IsShadowed e X₀ y')
    (heq : P.quadrant pq y = P.quadrant pq' y') : pq = pq' :=
  (P.quadrant_eq_cases (by linarith [P.scale_pos.1]) hrow h h' (hy.mem_quadrantDom hR he hX)
    (hy'.mem_quadrantDom hR he hX) heq).1

end PlumbedDiscs.CornerPlan

end DiscEmbedding
