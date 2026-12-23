/-
Strip solutions of finite energy: uniform ends, and slices in quiet windows.
-/
import Canon.Lemmas.FloerAnalysis.CPT.LimitEnds
import Canon.Lemmas.FloerAnalysis.CPT.Limit
import Canon.Lemmas.FloerAnalysis.CPT.TamedStrip
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.PuncturedLimit

/-!
# Solutions of finite energy

Where squares carrying little of the Dirichlet integral bound the derivatives, a solution with
finite Dirichlet integral has uniform ends at common points of the two boundary sets, with no
bound on its derivatives assumed, and a solution that carries very little in a window of time is
near one common point on the slice in the middle.

## Main results

* `FloerAnalysis.exists_ends_of_finite_energy`: the ends.
* `FloerAnalysis.exists_quiet_window_on`: the slice in a quiet window of a part of the strip.
* `FloerAnalysis.exists_quiet_window`: the slice in a quiet window.
-/

open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T₀ T₁ : Set X} {e : X → W}
  {ι : Type*} {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [CompactSpace X] in
/-- The integral over a square lies in that over an interval of time containing its times. -/
theorem squareIntegral_le_dirichletIntegral (f : ℝ × ℝ → W) {z : ℝ × ℝ} {r a b : ℝ}
    (ha : a ≤ z.2 - r) (hb : z.2 + r ≤ b) :
    squareIntegral f z r ≤ dirichletIntegral f (Icc a b) := by
  refine lintegral_mono_set fun w hw => ⟨hw.1.1, ?_⟩
  have h : dist w.2 z.2 ≤ r := (le_max_right _ _).trans (mem_closedBall.1 hw.2)
  rw [Real.dist_eq, abs_le] at h
  exact ⟨by linarith, by linarith⟩

/-- **Ends.**  A solution on the whole strip with finite Dirichlet integral tends uniformly to
common points of the two boundary sets at both ends. -/
theorem exists_ends_of_finite_energy (T : IsStripTarget (E := E) T₀ T₁ e) {q : ℝ} (hq : 0 < q)
    (hbd : ∀ (k : ℕ), ∀ r > 0, ∃ C, ∀ i v, IsStripSolution T₀ T₁ (J i) univ v →
      ∀ z, squareIntegral (e ∘ v) z r < ENNReal.ofReal q →
        ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r / 4),
          ‖iteratedFDerivWithin ℝ k (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C)
    {i : ι} {v : ℝ × ℝ → X} (hv : IsStripSolution T₀ T₁ (J i) univ v)
    (hE : dirichletIntegral (e ∘ v) univ ≠ ⊤) :
    ∃ x ∈ T₀ ∩ T₁, ∃ y ∈ T₀ ∩ T₁,
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v z)) (e x) < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v z)) (e y) < ε := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hf : ContDiffOn ℝ ∞ (e ∘ v) S :=
    (hv.contDiffOn_embedding T.contMDiff).mono fun z hz => ⟨hz, mem_univ _⟩
  obtain ⟨C, hC⟩ := hbd 2 1 one_pos
  obtain ⟨R, hR⟩ := exists_dirichletIntegral_window_lt hE (θ := ENNReal.ofReal q)
    (ENNReal.ofReal_pos.2 hq)
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R)).exists_bound_of_continuousOn
    ((hf.continuousOn_iteratedFDerivWithin (m := 2) (WithTop.coe_le_coe.2 le_top)
      uniqueDiffOn_Icc_prod_univ).mono (prod_mono subset_rfl (subset_univ _)))
  have hbound : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ 2 (e ∘ v) S z‖ ≤ max C D := by
    intro z hz
    by_cases h : R ≤ |z.2|
    · exact (hC i v hv z ((squareIntegral_le_dirichletIntegral _ le_rfl le_rfl).trans_lt (hR _ h))
        z ⟨hz, mem_closedBall_self (by norm_num)⟩).trans (le_max_left _ _)
    · exact (hD z ⟨hz.1, abs_le.1 (not_le.1 h).le⟩).trans (le_max_right _ _)
  have himg : e '' T₀ ∩ e '' T₁ = e '' (T₀ ∩ T₁) :=
    (Set.image_inter T.isClosedEmbedding.injective).symm
  obtain ⟨p, hp, p', hp', h1, h2⟩ := exists_ends_of_dirichletIntegral_ne_top
    (T.isClosed_zero.isCompact.image T.isClosedEmbedding.continuous)
    (T.isClosed_one.isCompact.image T.isClosedEmbedding.continuous)
    (by rw [himg]; exact T.finite_inter.image e)
    (hf.of_le (WithTop.coe_le_coe.2 le_top)) hbound
    (fun t => mem_image_of_mem _ (hv.edge_zero t (mem_univ _)))
    (fun t => mem_image_of_mem _ (hv.edge_one t (mem_univ _))) hE
  rw [himg] at hp hp'
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hp'
  exact ⟨x, hx, y, hy, h1, h2⟩

/-- **Quiet windows on a part of the strip.**  A solution on an open set that contains the squares
of side two about the slice of time zero and carries very little in the window of time about it is
near one common point on that slice. -/
theorem exists_quiet_window_on (T : IsStripTarget (E := E) T₀ T₁ e) {q : ℝ} (hq : 0 < q)
    {dom : Set (ℝ × ℝ) → Prop}
    (hbd : ∀ (k : ℕ), ∀ r > 0, ∃ C, ∀ i D v, dom D → IsStripSolution T₀ T₁ (J i) D v →
      ∀ z, closedBall z r ⊆ D → squareIntegral (e ∘ v) z r < ENNReal.ofReal q →
        ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r / 4),
          ‖iteratedFDerivWithin ℝ k (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ θ > 0, ∀ i D v, dom D → IsStripSolution T₀ T₁ (J i) D v →
      Icc (-1 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 ⊆ D →
      dirichletIntegral (e ∘ v) (Ioc (-2) 2) ≤ ENNReal.ofReal θ →
        ∃ x ∈ T₀ ∩ T₁, ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v (s, 0))) (e x) < ρ := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hsu : UniqueDiffOn ℝ S := uniqueDiffOn_Icc_prod_univ
  have hSc : Convex ℝ S := (convex_Icc _ _).prod convex_univ
  have hnear := fun η (hη : (0 : ℝ) < η) => exists_near_inter (η := η)
    (T.isClosed_zero.isCompact.image T.isClosedEmbedding.continuous)
    (T.isClosed_one.isCompact.image T.isClosedEmbedding.continuous).isClosed hη
  obtain ⟨ε, hε, hclose⟩ := hnear ρ hρ
  obtain ⟨G, hG⟩ := hbd 1 1 one_pos
  obtain ⟨K₂, hK₂⟩ := hbd 2 1 one_pos
  set G₀ := max G 0 with hG₀
  set K := max K₂ 0 with hK
  set c := 4 * (2 * K + G₀ + 1) ^ 2 with hc
  have hG₀0 : 0 ≤ G₀ := le_max_right _ _
  have hK0 : 0 ≤ K := le_max_right _ _
  have hc0 : 0 < c := by positivity
  set δ : ℝ := 1 / 4 with hδ
  set θ := min (q / 2) (ε ^ 4 * δ ^ 2 / c) with hθ
  refine ⟨θ, lt_min (half_pos hq) (by positivity), fun i D v hok hv hD hle => ?_⟩
  have hf : ContDiffOn ℝ ∞ (e ∘ v) (S ∩ D) := hv.contDiffOn_embedding T.contMDiff
  have hball : ∀ s ∈ Icc (0 : ℝ) 1, closedBall ((s, 0) : ℝ × ℝ) 1 ⊆ D := fun s hs w hw => by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hw
    exact hD ⟨⟨by linarith [hs.1, hw.1.1], by linarith [hs.2, hw.1.2]⟩,
      by linarith [hw.2.1], by linarith [hw.2.2]⟩
  have hnhds : ∀ w ∈ S ∩ D, S ∩ D ∈ 𝓝[S] w := fun w hw =>
    inter_mem_nhdsWithin _ (hv.isOpen.mem_nhds hw.2)
  have hIcc : dirichletIntegral (e ∘ v) (Icc (-2) 2) ≤ ENNReal.ofReal θ := by
    refine le_trans (le_of_eq (setLIntegral_congr ?_)) hle
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq EventuallyEq.rfl Ioc_ae_eq_Icc.symm
  have hθq : ENNReal.ofReal θ < ENNReal.ofReal q :=
    (ENNReal.ofReal_lt_ofReal_iff hq).2 ((min_le_left _ _).trans_lt (half_lt_self hq))
  -- squares in the window carry little
  have hsq : ∀ z : ℝ × ℝ, |z.2| ≤ 1 → squareIntegral (e ∘ v) z 1 ≤ ENNReal.ofReal θ := fun z hz =>
    (squareIntegral_le_dirichletIntegral _ (by linarith [(abs_le.1 hz).1])
      (by linarith [(abs_le.1 hz).2])).trans hIcc
  have hgr : ContinuousOn (fun w => ‖fderivWithin ℝ (e ∘ v) S w‖) (S ∩ D) :=
    ((hf.continuousOn_fderivWithin (hsu.inter hv.isOpen) (WithTop.coe_le_coe.2 le_top)).congr
      fun w hw => (fderivWithin_inter (hv.isOpen.mem_nhds hw.2)).symm).norm
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ((s, 0) : ℝ × ℝ) ∈ S := fun s hs => ⟨hs, mem_univ _⟩
  have hslice : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderivWithin ℝ (e ∘ v) S (s, 0)‖ ≤ ε := by
    intro s hs
    have h0 := (hsq (s, 0) (by simp)).trans_lt hθq
    have hb : ‖fderivWithin ℝ (e ∘ v) S (s, 0)‖ ≤ G₀ := by
      rw [← norm_iteratedFDerivWithin_one _ (hsu _ (hmem s hs))]
      exact (hG i D v hok hv _ (hball s hs) h0 _
        ⟨hmem s hs, mem_closedBall_self (by norm_num)⟩).trans (le_max_left _ _)
    have hl : ∀ w ∈ S ∩ closedBall ((s, 0) : ℝ × ℝ) δ, |‖fderivWithin ℝ (e ∘ v) S w‖ -
        ‖fderivWithin ℝ (e ∘ v) S (s, 0)‖| ≤ K * dist w (s, 0) := by
      intro w hw
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [dist_eq_norm]
      refine (hSc.inter (convex_closedBall _ _)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f' := fun y => fderivWithin ℝ (fderivWithin ℝ (e ∘ v) S) S y)
        (fun y hy => (((((hf y ⟨hy.1, hball s hs (closedBall_subset_closedBall (by norm_num) hy.2)⟩
          ).mono_of_mem_nhdsWithin (hnhds y
            ⟨hy.1, hball s hs (closedBall_subset_closedBall (by norm_num) hy.2)⟩)
          ).fderivWithin_right hsu (m := 1) (WithTop.coe_le_coe.2 le_top) hy.1
          ).differentiableWithinAt one_ne_zero).hasFDerivWithinAt).mono inter_subset_left)
        (fun y hy => ?_) ⟨hmem s hs, mem_closedBall_self (by norm_num)⟩ hw
      rw [← norm_iteratedFDerivWithin_one _ (hsu y hy.1),
        norm_iteratedFDerivWithin_fderivWithin hsu hy.1]
      exact (hK₂ i D v hok hv _ (hball s hs) h0 y ⟨hy.1, hy.2⟩).trans (le_max_left _ _)
    have h4 := pow_four_le_energy hasInnerDiscs_strip (isClosed_Icc.prod isClosed_univ)
      (fun w _ => norm_nonneg _) (by norm_num : 0 < δ) (by norm_num) hK0 hG₀0 (hmem s hs)
      (hgr.mono fun w hw => ⟨hw.1, hball s hs
        (closedBall_subset_closedBall (by norm_num) hw.2)⟩) hb hl
    rw [setIntegral_sq_norm_fderivWithin_strip _ (hgr.mono fun w hw => ⟨hw.1, hball s hs
        (closedBall_subset_closedBall (by norm_num) hw.2)⟩)] at h4
    have h5 := ENNReal.toReal_le_of_le_ofReal
      (le_min (half_pos hq).le (by positivity) : 0 ≤ θ) (hsq (s, 0) (by simp))
    have h6 : θ * c ≤ ε ^ 4 * δ ^ 2 := (le_div_iff₀ hc0).1 (min_le_right _ _)
    have h7 : ‖fderivWithin ℝ (e ∘ v) S (s, 0)‖ ^ 4 * δ ^ 2 ≤ ε ^ 4 * δ ^ 2 := by
      refine h4.trans ((mul_le_mul_of_nonneg_left h5 hc0.le).trans ?_)
      rw [mul_comm]; exact h6
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le (by norm_num)).1
      (le_of_mul_le_mul_right h7 (by positivity))
  -- so the slice is short, and its ends lie on the two boundary sets
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, ((s, 0) : ℝ × ℝ) ∈ D := fun s hs =>
    hball s hs (mem_closedBall_self zero_le_one)
  set C := (fun s : ℝ => e (v (s, 0))) '' Icc 0 1 with hCdef
  have hdiam : ∀ a ∈ C, ∀ b ∈ C, dist a b ≤ ε := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    set L : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} with hL
    have hsub : L ⊆ S := prod_mono subset_rfl (subset_univ _)
    have h := ((convex_Icc (0 : ℝ) 1).prod (convex_singleton (0 : ℝ))
      ).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := ε) (f := e ∘ v)
      (f' := fun y => fderivWithin ℝ (e ∘ v) S y)
      (fun y hy => by
        have hyD : y ∈ D := by
          have h := hline y.1 hy.1
          rwa [← show y.2 = 0 from hy.2] at h
        exact (((hf y ⟨hsub hy, hyD⟩).mono_of_mem_nhdsWithin
          (hnhds y ⟨hsub hy, hyD⟩)).differentiableWithinAt (by simp)).hasFDerivWithinAt.mono hsub)
      (fun y hy => by
        obtain ⟨r, t⟩ := y
        obtain ⟨hy1, rfl : t = 0⟩ := hy
        exact hslice r hy1)
      (show ((s', 0) : ℝ × ℝ) ∈ L from ⟨hs', rfl⟩) (show ((s, 0) : ℝ × ℝ) ∈ L from ⟨hs, rfl⟩)
    rw [dist_eq_norm]
    refine h.trans ?_
    rw [← dist_eq_norm, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    exact mul_le_of_le_one_right hε.le (abs_le.2 ⟨by linarith [hs.1, hs'.2],
      by linarith [hs.2, hs'.1]⟩)
  obtain ⟨g, hg, hgd⟩ := hclose C _
    (mem_image_of_mem _ (hv.edge_zero 0 (hline 0 (left_mem_Icc.2 zero_le_one)))) _
    (mem_image_of_mem _ (hv.edge_one 0 (hline 1 (right_mem_Icc.2 zero_le_one))))
    ⟨0, by simp, rfl⟩ ⟨1, by simp, rfl⟩ hdiam
  rw [← Set.image_inter T.isClosedEmbedding.injective] at hg
  obtain ⟨x, hx, rfl⟩ := hg
  exact ⟨x, hx, fun s hs => hgd _ ⟨s, hs, rfl⟩⟩

/-- **A quiet window.**  There is a positive amount such that every solution carrying no more in
the times `(-2, 2]` is near one common point on the slice at the time zero. -/
theorem exists_quiet_window (T : IsStripTarget (E := E) T₀ T₁ e) {q : ℝ} (hq : 0 < q)
    (hbd : ∀ (k : ℕ), ∀ r > 0, ∃ C, ∀ i v, IsStripSolution T₀ T₁ (J i) univ v →
      ∀ z, squareIntegral (e ∘ v) z r < ENNReal.ofReal q →
        ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (r / 4),
          ‖iteratedFDerivWithin ℝ k (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ θ > 0, ∀ i v, IsStripSolution T₀ T₁ (J i) univ v →
      dirichletIntegral (e ∘ v) (Ioc (-2) 2) ≤ ENNReal.ofReal θ →
        ∃ x ∈ T₀ ∩ T₁, ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v (s, 0))) (e x) < ρ := by
  obtain ⟨θ, hθ, h⟩ := exists_quiet_window_on T hq (dom := (· = univ))
    (fun k r hr => (hbd k r hr).imp fun C hC i D v hD hv z _ => by
      subst hD
      exact hC i v hv z) hρ
  exact ⟨θ, hθ, fun i v hv => h i univ v rfl hv (subset_univ _)⟩

end FloerAnalysis
