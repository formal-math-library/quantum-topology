/-
Chains of punctured limits of solutions on the strip without small squares.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.ExitWindows
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.StripChain
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Chains on domains

Let solutions be given on the strip without boundedly many squares whose sides tend to zero, with
bounded Dirichlet integral there.  A subsequence has windows of time, drifting apart, in which it
converges off finitely many points to solutions on the whole strip, and these form a chain from
the lower to the upper end.  What happens inside the squares does not matter.

## Main results

* `FloerAnalysis.exists_subseq_avoids`: limits of the centres.
* `FloerAnalysis.IsStripTarget.exists_subseq_limit_off_squares`: limits of translates.
* `FloerAnalysis.IsStripTarget.exists_chain_on_domains`: the chain.
-/

open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

/-- Along a subsequence finitely many sequences of shrinking squares avoid a neighbourhood of
every point outside a finite set. -/
theorem exists_subseq_avoids {ι : Type*} [Finite ι] (Z : ℕ → ι → ℝ × ℝ) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ (θ : ℕ → ℕ) (B : Set (ℝ × ℝ)), StrictMono θ ∧ B.Finite ∧
      ∀ z ∉ B, ∃ r > 0, ∀ᶠ n in atTop, ∀ i,
        Disjoint (closedBall z r) (closedBall (Z (θ n) i) (δ (θ n))) := by
  classical
  have key : ∀ s : Finset ι, ∃ (θ : ℕ → ℕ) (B : Set (ℝ × ℝ)), StrictMono θ ∧ B.Finite ∧
      ∀ z ∉ B, ∃ r > 0, ∀ᶠ n in atTop, ∀ i ∈ s, 2 * r < dist z (Z (θ n) i) := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨id, ∅, strictMono_id, finite_empty, fun z _ => ⟨1, one_pos, by simp⟩⟩
    | insert i s _ ih =>
      obtain ⟨θ, B, hθ, hB, h⟩ := ih
      by_cases hbd : ∃ R, ∃ᶠ n in atTop, Z (θ n) i ∈ closedBall (0 : ℝ × ℝ) R
      · obtain ⟨R, hR⟩ := hbd
        obtain ⟨a, -, σ, hσ, ha⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall hR
        refine ⟨θ ∘ σ, insert a B, hθ.comp hσ, hB.insert a, fun z hz => ?_⟩
        rw [mem_insert_iff, not_or] at hz
        obtain ⟨r, hr, hev⟩ := h z hz.2
        refine ⟨min r (dist z a / 4), lt_min hr (by linarith [dist_pos.2 hz.1]), ?_⟩
        filter_upwards [hσ.tendsto_atTop.eventually hev,
          (Metric.tendsto_nhds.1 ha) (dist z a / 4) (by linarith [dist_pos.2 hz.1])] with n hn hna
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · have := dist_triangle z (Z (θ (σ n)) j) a
          simp only [Function.comp_apply] at hna ⊢
          linarith [min_le_right r (dist z a / 4), dist_pos.2 hz.1]
        · have := hn j hj
          simp only [Function.comp_apply] at this ⊢
          linarith [min_le_left r (dist z a / 4)]
      · simp only [not_exists, not_frequently, mem_closedBall, not_le] at hbd
        refine ⟨θ, B, hθ, hB, fun z hz => ?_⟩
        obtain ⟨r, hr, hev⟩ := h z hz
        refine ⟨r, hr, ?_⟩
        filter_upwards [hev, hbd (dist z 0 + 2 * r)] with n hn hfar
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · linarith [dist_triangle (Z (θ n) j) z 0, dist_comm z (Z (θ n) j)]
        · exact hn j hj
  have := Fintype.ofFinite ι
  obtain ⟨θ, B, hθ, hB, h⟩ := key Finset.univ
  refine ⟨θ, B, hθ, hB, fun z hz => ?_⟩
  obtain ⟨r, hr, hev⟩ := h z hz
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev, (hθ.tendsto_atTop.eventually (hδ.eventually (gt_mem_nhds hr)))] with n hn hd
  exact fun i => closedBall_disjoint_closedBall (by linarith [hn i (Finset.mem_univ i)])

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A punctured limit with no amount of concentration allows more points. -/
theorem IsPuncturedLimit.union {f : ℕ → ℝ × ℝ → W} {B B' : Set (ℝ × ℝ)} {w : ℝ × ℝ → W}
    (h : IsPuncturedLimit f 0 B w) (hB' : B'.Finite) :
    IsPuncturedLimit f 0 (B ∪ B' ∩ Icc (0 : ℝ) 1 ×ˢ univ) w where
  finite := h.finite.union (hB'.inter_of_left _)
  subset := union_subset h.subset inter_subset_right
  tendsto := h.tendsto.mono (sdiff_subset_sdiff_right subset_union_left)
  tendsto_fderiv := h.tendsto_fderiv.mono (sdiff_subset_sdiff_right subset_union_left)
  concentrates := by simp

/-- Punctured limits see only what the maps are near each point off the punctures. -/
theorem IsPuncturedLimit.congr_eventually {f g : ℕ → ℝ × ℝ → W} {B : Set (ℝ × ℝ)}
    {w : ℝ × ℝ → W} (h : IsPuncturedLimit f 0 B w)
    (heq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B, ∃ r > 0, ∀ᶠ n in atTop,
      EqOn (f n) (g n) (closedBall z r ∩ Icc (0 : ℝ) 1 ×ˢ univ)) :
    IsPuncturedLimit g 0 B w where
  finite := h.finite
  subset := h.subset
  tendsto U hU z hz := by
    obtain ⟨t, ht, hev⟩ := h.tendsto U hU z hz
    obtain ⟨r, hr, hr'⟩ := heq z hz
    refine ⟨t ∩ (closedBall z r ∩ Icc (0 : ℝ) 1 ×ˢ univ), inter_mem ht
      (inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr))
        (mem_of_superset self_mem_nhdsWithin sdiff_subset)), ?_⟩
    filter_upwards [hev, hr'] with n hn hn' y hy
    rw [← hn' hy.2]
    exact hn y hy.1
  tendsto_fderiv U hU z hz := by
    obtain ⟨t, ht, hev⟩ := h.tendsto_fderiv U hU z hz
    obtain ⟨r, hr, hr'⟩ := heq z hz
    refine ⟨t ∩ (ball z r ∩ Icc (0 : ℝ) 1 ×ˢ univ), inter_mem ht
      (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr))
        (mem_of_superset self_mem_nhdsWithin sdiff_subset)), ?_⟩
    filter_upwards [hev, hr'] with n hn hn' y hy
    rw [← Filter.EventuallyEq.fderivWithin_eq
      (eventually_of_mem (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hy.2.1))
        fun x hx => hn' ⟨ball_subset_closedBall hx.2, hx.1⟩)
      (hn' ⟨ball_subset_closedBall hy.2.1, hy.2.2⟩)]
    exact hn y hy.1
  concentrates := by simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {e : X → W}

/-- A map is a solution on an open set that has the same points of the closed strip. -/
theorem IsStripSolution.congr_inter
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D D' : Set (ℝ × ℝ)} {v w : ℝ × ℝ → X} (h : IsStripSolution T₀ T₁ J D v) (hD' : IsOpen D')
    (hsub : D' ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ D) (heq : EqOn w v (D' ∩ Icc (0 : ℝ) 1 ×ˢ univ)) :
    IsStripSolution T₀ T₁ J D' w := by
  have hm : ∀ {z : ℝ × ℝ}, z.1 ∈ Icc (0 : ℝ) 1 → z ∈ D' →
      z ∈ D' ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun h h' => ⟨h', h, mem_univ _⟩
  refine ⟨hD', (h.contMDiffOn.mono fun z hz => ⟨hsub hz, hz.2⟩).congr heq, fun z hz => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · have hmem := hm (Ioo_subset_Icc_self hz.2.1) hz.1
    have hev : w =ᶠ[𝓝 z] v := eventually_of_mem (inter_mem (hD'.mem_nhds hz.1)
      (prod_mem_nhds (Icc_mem_nhds hz.2.1.1 hz.2.1.2) univ_mem)) fun y hy => heq hy
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
    exact h.equation z ⟨hsub hmem, hz.2⟩
  · have hmem := hm (left_mem_Icc.2 zero_le_one) ht
    rw [heq hmem]
    exact h.edge_zero t (hsub hmem)
  · have hmem := hm (right_mem_Icc.2 zero_le_one) ht
    rw [heq hmem]
    exact h.edge_one t (hsub hmem)

/-- **Off the squares.**  A solution outside closed squares with bounded Dirichlet integral
there continues by a constant to a map with the same bound on the whole strip. -/
theorem exists_eqOn_off_squares {ι : Type*} [Finite ι] {Z : ι → ℝ × ℝ} {δ : ℝ} (e : X → W)
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X}
    (hD : Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z i) δ) ⊆ D)
    (hv : IsStripSolution T₀ T₁ J D v) {A : ℝ}
    (hA : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z i) δ,
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v) z‖ ^ 2) ≤ ENNReal.ofReal A) (x : X) :
    ∃ v' : ℝ × ℝ → X, EqOn v' v (⋃ i, closedBall (Z i) δ)ᶜ ∧
      IsStripSolution T₀ T₁ J (⋃ i, closedBall (Z i) δ)ᶜ v' ∧
      dirichletIntegral (e ∘ v') univ ≤ ENNReal.ofReal A := by
  classical
  set K := ⋃ i, closedBall (Z i) δ
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun i => isClosed_closedBall
  have heq : EqOn (fun z => if z ∈ K then x else v z) v Kᶜ := fun z hz => if_neg hz
  refine ⟨_, heq, hv.congr_inter hKc.isOpen_compl
    (fun z hz => hD ⟨hz.2, fun h => hz.1 (iUnion_mono (fun i => ball_subset_closedBall) h)⟩)
      fun z hz => heq hz.1, ?_⟩
  set v' : ℝ × ℝ → X := fun z => if z ∈ K then x else v z
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have hnull : volume (⋃ i, sphere (Z i) δ) = 0 := measure_iUnion_null_iff.2 fun i => by
    rcases eq_or_ne δ 0 with h | h
    · rw [h, sphere_zero]
      exact (finite_singleton _).measure_zero (volume.prod volume)
    · exact Measure.addHaar_sphere_of_ne_zero _ _ h
  have hsmall : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ENNReal.ofReal
      (‖fderiv ℝ (e ∘ v') z‖ ^ 2) ≤ Kᶜ.indicator
        (fun z => ENNReal.ofReal (‖fderiv ℝ (e ∘ v) z‖ ^ 2)) z := by
    filter_upwards [compl_mem_ae_iff.2 hnull] with z hz
    by_cases hzK : z ∈ K
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hzK
      rw [← ball_union_sphere] at hi
      have hb : z ∈ ball (Z i) δ := hi.resolve_right fun h => hz (mem_iUnion.2 ⟨i, h⟩)
      have hev : e ∘ v' =ᶠ[𝓝 z] fun _ => e x :=
        eventually_of_mem (isOpen_ball.mem_nhds hb) fun p hp =>
          congrArg e (if_pos (mem_iUnion.2 ⟨i, ball_subset_closedBall hp⟩))
      simp [hev.fderiv_eq]
    · have hev : e ∘ v' =ᶠ[𝓝 z] e ∘ v :=
        eventually_of_mem (hKc.isOpen_compl.mem_nhds hzK) fun p hp => congrArg e (heq hp)
      rw [hev.fderiv_eq, indicator_of_mem (show z ∈ Kᶜ from hzK)]
  refine (lintegral_mono_ae (ae_restrict_of_ae hsmall)).trans ?_
  rw [lintegral_indicator hKc.measurableSet.compl, Measure.restrict_restrict
    hKc.measurableSet.compl, inter_comm]
  exact hA

variable [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W]

/-- **Limits of translates off small squares.**  Translates of a subsequence of solutions outside
finitely many closed squares whose sides tend to zero have a subsequence that converges, off a
finite set which the squares avoid, to a solution on the strip. -/
theorem IsStripTarget.exists_subseq_limit_off_squares (T : IsStripTarget (E := E) T₀ T₁ e)
    {κ : Type*} {F : κ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hfam : IsStructureFamily T₀ T₁ F)
    (hshift : ∀ i (a : ℝ), ∃ i', (fun z => F i (z + (0, a))) = F i')
    (hsub : ∀ r : ℕ → κ, ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧
      ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (F (r (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (F i) (z, y))))
    {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {r : ℕ → κ} {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsStripSolution T₀ T₁ (F (r n)) (⋃ i, closedBall (Z n i) (δ n))ᶜ (v n)) {A : ℝ}
    (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (τ : ℕ → ℝ) :
    ∃ (χ : ℕ → ℕ) (B : Set (ℝ × ℝ)) (i : κ) (g : ℝ × ℝ → X), StrictMono χ ∧
      IsStripSolution T₀ T₁ (F i) univ g ∧ dirichletIntegral (e ∘ g) univ ≤ ENNReal.ofReal A ∧
      IsPuncturedLimit (fun k z => e (v (φ (χ k)) (z.1, z.2 + τ (χ k)))) 0 B (e ∘ g) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B, ∃ s > 0, ∀ᶠ k in atTop, ∀ i, Disjoint (closedBall z s)
        (closedBall ((Z (φ (χ k)) i).1, (Z (φ (χ k)) i).2 - τ (χ k)) (δ (φ (χ k)))) := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨q, hq, hbd⟩ := exists_quantum_deriv_bound_on T hfam
  have hA' : ENNReal.ofReal (max A 0) = ENNReal.ofReal A := by simp
  let K : ℕ → Set (ℝ × ℝ) := fun n => ⋃ i, closedBall (Z n i) (δ n)
  set u : ℕ → ℝ × ℝ → X := fun k z => v (φ k) (z.1, z.2 + τ k)
  set Z' : ℕ → ι → ℝ × ℝ := fun k i => ((Z (φ k) i).1, (Z (φ k) i).2 - τ k)
  have hK' : ∀ k, (fun z => z + ((0 : ℝ), τ k)) ⁻¹' (K (φ k)) =
      ⋃ i, closedBall (Z' k i) (δ (φ k)) := fun k => by
    rw [preimage_iUnion]
    refine iUnion_congr fun i => ?_
    ext z
    simp [Z', mem_closedBall, Prod.dist_eq, Real.dist_eq]
  have hu : ∀ k, ∃ i, IsStripSolution T₀ T₁ (F i) (⋃ i, closedBall (Z' k i) (δ (φ k)))ᶜ
      (u k) := fun k => by
    obtain ⟨i', hi'⟩ := hshift (r (φ k)) (τ k)
    have h := (hv (φ k)).translate_preimage (τ k)
    rw [preimage_compl, hK', hi'] at h
    have hfun : (fun z => v (φ k) (z + ((0 : ℝ), τ k))) = u k :=
      funext fun z => congrArg (v (φ k)) (Prod.ext (by simp) rfl)
    exact ⟨i', hfun ▸ h⟩
  choose r' hr' using hu
  obtain ⟨σ, B₀, hσ, hB₀, havoid⟩ := exists_subseq_avoids Z' (hδ.comp hφ)
  obtain ⟨θ', i, hθ', hlim⟩ := hsub fun k => r' (σ k)
  have hAk : ∀ k, dirichletIntegral (e ∘ u k) univ ≤ ENNReal.ofReal (max A 0) := fun k =>
    (dirichletIntegral_shift (e ∘ v (φ k)) (τ k) univ).trans_le
      ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans
        ((hA _).trans_eq hA'.symm))
  obtain ⟨χ, B, g, hχ, hBf, hBS, hg, hval, hder, -, hgE⟩ := T.exists_subseq_punctured_on
    (J := fun k => F (r' (σ (θ' k)))) (J' := F i) hlim (v := fun k => u (σ (θ' k)))
    (fun k => hr' _) hB₀.isClosed.isOpen_compl
    (by
      rw [inter_comm, ← Set.sdiff_eq]
      exact (Infinite.prod_right infinite_univ ⟨0, by simp⟩).sdiff hB₀)
    (fun z hz => (havoid z hz.1).imp fun s hs => ⟨hs.1,
      (hθ'.tendsto_atTop.eventually hs.2).mono fun k hk =>
        subset_compl_iff_disjoint_right.2 (disjoint_iUnion_right.2 hk)⟩)
    hq (fun k => hAk _) fun j s hs => (hbd j s hs).imp fun C hC k => hC _ _ _ (hr' _)
  set B' := B ∪ B₀ ∩ S
  have hB' : B'.Finite := hBf.union (hB₀.inter_of_left _)
  have hoff : ∀ z ∈ S, z ∉ B' → z ∈ (B₀ᶜ ∩ S) \ B := fun z hz hzB =>
    ⟨⟨fun h => hzB (Or.inr ⟨h, hz⟩), hz⟩, fun h => hzB (Or.inl h)⟩
  have hgE' : dirichletIntegral (e ∘ g) univ ≤ ENNReal.ofReal (max A 0) := by
    refine le_trans (le_of_eq ?_) hgE
    rw [dirichletIntegral, inter_comm _ B₀ᶜ, ← Measure.restrict_restrict
      hB₀.measurableSet.compl]
    refine congrArg (fun μ : Measure (ℝ × ℝ) =>
      ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ (e ∘ g) z‖ ^ 2) ∂μ)
      (Measure.restrict_eq_self_of_ae_mem ?_).symm
    exact compl_mem_ae_iff.2 ((Measure.restrict_apply_le _ B₀).trans_eq
      (hB₀.measure_zero (volume.prod volume)) |>.antisymm bot_le)
  obtain ⟨g', hg', hgg⟩ := exists_solution_eqOn_compl
    (fun D z v hD hz hv hE => hv.exists_isStripSolution_update T hfam hD hz isCompact_univ
      (fun _ _ => mem_univ _) one_pos hE) hB' (union_subset hBS inter_subset_right)
    (hg.congr_inter hB'.isClosed.isOpen_compl
      (fun z hz => ⟨(hoff z hz.2 hz.1).1.1, (hoff z hz.2 hz.1).2⟩) fun _ _ => rfl)
    (hgE'.trans_lt ENNReal.ofReal_lt_top).ne
  have hsub' : S \ B' ⊆ (B₀ᶜ ∩ S) \ B := fun z hz => hoff z hz.1 hz.2
  have hlim' : IsPuncturedLimit (fun k => e ∘ u (σ (θ' (χ k)))) 0 B' (e ∘ g') :=
    IsPuncturedLimit.congr_off ⟨hB', union_subset hBS inter_subset_right, hval.mono hsub',
      hder.mono hsub', by simp⟩ fun z hz => congrArg e (hgg hz.2)
  refine ⟨σ ∘ θ' ∘ χ, B', i, g', hσ.comp (hθ'.comp hχ), hg', ?_, hlim', fun z hz => ?_⟩
  · exact ((hlim'.dirichletIntegral_le_liminf MeasurableSet.univ).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun k => hAk _))).trans_eq hA'
  · obtain ⟨s, hs, hev⟩ := havoid z (hoff z hz.1 hz.2).1.1
    exact ⟨s, hs, (hθ'.comp hχ).tendsto_atTop.eventually hev⟩

/-- **Chains on domains.**  The solutions `v n` live on open sets containing the closed strip
without the open squares about `Z n i` of half side `δ n → 0`, have Dirichlet integral at most `A`
outside the closed squares and uniform ends.  A subsequence has times `c n j`, drifting apart,
at which it converges, off finite sets `B j` which the squares avoid, to solutions on the strip
that form a chain from the lower to the upper end. -/
theorem IsStripTarget.exists_chain_on_domains (T : IsStripTarget (E := E) T₀ T₁ e) {κ : Type*}
    {F : κ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hfam : IsStructureFamily T₀ T₁ F)
    (hshift : ∀ i (a : ℝ), ∃ i', (fun z => F i (z + (0, a))) = F i')
    (hsub : ∀ r : ℕ → κ, ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧
      ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (F (r (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (F i) (z, y))))
    {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {r : ℕ → κ} {D : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X}
    (hD : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (δ n)) ⊆ D n)
    (hv : ∀ n, IsStripSolution T₀ T₁ (F (r n)) (D n) (v n)) {A : ℝ}
    (hA : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z n i) (δ n),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) z‖ ^ 2) ≤ ENNReal.ofReal A)
    {x y : ℕ → X} (hx : ∀ n, x n ∈ T₀ ∩ T₁) (hy : ∀ n, y n ∈ T₀ ∩ T₁)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e (v n z)) (e (x n)) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (e (v n z)) (e (y n)) < ε) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B : Fin m → Set (ℝ × ℝ))
      (w : Fin m → ℝ × ℝ → X) (p : Fin (m + 1) → X),
      StrictMono ψ ∧ (∀ i j, i ≠ j → Tendsto (fun n => |c n i - c n j|) atTop atTop) ∧
      (∀ j, (∃ i, IsStripSolution T₀ T₁ (F i) univ (w j)) ∧
        dirichletIntegral (e ∘ w j) univ ≤ ENNReal.ofReal A ∧
        IsPuncturedLimit (fun n z => e (v (ψ n) (z.1, z.2 + c n j))) 0 (B j) (e ∘ w j) ∧
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B j, ∃ r > 0, ∀ᶠ n in atTop, ∀ i, Disjoint (closedBall z r)
          (closedBall ((Z (ψ n) i).1, (Z (ψ n) i).2 - c n j) (δ (ψ n)))) ∧
      (∀ i, p i ∈ T₀ ∩ T₁) ∧ (∀ n, p 0 = x (ψ n)) ∧ (∀ n, p (Fin.last m) = y (ψ n)) ∧
      ∀ i, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
          dist (e (w i z)) (e (p i.castSucc)) < ε) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
          dist (e (w i z)) (e (p i.succ)) < ε) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hSc : IsClosed S := isClosed_Icc.prod isClosed_univ
  obtain ⟨q, hq, hbd⟩ := exists_quantum_deriv_bound_on T hfam
  have hbd' : ∀ (k : ℕ), ∀ s > 0, ∃ C, ∀ i u, IsStripSolution T₀ T₁ (F i) univ u →
      ∀ z, squareIntegral (e ∘ u) z s < ENNReal.ofReal q →
        ∀ p ∈ S ∩ closedBall z (s / 4), ‖iteratedFDerivWithin ℝ k (e ∘ u) S p‖ ≤ C :=
    fun k s hs => (hbd k s hs).imp fun C hC i u hu z => hC i univ u hu z (subset_univ _)
  obtain ⟨ρ, hρ, -, hsep⟩ := exists_separation (T.finite_inter.image e) one_pos
  obtain ⟨θ, hθ, hquiet⟩ := exists_quiet_window T hq hbd' (half_pos hρ)
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ (X := X)).exists_bound_of_continuousOn
    T.isClosedEmbedding.continuous.continuousOn
  set M := max M₀ 1
  have hM : (0 : ℝ) < M := lt_max_of_lt_right one_pos
  have hA' : ENNReal.ofReal (max A 0) = ENNReal.ofReal A := by simp
  have hcd : ∀ {i u}, IsStripSolution T₀ T₁ (F i) univ u → ContDiffOn ℝ ∞ (e ∘ u) S := fun hu =>
    (hu.contDiffOn_embedding T.contMDiff).mono fun z hz => ⟨hz, mem_univ _⟩
  -- the squares, and the maps made constant on them
  let K : ℕ → Set (ℝ × ℝ) := fun n => ⋃ i, closedBall (Z n i) (δ n)
  choose v' hv'eq hv' hAv' using fun n => exists_eqOn_off_squares e (hD n) (hv n) (hA n) (x n)
  -- continuous maps that agree with them off the open squares
  have hext : ∀ n, ∃ f : ℝ × ℝ → W, ContinuousOn f S ∧ (∀ z, ‖f z‖ ≤ M) ∧
      EqOn f (e ∘ v n) (S \ ⋃ i, ball (Z n i) (δ n)) := fun n => by
    set s := S \ ⋃ i, ball (Z n i) (δ n)
    have hcont : ContinuousOn (e ∘ v n) s := T.isClosedEmbedding.continuous.comp_continuousOn
      ((hv n).contMDiffOn.continuousOn.mono fun z hz => ⟨hD n hz, hz.1⟩)
    obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq
      (hSc.sdiff (isOpen_iUnion fun i => isOpen_ball)) ⟨_, hcont.domRestrict⟩
    refine ⟨fun z => (M / max M ‖G z‖) • G z, ?_, fun z => ?_, fun z hz => ?_⟩
    · refine Continuous.continuousOn (Continuous.smul (continuous_const.div
        (continuous_const.max G.continuous.norm) fun z => ?_) G.continuous)
      exact (hM.trans_le (le_max_left _ _)).ne'
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM.le (le_max_of_le_left hM.le)),
        div_mul_eq_mul_div, div_le_iff₀ (hM.trans_le (le_max_left _ _))]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hM.le
    · have hz' : G z = e (v n z) := DFunLike.congr_fun hG ⟨z, hz⟩
      have hle : ‖e (v n z)‖ ≤ M := (hM₀ _ (mem_univ _)).trans (le_max_left _ _)
      simp [hz', max_eq_left hle, hM.ne']
  choose f hfc hfM hfeq using hext
  -- translates of a subsequence have punctured limits among the solutions
  let N : Set (ℝ × ℝ → W) := {g | ∃ i u, IsStripSolution T₀ T₁ (F i) univ u ∧ g = e ∘ u}
  have hcompact : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ → ∃ (χ : ℕ → ℕ) (B : Set (ℝ × ℝ)),
      ∃ g ∈ N, StrictMono χ ∧
        IsPuncturedLimit (fun k z => f (φ (χ k)) (z.1, z.2 + τ (χ k))) 0 B g ∧
        IsPuncturedLimit (fun k z => (e ∘ v' (φ (χ k))) (z.1, z.2 + τ (χ k))) 0 B g := by
    intro φ τ hφ
    obtain ⟨χ, B, i, g, hχ, hg, -, hlim', havoid⟩ := T.exists_subseq_limit_off_squares hfam hshift
      hsub hδ hv' hAv' hφ.tendsto_atTop τ
    refine ⟨χ, B, e ∘ g, ⟨i, g, hg, rfl⟩, hχ, hlim'.congr_eventually fun z hz => ?_, hlim'⟩
    obtain ⟨s, hs, hev⟩ := havoid z hz
    refine ⟨s, hs, hev.mono fun k hk p hp => ?_⟩
    have hpK : (p.1, p.2 + τ (χ k)) ∉ K (φ (χ k)) := fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      refine disjoint_left.1 (hk j) hp.1 ?_
      rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hj ⊢
      rwa [show p.2 - ((Z (φ (χ k)) j).2 - τ (χ k)) = p.2 + τ (χ k) - (Z (φ (χ k)) j).2 by ring]
    show e (v' _ (p.1, p.2 + τ (χ k))) = f (φ (χ k)) (p.1, p.2 + τ (χ k))
    rw [hv'eq _ hpK]
    exact (hfeq (φ (χ k)) (x := (p.1, p.2 + τ (χ k))) ⟨⟨hp.2.1, mem_univ _⟩,
      fun h => hpK (iUnion_mono (fun i => ball_subset_closedBall) h)⟩).symm
  -- far out there are no squares
  have hfar : ∀ n, ∃ R : ℝ, ∀ z : ℝ × ℝ, z ∈ ⋃ i, ball (Z n i) (δ n) → |z.2| < R := fun n => by
    obtain ⟨R, hR⟩ := (finite_range fun i => |(Z n i).2| + δ n).bddAbove
    refine ⟨R, fun z hz => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hi
    linarith [hR ⟨i, rfl⟩, hi.2, abs_sub_abs_le_abs_sub z.2 (Z n i).2]
  have hend : ∀ n (l : X), (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e (v n z)) (e l) < ε) → ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (f n z) (e l) < ε := fun n l h ε hε => by
    obtain ⟨R, hR⟩ := h ε hε
    obtain ⟨R', hR'⟩ := hfar n
    refine ⟨max R R', fun z hz => ?_⟩
    have h2 : z.2 ≤ -max R R' := hz.2
    rw [hfeq n ⟨⟨hz.1, mem_univ _⟩, fun h => by
      linarith [hR' z h, le_max_right R R', neg_abs_le z.2]⟩]
    exact hR z ⟨hz.1, show z.2 ≤ -R by linarith [le_max_left R R']⟩
  have hend' : ∀ n (l : X), (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (e (v n z)) (e l) < ε) → ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (f n z) (e l) < ε := fun n l h ε hε => by
    obtain ⟨R, hR⟩ := h ε hε
    obtain ⟨R', hR'⟩ := hfar n
    refine ⟨max R R', fun z hz => ?_⟩
    have h2 : max R R' ≤ z.2 := hz.2
    rw [hfeq n ⟨⟨hz.1, mem_univ _⟩, fun h => by
      linarith [hR' z h, le_max_right R R', le_abs_self z.2]⟩]
    exact hR z ⟨hz.1, show R ≤ z.2 by linarith [le_max_left R R']⟩
  obtain ⟨φ, m, g, c, B, w₀, hφ, -, hgap, hwin, hgQ, hg0, hgm, hchain⟩ :=
    exists_exit_windows (f := f) (h := fun n => e ∘ v' n) (N := N) (Q := e '' (T₀ ∩ T₁))
      (A := max A 0) (M := M) (θ := θ) (ρ := ρ) (le_max_right _ _) hθ hρ
      (T.finite_inter.image e) hsep hfc (fun n z _ => hfM n z)
      (fun n => (hAv' n).trans_eq hA'.symm) (x := fun n => e (x n)) (y := fun n => e (y n))
      (fun n => mem_image_of_mem e (hx n)) (fun n => mem_image_of_mem e (hy n))
      (fun n => hend n _ (hbot n)) (fun n => hend' n _ (htop n))
      (fun g hg => by
        obtain ⟨i, u, hu, rfl⟩ := hg
        exact (hcd hu).of_le (WithTop.coe_le_coe.2 le_top))
      hcompact
      (fun g hg hgA => by
        obtain ⟨i, u, hu, rfl⟩ := hg
        obtain ⟨a, ha, b, hb, h1, h2⟩ := exists_ends_of_finite_energy T hq hbd' hu
          (hgA.trans_lt ENNReal.ofReal_lt_top).ne
        exact ⟨e a, mem_image_of_mem e ha, e b, mem_image_of_mem e hb, h1, h2⟩)
      (fun g hg _ hle => by
        obtain ⟨i, u, hu, rfl⟩ := hg
        obtain ⟨a, ha, hd⟩ := hquiet i u hu hle
        exact ⟨e a, mem_image_of_mem e ha, (dist_sliceMean_le (hcd hu).continuousOn
          fun s hs => (hd s hs).le).trans_lt (half_lt_self hρ)⟩)
      fun _ => 0
  choose i' u hu hwu using fun j : Fin m => (hwin j).1
  choose a ha hga using fun i : Fin (m + 1) => hgQ i (Nat.le_of_lt_succ i.2)
  -- the limits of the centres in the windows
  obtain ⟨σ, hσ, hcen⟩ : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j : ℕ, ∃ B' : Set (ℝ × ℝ), B'.Finite ∧
      ∀ z ∉ B', ∃ s > 0, ∀ᶠ n in atTop, ∀ i, Disjoint (closedBall z s)
        (closedBall ((Z (φ (σ n)) i).1, (Z (φ (σ n)) i).2 - c j (σ n)) (δ (φ (σ n)))) := by
    refine exists_subseq_forall (fun j χ hχ => ?_) fun j χ χ' τ hQ hτ hev => ?_
    · obtain ⟨η, B', hη, hB', h⟩ := exists_subseq_avoids
        (fun n i => ((Z (φ (χ n)) i).1, (Z (φ (χ n)) i).2 - c j (χ n)))
        (δ := fun n => δ (φ (χ n))) (hδ.comp (hφ.comp hχ).tendsto_atTop)
      exact ⟨η, hη, B', hB', h⟩
    · obtain ⟨B', hB', h⟩ := hQ
      exact ⟨B', hB', fun z hz => (h z hz).imp fun s hs =>
        ⟨hs.1, ((hτ.eventually hs.2).and hev).mono fun n hn i => by rw [hn.2]; exact hn.1 i⟩⟩
  choose B₁ hB₁ havoid using hcen
  refine ⟨φ ∘ σ, m, fun n j => c j (σ n), fun j => B j ∪ B₁ j ∩ S, u, a, hφ.comp hσ,
    fun i j hij => (hgap i i.2 j j.2 (Fin.val_ne_of_ne hij)).comp hσ.tendsto_atTop,
    fun j => ⟨⟨i' j, hu j⟩, hwu j ▸ (hwin j).2.1.trans_eq hA', ?_, fun z hz => ?_⟩, ha,
    fun n => T.isClosedEmbedding.injective ((hga 0).trans (hg0 _)),
    fun n => T.isClosedEmbedding.injective ((hga (Fin.last m)).trans (hgm _)), fun i => ?_⟩
  · refine (hwu j ▸ ((hwin j).2.2.of_eventually_eq hσ.tendsto_atTop
      (Eventually.of_forall fun n => rfl)).union (hB₁ j)).congr_eventually fun z hz => ?_
    obtain ⟨s, hs, hev⟩ := havoid j z fun h => hz.2 (Or.inr ⟨h, hz.1⟩)
    refine ⟨s, hs, hev.mono fun n hn p hp => ?_⟩
    refine congrArg e (hv'eq _ fun h => ?_)
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    refine disjoint_left.1 (hn i) hp.1 ?_
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hi ⊢
    rwa [show p.2 - ((Z (φ (σ n)) i).2 - c j (σ n)) = p.2 + c j (σ n) - (Z (φ (σ n)) i).2 by ring]
  · exact havoid j z fun h => hz.2 (Or.inr ⟨h, hz.1⟩)
  · obtain ⟨h1, h2, z, hz, hne⟩ := hchain i i.2
    rw [hwu i] at h1 h2 hne
    have e1 : g i = e (a i.castSucc) := (hga i.castSucc).symm
    have e2 : g (i + 1) = e (a i.succ) := (hga i.succ).symm
    rw [e1] at h1 hne
    rw [e2] at h2
    exact ⟨h1, h2, z, hz, fun h => hne (congrArg e h)⟩

end FloerAnalysis
