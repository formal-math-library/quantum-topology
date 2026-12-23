/-
Limits of solutions with bounded derivatives on a domain in the strip, and their ends.
-/
import Canon.Lemmas.FloerAnalysis.CPT.BoundedStrip
import Canon.Lemmas.FloerAnalysis.TRI.DomainBounds
import Canon.Lemmas.FloerAnalysis.TRI.HalfStripEnd

/-!
# Limits on a domain

A pointwise limit of solutions of converging equations on an open set `D`, with bounded
derivatives at every distance from its boundary, is a solution of the limit equation with the same
bounds; where `D` contains an end of the strip and the Dirichlet integrals are bounded, the limit
converges at that end to a common point of the two boundary sets.

## Main results

* `FloerAnalysis.isStripSolution_of_tendsto_bounded`: the limit is a solution, with the bounds,
  and the first derivatives converge.
* `FloerAnalysis.dirichletIntegral_le_of_tendsto_on`: semicontinuity on a part of the strip.
* `FloerAnalysis.exists_end_of_solution`, `FloerAnalysis.exists_end_of_tendsto_bounded`: the end
  of a bounded solution and of the limit.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Dirichlet integral over a set of times is lower semicontinuous when the derivatives
converge at its points. -/
theorem dirichletIntegral_le_of_tendsto_on [FiniteDimensional ℝ W] {f : ℕ → ℝ × ℝ → W}
    {g : ℝ × ℝ → W} {B : Set ℝ} (hB : MeasurableSet B)
    (h : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ B,
      Tendsto (fun n => fderiv ℝ (f n) z) atTop (𝓝 (fderiv ℝ g z)))
    {A : ℝ≥0∞} (hA : ∀ n, dirichletIntegral (f n) B ≤ A) : dirichletIntegral g B ≤ A := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  refine (le_trans (le_of_eq ?_) (lintegral_liminf_le (u := atTop) fun n =>
    ENNReal.measurable_ofReal.comp ((measurable_fderiv ℝ (f n)).norm.pow_const 2))).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hA))
  exact setLIntegral_congr_fun (measurableSet_Ioo.prod hB) fun z hz =>
    (((ENNReal.continuous_ofReal.tendsto _).comp ((h z hz).norm.pow 2)).liminf_eq).symm

variable [FiniteDimensional ℝ W] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {e : X → W}
  {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {D : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {g : ℝ × ℝ → X} {C : ℝ → ℕ → ℝ}

/-- **A bounded limit is a solution.**  A pointwise limit of solutions of converging equations
with bounded derivatives away from the boundary of `D` solves the limit equation, has the same
bounds, and is the limit of the first derivatives. -/
theorem isStripSolution_of_tendsto_bounded (T : IsStripTarget (E := E) T₀ T₁ e)
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ D → ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (J p.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) J' (z, y))))
    (hD : IsOpen D) (hv : ∀ n, IsStripSolution T₀ T₁ (J n) D (v n))
    (hC : ∀ r > (0 : ℝ), ∀ k, ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D →
      ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C r k)
    (hlim : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, Tendsto (fun n => v n z) atTop (𝓝 (g z))) :
    IsStripSolution T₀ T₁ J' D g ∧
      (∀ r > (0 : ℝ), ∀ k, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D →
        ‖iteratedFDerivWithin ℝ k (e ∘ g) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C r k) ∧
      ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        Tendsto (fun n => fderiv ℝ (e ∘ v n) z) atTop (𝓝 (fderiv ℝ (e ∘ g) z)) := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  -- near every point every subsequence has a subsequence converging to the limit
  have key : ∀ z ∈ D ∩ S, ∃ ρ > 0, ball z ρ ⊆ D ∧ ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∃ (ψ : ℕ → ℕ) (w : ℝ × ℝ → X), IsStripSolution T₀ T₁ J' (ball z ρ) w ∧
        EqOn w g (ball z ρ ∩ S) ∧
        ∀ k, Tendsto (fun n => iteratedFDerivWithin ℝ k (e ∘ v (φ (ψ n))) S z) atTop
          (𝓝 (iteratedFDerivWithin ℝ k (e ∘ w) S z)) := by
    rintro z ⟨hzD, hzS⟩
    obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD z hzD
    set ρ := ε / 4 with hρdef
    have hρ : 0 < ρ := by positivity
    have hsub : ball z ρ ⊆ D := (ball_subset_ball (by linarith)).trans hεD
    refine ⟨ρ, hρ, hsub, fun φ hφ => ?_⟩
    -- the equations, extended outside `D` by their values at the centre
    set K : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
      fun n p => if p ∈ D then J (φ n) p else J (φ n) z with hK
    set K' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
      fun p => if p ∈ D then J' p else J' z with hK'
    have hcoef : ∀ (x : X), ∀ p ∈ S, ∀ y ∈ (chartAt E x).target,
        Tendsto (fun q : ℕ × E => chartCoeff (chartAt E x) (K q.1) (p, q.2)) (atTop ×ˢ 𝓝 y)
          (𝓝 (chartCoeff (chartAt E x) K' (p, y))) := by
      intro x p hp y hy
      have hcomp : Tendsto (fun q : ℕ × E => (φ q.1, q.2)) (atTop ×ˢ 𝓝 y) (atTop ×ˢ 𝓝 y) :=
        (hφ.comp tendsto_fst).prodMk tendsto_snd
      by_cases hpD : p ∈ D
      · have h : Tendsto (fun q : ℕ × E => chartCoeff (chartAt E x) (J (φ q.1)) (p, q.2))
            (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) J' (p, y))) :=
          (hJ x p hp hpD y hy).comp hcomp
        simp only [chartCoeff, hK, hK', if_pos hpD] at h ⊢
        exact h
      · have h : Tendsto (fun q : ℕ × E => chartCoeff (chartAt E x) (J (φ q.1)) (z, q.2))
            (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) J' (z, y))) :=
          (hJ x z hzS hzD y hy).comp hcomp
        simp only [chartCoeff, hK, hK', if_neg hpD] at h ⊢
        exact h
    have hsol : ∀ n, IsStripSolution T₀ T₁ (K n) D (v (φ n)) := fun n => by
      refine ⟨hD, (hv _).contMDiffOn, fun p hp => ?_, (hv _).edge_zero, (hv _).edge_one⟩
      simp only [hK, if_pos hp.1]
      exact (hv _).equation p hp
    obtain ⟨ψ, w, hψ, hw, hval, hders⟩ := T.exists_subseq_isStripSolution (J := K) (J' := K')
      hcoef (v := fun n => v (φ n)) (Dn := fun _ => D) hsol (D := ball z ρ) isOpen_ball
      (convex_ball _ _) fun p hp => ⟨ρ, hρ, Eventually.of_forall fun _ =>
        (ball_subset_ball' (by linarith [mem_ball.1 hp.1])).trans hεD, fun k => ⟨C ρ k,
        Eventually.of_forall fun n q hq => hC ρ hρ k _ q hq.1 fun y hy => hεD (mem_ball.2 (by
          linarith [mem_ball.1 hp.1, mem_ball.1 hq.2, mem_closedBall.1 hy, dist_triangle y q z,
            dist_triangle q p z]))⟩⟩
    refine ⟨ψ, w, ?_, fun p hp => T.isClosedEmbedding.injective ?_, fun k =>
      (hders k).tendsto_at ⟨mem_ball_self hρ, hzS⟩⟩
    · refine ⟨hw.isOpen, hw.contMDiffOn, fun p hp => ?_, hw.edge_zero, hw.edge_one⟩
      have h := hw.equation p hp
      simp only [hK', if_pos (hsub hp.1)] at h
      exact h
    · exact tendsto_nhds_unique (hval.tendsto_at hp)
        (((T.isClosedEmbedding.continuous.tendsto _).comp (hlim p ⟨hsub hp.1, hp.2⟩)).comp
          (hφ.comp hψ.tendsto_atTop))
  -- the derivatives of the local limits are those of `g`
  have hders : ∀ z ∈ D ∩ S, ∀ k,
      Tendsto (fun n => iteratedFDerivWithin ℝ k (e ∘ v n) S z) atTop
        (𝓝 (iteratedFDerivWithin ℝ k (e ∘ g) S z)) := by
    intro z hz k
    obtain ⟨ρ, hρ, -, h⟩ := key z hz
    refine tendsto_of_subseq_tendsto fun φ hφ => ?_
    obtain ⟨ψ, w, -, hwg, hders⟩ := h φ hφ
    refine ⟨ψ, ?_⟩
    have hwg' : EqOn (e ∘ g) (e ∘ w) (S ∩ ball z ρ) := fun p hp =>
      (congrArg e (hwg ⟨hp.2, hp.1⟩)).symm
    rw [← iteratedFDerivWithin_inter_open isOpen_ball (mem_ball_self hρ),
      iteratedFDerivWithin_congr hwg' ⟨hz.2, mem_ball_self hρ⟩ k,
      iteratedFDerivWithin_inter_open isOpen_ball (mem_ball_self hρ)]
    exact hders k
  refine ⟨⟨hD, fun z hz => ?_, fun z hz => ?_, fun t ht => ?_, fun t ht => ?_⟩,
    fun r hr k z hz hD' => ?_, fun z hz => ?_⟩
  · obtain ⟨ρ, hρ, -, h⟩ := key z hz
    obtain ⟨ψ, w, hw, hwg, -⟩ := h id tendsto_id
    have hn : ball z ρ ∩ S ∈ 𝓝[D ∩ S] z := inter_mem
      (nhdsWithin_le_nhds (ball_mem_nhds z hρ))
      (mem_of_superset self_mem_nhdsWithin fun p hp => hp.2)
    refine ((hw.contMDiffOn z ⟨mem_ball_self hρ, hz.2⟩).mono_of_mem_nhdsWithin
      hn).congr_of_eventuallyEq
      ?_ (hwg ⟨mem_ball_self hρ, hz.2⟩).symm
    filter_upwards [hn] with p hp using (hwg hp).symm
  · have hzS : z ∈ S := ⟨Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
    obtain ⟨ρ, hρ, -, h⟩ := key z ⟨hz.1, hzS⟩
    obtain ⟨ψ, w, hw, hwg, -⟩ := h id tendsto_id
    have hev : g =ᶠ[𝓝 z] w := eventually_of_mem
      (inter_mem (ball_mem_nhds z hρ) (Icc_prod_univ_mem_nhds hz.2)) fun p hp => (hwg hp).symm
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
    exact hw.equation z ⟨mem_ball_self hρ, hz.2⟩
  · exact T.isClosed_zero.mem_of_tendsto (hlim _ ⟨ht, by simp, trivial⟩)
      (Eventually.of_forall fun n => (hv n).edge_zero t ht)
  · exact T.isClosed_one.mem_of_tendsto (hlim _ ⟨ht, by simp, trivial⟩)
      (Eventually.of_forall fun n => (hv n).edge_one t ht)
  · exact le_of_tendsto (hders z ⟨hD' (mem_closedBall_self hr.le), hz⟩ k).norm
      (Eventually.of_forall fun n => hC r hr k n z hz hD')
  · have hzS : z ∈ S := ⟨Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
    have hone : ∀ f : ℝ × ℝ → W, fderiv ℝ f z = continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W
        (iteratedFDerivWithin ℝ 1 f S z) := fun f => by
      ext <;> simp [S, iteratedFDerivWithin_one_apply (hu z hzS),
        fderivWithin_of_mem_nhds (Icc_prod_univ_mem_nhds hz.2)]
    simp only [hone]
    exact ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
      (hders z ⟨hz.1, hzS⟩ 1)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- **The end of a bounded solution.**  On an end of the strip inside `D` a solution with bounded
derivatives and finite Dirichlet integral converges to a common point of the two boundary sets. -/
theorem exists_end_of_solution [CompactSpace X] (T : IsStripTarget (E := E) T₀ T₁ e) (hD : IsOpen D)
    (hg : IsStripSolution T₀ T₁ J' D g)
    (hgC : ∀ r > (0 : ℝ), ∀ k, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D →
      ‖iteratedFDerivWithin ℝ k (e ∘ g) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C r k)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {R : ℝ}
    (hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → closedBall z 1 ⊆ D)
    (hfin : dirichletIntegral (e ∘ g) (halfLine σ R) ≠ ⊤) :
    ∃ q ∈ T₀ ∩ T₁, ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
      dist (e (g z)) (e q) < ε := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hball : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R, closedBall z 1 ⊆ D := fun z hz =>
    hwin z ⟨hz.1, mem_univ _⟩ hz.2
  have hin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R, z ∈ D ∩ S := fun z hz =>
    ⟨hball z hz (mem_closedBall_self zero_le_one), hz.1, mem_univ _⟩
  obtain ⟨K, hK⟩ := exists_lipschitz_gradient_away (ι := Unit) (J := fun _ => J') (v := fun _ => g)
    T
    (fun _ => hg) (fun r hr k _ => hgC r hr k) (r := 1) one_pos
  have hec := T.isClosedEmbedding.continuous
  have hQ : e '' T₀ ∩ e '' T₁ = e '' (T₀ ∩ T₁) :=
    (image_inter T.isClosedEmbedding.injective).symm
  have hdiff : DifferentiableOn ℝ (e ∘ g) (Icc (0 : ℝ) 1 ×ˢ {x | R < σ * x}) := fun z hz =>
    (((hg.contDiffOn_embedding T.contMDiff).differentiableOn (by simp)) z
      ⟨⟨hz.1, mem_univ _⟩, (hin z ⟨hz.1, show R ≤ σ * z.2 from hz.2.le⟩).1⟩).mono_of_mem_nhdsWithin
      (mem_of_superset self_mem_nhdsWithin fun p hp =>
        ⟨⟨hp.1, mem_univ _⟩, (hin p ⟨hp.1, show R ≤ σ * p.2 from hp.2.le⟩).1⟩)
  have hcont : ContinuousOn (fun z => ‖fderivWithin ℝ (e ∘ g) S z‖)
      (Icc (0 : ℝ) 1 ×ˢ halfLine σ R) :=
    (continuousOn_norm_fderivWithin_inter hu hD
      ((hg.contDiffOn_embedding T.contMDiff).of_le (WithTop.coe_le_coe.2 le_top))).mono
      fun z hz => ⟨(hin z hz).2, (hin z hz).1⟩
  have hbd : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R, ‖fderivWithin ℝ (e ∘ g) S z‖ ≤ C 1 1 :=
    fun z hz => by
      rw [← norm_iteratedFDerivWithin_one _ (hu z ⟨hz.1, mem_univ _⟩)]
      exact hgC 1 one_pos 1 z ⟨hz.1, mem_univ _⟩ (hball z hz)
  obtain ⟨q, hq, hlimq⟩ := exists_tendsto_end_of_finite_energy (δ := 1 / 2) hσ
    (T.isClosed_zero.isCompact.image hec) (T.isClosed_one.isCompact.image hec).isClosed
    (hQ ▸ T.finite_inter.image e) hdiff hcont hbd (by norm_num)
    (fun z hz => hK () z ⟨hz.1, mem_univ _⟩ (hball z hz)) hfin
    (fun t ht => mem_image_of_mem e (hg.edge_zero t
      (hin (0, t) ⟨by simp, show R ≤ σ * t from ht.le⟩).1))
    fun t ht => mem_image_of_mem e (hg.edge_one t
      (hin (1, t) ⟨by simp, show R ≤ σ * t from ht.le⟩).1)
  rw [hQ] at hq
  obtain ⟨q, hq, rfl⟩ := hq
  exact ⟨q, hq, hlimq⟩


/-- **The end of a bounded limit.**  On an end of the strip inside `D` the limit converges to a
common point of the two boundary sets. -/
theorem exists_end_of_tendsto_bounded [CompactSpace X] (T : IsStripTarget (E := E) T₀ T₁ e)
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ D → ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (J p.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) J' (z, y))))
    (hD : IsOpen D) (hv : ∀ n, IsStripSolution T₀ T₁ (J n) D (v n))
    (hC : ∀ r > (0 : ℝ), ∀ k, ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D →
      ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C r k)
    (hlim : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, Tendsto (fun n => v n z) atTop (𝓝 (g z)))
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {R : ℝ}
    (hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → closedBall z 1 ⊆ D) :
    ∃ q ∈ T₀ ∩ T₁, ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
      dist (e (g z)) (e q) < ε := by
  obtain ⟨hg, hgC, hgd⟩ := isStripSolution_of_tendsto_bounded T hJ hD hv hC hlim
  refine exists_end_of_solution T hD hg hgC hσ hwin
    (lt_of_le_of_lt (dirichletIntegral_le_of_tendsto_on (f := fun n => e ∘ v n)
      (measurableSet_halfLine σ R) (fun z hz => hgd z
        ⟨hwin z ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩ hz.2 (mem_closedBall_self zero_le_one),
          hz.1, mem_univ _⟩)
      fun n => (lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans (hA n))
      ENNReal.ofReal_lt_top).ne

end FloerAnalysis
