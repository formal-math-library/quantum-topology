/-
Translates of solutions deep in an end of a polygon subconverge to strips.
-/
import Canon.Lemmas.FloerAnalysis.CPT.BoundedStrip

/-!
# Translates in an end

Let solutions of the equation of the strip be given on open sets `D n`, with bounded derivatives
at distance one from their boundaries and bounded Dirichlet integral, and let windows of time around
times `τ n` lie, for large `n`, in the part of `D n` where the structures are paths.  Then the
translates by `τ n` subconverge on bounded intervals of time to a bounded strip of the limit path.
This is how strips break off at a vertex of a polygon.

## Main results

* `FloerAnalysis.IsStripSolution.translate_preimage`: translation in time, on any open set.
* `FloerAnalysis.exists_subseq_end_translates`: the subsequence.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Pointwise

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T₀ T₁ : Set X} {e : X → W}

/-- A translate of a solution is a solution for the translated structures. -/
theorem IsStripSolution.translate_preimage
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} (h : IsStripSolution T₀ T₁ J D v) (a : ℝ) :
    IsStripSolution T₀ T₁ (fun z => J (z + (0, a))) ((fun z => z + (0, a)) ⁻¹' D)
      fun z => v (z + (0, a)) := by
  have hc : Continuous fun z : ℝ × ℝ => z + ((0 : ℝ), a) := continuous_id.add continuous_const
  refine ⟨h.isOpen.preimage hc, ?_, fun z hz => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine h.contMDiffOn.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun z hz => ?_
    exact ⟨hz.1, by simpa using hz.2.1, mem_univ _⟩
  · have hz' : z + ((0 : ℝ), a) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
      ⟨by simpa using hz.2.1, mem_univ _⟩
    have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (z + ((0 : ℝ), a)) :=
      (h.contMDiffOn.contMDiffAt (inter_mem (h.isOpen.mem_nhds hz.1)
        (Icc_prod_univ_mem_nhds hz'))).mdifferentiableAt (by simp)
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ => z + ((0 : ℝ), a)) z :=
      ((differentiableAt_id).add_const _).mdifferentiableAt
    have hmf : ∀ b : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => v (z + (0, a))) z b =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (z + (0, a)) b := fun b => by
      rw [show (fun z => v (z + ((0 : ℝ), a))) = v ∘ fun z => z + ((0 : ℝ), a) from rfl,
        mfderiv_comp z hvd hd, mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
      rfl
    erw [hmf, hmf]
    exact h.equation _ ⟨hz.1, hz'⟩
  · simpa using h.edge_zero (t + a) (by simpa using ht)
  · simpa using h.edge_one (t + a) (by simpa using ht)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] in
/-- Translation moves the derivatives within the closed strip. -/
theorem iteratedFDerivWithin_translate_strip (f : ℝ × ℝ → W) (a : ℝ) (k : ℕ) (z : ℝ × ℝ) :
    iteratedFDerivWithin ℝ k (fun y => f (y.1, y.2 + a)) (Icc (0 : ℝ) 1 ×ˢ univ) z =
      iteratedFDerivWithin ℝ k f (Icc (0 : ℝ) 1 ×ˢ univ) (z.1, z.2 + a) := by
  have h : ∀ y : ℝ × ℝ, ((y.1, y.2 + a) : ℝ × ℝ) = y + (0, a) := fun y =>
    Prod.ext (by simp) (by simp)
  simp only [h]
  rw [iteratedFDerivWithin_comp_add_right]
  congr 1
  ext y
  simp [mem_vadd_set_iff_neg_vadd_mem]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- **Translates deep in an end subconverge** to a bounded strip of the limit path. -/
theorem exists_subseq_end_translates (T : IsStripTarget (E := E) T₀ T₁ e)
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {P : ℕ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {P' : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hP : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P p.1 z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P' z.1) (z, y))))
    {D : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsStripSolution T₀ T₁ (J n) (D n) (v n))
    {C : ℕ → ℝ} (hC : ∀ k n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z 1 ⊆ D n →
      ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C k)
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A) (τ : ℕ → ℝ)
    (hwin : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      |z.2 - τ n| ≤ R → closedBall z 1 ⊆ D n ∧ J n z = P n z.1) :
    ∃ (ψ : ℕ → ℕ) (w : ℝ × ℝ → X), StrictMono ψ ∧ IsBoundedStrip T₀ T₁ e P' A C w ∧
      (∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ stripBox (-R) R,
        dist (e (v (ψ n) (z.1, z.2 + τ (ψ n)))) (e (w z)) < ε) ∧
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Tendsto
        (fun n => fderiv ℝ (fun z => e (v (ψ n) (z.1, z.2 + τ (ψ n)))) z) atTop
        (𝓝 (fderiv ℝ (e ∘ w) z)) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hadd : ∀ (z : ℝ × ℝ) (a : ℝ), z + ((0 : ℝ), a) = (z.1, z.2 + a) := fun z a =>
    Prod.ext (by simp) (by simp)
  -- the translated solutions, where the structures are paths
  set G : ℕ → Set (ℝ × ℝ) := fun n =>
    interior {z | z ∈ S → J n (z + (0, τ n)) = P n z.1}
  set Dn : ℕ → Set (ℝ × ℝ) := fun n => (fun z => z + ((0 : ℝ), τ n)) ⁻¹' D n ∩ G n
  set v' : ℕ → ℝ × ℝ → X := fun n z => v n (z + (0, τ n))
  have hsol : ∀ n, IsStripSolution T₀ T₁ (fun z => P n z.1) (Dn n) (v' n) := fun n => by
    have h := ((hv n).translate_preimage (τ n)).mono
      (((hv n).translate_preimage (τ n)).isOpen.inter isOpen_interior)
      (inter_subset_left (t := G n))
    refine ⟨h.isOpen, h.contMDiffOn, fun z hz => ?_, h.edge_zero, h.edge_one⟩
    have hJ : J n (z + (0, τ n)) = P n z.1 := interior_subset hz.1.2
      ⟨Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
    exact hJ ▸ h.equation z hz
  have hbd : ∀ z ∈ (univ : Set (ℝ × ℝ)) ∩ S, ∃ r > 0, (∀ᶠ n in atTop, ball z r ⊆ Dn n) ∧
      ∀ k : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ p ∈ S ∩ ball z r,
        ‖iteratedFDerivWithin ℝ k (fun p => e (v' n p)) S p‖ ≤ C := by
    rintro z ⟨-, hz⟩
    refine ⟨1, one_pos, ?_, fun k => ⟨C k, ?_⟩⟩
    · filter_upwards [hwin (|z.2| + 3)] with n hn p hp
      have hball : ∀ q ∈ ball z 2, |q.2| ≤ |z.2| + 2 := fun q hq => by
        have h := (le_max_right _ _).trans (Prod.dist_eq.symm.trans_le (mem_ball.1 hq).le)
        rw [Real.dist_eq] at h
        linarith [abs_sub_abs_le_abs_sub q.2 z.2]
      have hz1 : ((z.1, p.2) : ℝ × ℝ) ∈ ball z 2 := by
        have h := Prod.dist_eq.symm.trans_lt (mem_ball.1 hp)
        rw [mem_ball, Prod.dist_eq, dist_self]
        exact max_lt (by norm_num) (by linarith [(le_max_right _ _).trans h.le])
      refine ⟨?_, ?_⟩
      · -- `p` is at distance one from a point of the strip at the same time
        refine (hn ((z.1, p.2) + (0, τ n)) ⟨by simpa using hz.1, mem_univ _⟩ ?_).1 ?_
        · simpa using (hball _ hz1).trans (by linarith)
        · rw [mem_closedBall, dist_add_right, Prod.dist_eq, dist_self]
          have h := mem_ball.1 hp
          rw [Prod.dist_eq, max_lt_iff] at h
          exact max_le h.1.le zero_le_one
      · refine mem_interior.2 ⟨ball z 2, fun q hq hqS => ?_, isOpen_ball,
          ball_subset_ball (by norm_num) hp⟩
        have := (hn (q + (0, τ n)) ⟨by simpa using hqS.1, mem_univ _⟩
          (by simpa using (hball q hq).trans (by linarith))).2
        simpa using this
    · filter_upwards [hwin (|z.2| + 3)] with n hn p hp
      have h2 : |p.2| ≤ |z.2| + 1 := by
        have h := (le_max_right _ _).trans (Prod.dist_eq.symm.trans_le (mem_ball.1 hp.2).le)
        rw [Real.dist_eq] at h
        linarith [abs_sub_abs_le_abs_sub p.2 z.2]
      have hpS : p + ((0 : ℝ), τ n) ∈ S := ⟨by simpa using hp.1.1, mem_univ _⟩
      rw [show (fun p => e (v' n p)) = fun p => (e ∘ v n) (p.1, p.2 + τ n) from
        funext fun p => congrArg (e ∘ v n) (hadd _ _), iteratedFDerivWithin_translate_strip, ← hadd]
      exact hC k n _ hpS (hn _ hpS (by simpa using h2.trans (by linarith))).1
  obtain ⟨ψ, w, hψ, hw, hval, hders⟩ := T.exists_subseq_isStripSolution
    (J := fun n z => P n z.1) (J' := fun z => P' z.1) hP (v := v') (Dn := Dn) hsol isOpen_univ
    convex_univ hbd
  rw [univ_inter] at hval hders
  have hder : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      Tendsto (fun n => fderiv ℝ (e ∘ v' (ψ n)) z) atTop (𝓝 (fderiv ℝ (e ∘ w) z)) := by
    intro z hz
    have hzS : z ∈ S := ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
    have hone : ∀ f : ℝ × ℝ → W, fderiv ℝ f z = continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W
        (iteratedFDerivWithin ℝ 1 f S z) := fun f => by
      ext <;> simp [S, iteratedFDerivWithin_one_apply (uniqueDiffOn_Icc_prod_univ z hzS),
        fderivWithin_of_mem_nhds (Icc_prod_univ_mem_nhds hz)]
    simp only [hone]
    exact ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
      ((hders 1).tendsto_at hzS)
  refine ⟨ψ, w, hψ, ⟨hw, ?_, fun k z hz => ?_⟩, fun R ε hε => ?_, ?_⟩
  · refine (dirichletIntegral_le_liminf hder MeasurableSet.univ).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
    rw [show e ∘ v' (ψ n) = fun z => (e ∘ v (ψ n)) (z.1, z.2 + τ (ψ n)) from
      funext fun z => congrArg (e ∘ v (ψ n)) (hadd _ _), dirichletIntegral_shift,
      image_univ_of_surjective fun t => ⟨t - τ (ψ n), by simp⟩]
    exact hA _
  · refine le_of_tendsto ((hders k).tendsto_at hz).norm ?_
    have hev := (hwin |z.2|).filter_mono hψ.tendsto_atTop
    filter_upwards [eventually_map.1 hev] with n hn
    have hzn : z + ((0 : ℝ), τ (ψ n)) ∈ S := ⟨by simpa using hz.1, mem_univ _⟩
    rw [show (fun p => e (v' (ψ n) p)) = fun p => (e ∘ v (ψ n)) (p.1, p.2 + τ (ψ n)) from
      funext fun p => congrArg (e ∘ v (ψ n)) (hadd _ _), iteratedFDerivWithin_translate_strip,
      ← hadd]
    exact hC k _ _ hzn (hn _ hzn (by simp)).1
  · have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_Icc.prod isCompact_Icc)).1
        (hval.mono (prod_mono subset_rfl (subset_univ (Icc (-R) R))))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n hn z hz
    rw [dist_comm, ← hadd]
    exact hn z hz
  · intro z hz
    refine (hder z hz).congr fun n => ?_
    congr 1
    funext y
    simp [v', hadd]

end FloerAnalysis
