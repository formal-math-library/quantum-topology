/-
Strips with bounded energy and bounded derivatives.
-/
import Canon.Lemmas.FloerAnalysis.CPT.BreakingStrip
import Canon.Lemmas.FloerAnalysis.CPT.Limit
import Canon.Lemmas.FloerAnalysis.CPT.TamedStrip

/-!
# Strips with bounded energy and derivatives

For structures that depend on `s` only, the solutions on the whole strip with a given bound on the
Dirichlet integral and given bounds on all derivatives form a class that is closed under
translations, and under limits of translates when the structures converge.  It is the class in
which breaking takes place.

## Main definitions

* `FloerAnalysis.IsBoundedStrip T₀ T₁ e J A C v`.

## Main results

* `FloerAnalysis.IsBoundedStrip.shift`: translates are bounded strips with the same bounds.
* `FloerAnalysis.IsBoundedStrip.exists_subseq`: translates of bounded strips subconverge.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Pointwise

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The map `v` of the strip solves the equation of the structures `J s`, its Dirichlet integral,
read by `e`, is at most `A`, and its derivative of order `k` is at most `C k`. -/
structure IsBoundedStrip (T₀ T₁ : Set X) (e : X → W)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (A : ℝ) (C : ℕ → ℝ) (v : ℝ × ℝ → X) : Prop where
  solution : IsStripSolution T₀ T₁ (fun z => J z.1) univ v
  dirichlet_le : dirichletIntegral (e ∘ v) univ ≤ ENNReal.ofReal A
  deriv_le : ∀ k : ℕ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    ‖iteratedFDerivWithin ℝ k (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C k

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [NormedSpace ℝ E] [TopologicalSpace X] in
/-- Translation in time moves the set of times of the Dirichlet integral. -/
theorem dirichletIntegral_shift (f : ℝ × ℝ → W) (a : ℝ) (B : Set ℝ) :
    dirichletIntegral (fun z => f (z.1, z.2 + a)) B = dirichletIntegral f ((· + a) '' B) := by
  have hd : ∀ z, fderiv ℝ (fun z => f (z.1, z.2 + a)) z = fderiv ℝ f (z + (0, a)) := fun z => by
    rw [← fderiv_comp_add_right (f := f) ((0 : ℝ), a)]
    congr 1
    ext ⟨s, t⟩
    simp
  have hpre : (fun z : ℝ × ℝ => z + (0, a)) ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ ((· + a) '' B)) =
      Ioo (0 : ℝ) 1 ×ˢ B := by
    ext ⟨s, t⟩
    simp
  simp only [dirichletIntegral, hd]
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
  rw [← hpre]
  exact (measurePreserving_add_right (volume : Measure (ℝ × ℝ))
    ((0 : ℝ), a)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)
    (fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) _

variable {T₀ T₁ : Set X} {e : X → W}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {A : ℝ} {C : ℕ → ℝ} {v : ℝ × ℝ → X}

/-- Read in the normed space a bounded strip is smooth on the closed strip. -/
theorem IsBoundedStrip.contDiffOn (h : IsBoundedStrip T₀ T₁ e J A C v)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) :
    ContDiffOn ℝ ∞ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have h' := h.solution.contMDiffOn
  rw [univ_inter] at h'
  exact contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn h')

/-- The derivative of a bounded strip in the open strip is at most `C 1`. -/
theorem IsBoundedStrip.norm_fderivWithin_le (h : IsBoundedStrip T₀ T₁ e J A C v) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    ‖fderivWithin ℝ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C 1 := by
  rw [← norm_iteratedFDerivWithin_one _ (uniqueDiffOn_Icc_prod_univ z hz)]
  exact h.deriv_le 1 z hz

/-- A translate of a bounded strip is a bounded strip with the same bounds. -/
theorem IsBoundedStrip.shift (h : IsBoundedStrip T₀ T₁ e J A C v) (a : ℝ) :
    IsBoundedStrip T₀ T₁ e J A C fun z => v (z.1, z.2 + a) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hshift : (fun z : ℝ × ℝ => ((z.1, z.2 + a) : ℝ × ℝ)) = fun z => z + ((0 : ℝ), a) :=
    funext fun z => Prod.ext (by simp) (by simp)
  have hvadd : ((0 : ℝ), a) +ᵥ S = S := by
    ext z
    simp [S, mem_vadd_set_iff_neg_vadd_mem]
  have hd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) fun z : ℝ × ℝ => z + ((0 : ℝ), a) :=
    (differentiable_id.add_const _).mdifferentiable
  refine ⟨⟨isOpen_univ, ?_, fun z hz => ?_, fun t _ => h.solution.edge_zero _ (mem_univ _),
    fun t _ => h.solution.edge_one _ (mem_univ _)⟩, ?_, fun k z hz => ?_⟩
  · refine h.solution.contMDiffOn.comp (ContMDiff.contMDiffOn ?_) fun z hz => ⟨mem_univ _, hz.2⟩
    exact (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff
  · have hz' : (z.1, z.2 + a) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hz.2.1, mem_univ _⟩
    have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (z + ((0 : ℝ), a)) := by
      rw [← congrFun hshift z]
      exact (h.solution.contMDiffOn.contMDiffAt (inter_mem univ_mem
        (Icc_prod_univ_mem_nhds hz'))).mdifferentiableAt (by simp)
    have hv' := h.solution.equation _ ⟨mem_univ _, hz'⟩
    have hmf : ∀ b : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => v (z.1, z.2 + a)) z b =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (z.1, z.2 + a) b := fun b => by
      rw [show (fun z => v (z.1, z.2 + a)) = v ∘ fun z => z + ((0 : ℝ), a) from
        congrArg (v ∘ ·) hshift, mfderiv_comp z hvd hd.mdifferentiableAt, mfderiv_eq_fderiv,
        fderiv_add_const, fderiv_fun_id, show ((z.1, z.2 + a) : ℝ × ℝ) = z + ((0 : ℝ), a) from
        congrFun hshift z]
      rfl
    show (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => v (z.1, z.2 + a)) z (1, 0) : E) +
      J z.1 (v (z.1, z.2 + a))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => v (z.1, z.2 + a)) z (0, 1)) = 0
    erw [hmf, hmf]
    exact hv'
  · refine le_trans (le_of_eq ?_) h.dirichlet_le
    rw [show e ∘ (fun z : ℝ × ℝ => v (z.1, z.2 + a)) = fun z => (e ∘ v) (z.1, z.2 + a) from rfl,
      dirichletIntegral_shift (e ∘ v) a univ, image_univ_of_surjective
      (fun t => ⟨t - a, by simp⟩)]
  · rw [show e ∘ (fun z => v (z.1, z.2 + a)) = fun z => (e ∘ v) (z + ((0 : ℝ), a)) from
      congrArg (e ∘ v ∘ ·) hshift, iteratedFDerivWithin_comp_add_right, hvadd]
    exact h.deriv_le k _ (by simpa [S] using hz)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- **Translates of bounded strips subconverge**, on bounded intervals of time uniformly, to
bounded strips with the same bounds, with convergence of the derivatives in the open strip. -/
theorem IsBoundedStrip.exists_subseq (T : IsStripTarget (E := E) T₀ T₁ e)
    {J : ℕ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => J p.1 z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => J' z.1) (z, y))))
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsBoundedStrip T₀ T₁ e (J n) A C (v n)) (τ : ℕ → ℝ) :
    ∃ (ψ : ℕ → ℕ) (w : ℝ × ℝ → X), StrictMono ψ ∧ IsBoundedStrip T₀ T₁ e J' A C w ∧
      (∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ stripBox (-R) R,
        dist (e (v (ψ n) (z.1, z.2 + τ (ψ n)))) (e (w z)) < ε) ∧
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Tendsto
        (fun n => fderiv ℝ (fun z => e (v (ψ n) (z.1, z.2 + τ (ψ n)))) z) atTop
        (𝓝 (fderiv ℝ (e ∘ w) z)) := by
  set v' : ℕ → ℝ × ℝ → X := fun n z => v n (z.1, z.2 + τ n)
  have hv'b : ∀ n, IsBoundedStrip T₀ T₁ e (J n) A C (v' n) := fun n => (hv n).shift (τ n)
  obtain ⟨ψ, w, hψ, hw, hval, hders⟩ := T.exists_subseq_isStripSolution
    (J := fun n z => J n z.1) (J' := fun z => J' z.1) hJ (v := v') (Dn := fun _ => univ)
    (fun n => (hv'b n).solution) isOpen_univ convex_univ fun z _ =>
      ⟨1, one_pos, Eventually.of_forall fun n => subset_univ _, fun k =>
        ⟨C k, Eventually.of_forall fun n p hp => (hv'b n).deriv_le k p hp.1⟩⟩
  rw [univ_inter] at hval hders
  have hder : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      Tendsto (fun n => fderiv ℝ (e ∘ v' (ψ n)) z) atTop (𝓝 (fderiv ℝ (e ∘ w) z)) := by
    intro z hz
    have hzS : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
    have hone : ∀ f : ℝ × ℝ → W, fderiv ℝ f z = continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W
        (iteratedFDerivWithin ℝ 1 f (Icc (0 : ℝ) 1 ×ˢ univ) z) := fun f => by
      ext <;> simp [iteratedFDerivWithin_one_apply (uniqueDiffOn_Icc_prod_univ z hzS),
        fderivWithin_of_mem_nhds (Icc_prod_univ_mem_nhds hz)]
    simp only [hone]
    exact ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
      ((hders 1).tendsto_at hzS)
  refine ⟨ψ, w, hψ, ⟨hw, ?_, fun k z hz => ?_⟩, fun R ε hε => ?_, hder⟩
  · refine (dirichletIntegral_le_liminf hder MeasurableSet.univ).trans
      (liminf_le_of_frequently_le' ?_)
    exact Frequently.of_forall fun n => (hv'b _).dirichlet_le
  · exact le_of_tendsto ((hders k).tendsto_at hz).norm
      (Eventually.of_forall fun n => (hv'b _).deriv_le k z hz)
  · have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_Icc.prod isCompact_Icc)).1
        (hval.mono (prod_mono subset_rfl (subset_univ (Icc (-R) R))))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n hn z hz
    rw [dist_comm]
    exact hn z hz

end FloerAnalysis
