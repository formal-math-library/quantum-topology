/-
A strip solution read in a chart, up to the edges.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FloerAnalysis.CPT.TamedStrip

/-!
# A strip solution in a chart

Where a solution takes its values in the domain of a chart it is smooth in the chart up to the
edges, solves the equation there up to the edges, and its derivative is bounded by that of its
image in the ambient space.

## Main results

* `FloerAnalysis.IsStructureFamily.continuousOn_chartCoeff`: the coefficients are continuous.
* `FloerAnalysis.IsStripSolution.fderivWithin_chart_equation`: the equation up to the edges.
* `FloerAnalysis.IsStripSolution.norm_fderivWithin_chart_le`: the bound by the ambient derivative.
* `FloerAnalysis.eq_zero_of_totallyReal_bound`: totally real subspaces from the uniform bound.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {φ : OpenPartialHomeomorph X E} {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} {z : ℝ × ℝ}

/-- A subspace with the uniform bound of total reality for `A` meets its image only in zero. -/
theorem eq_zero_of_totallyReal_bound {L : Submodule ℝ E} {A : E →L[ℝ] E} {C : ℝ}
    (h : ∀ y ∈ L, ∀ w ∈ L, ‖y‖ ≤ C * ‖A y - w‖) {y : E} (hy : y ∈ L) (hAy : A y ∈ L) : y = 0 := by
  simpa using h y hy _ hAy

/-- The coefficients of a family of structures in a chart are continuous on the strip times the
target of the chart. -/
theorem IsStructureFamily.continuousOn_chartCoeff (hJ : IsStructureFamily T₀ T₁ J) (i : ι)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) :
    ContinuousOn (chartCoeff φ (J i)) ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ φ.target) := by
  rintro ⟨w, y⟩ ⟨hw, hy⟩
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (φ.open_target.mem_nhds hy)
  refine (((hJ.bounded φ hφ y r hr hsub).1 i).continuousOn (w, y)
    ⟨hw, mem_closedBall_self hr.le⟩).mono_of_mem_nhdsWithin ?_
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y hr))

/-- The part of the strip on which a solution takes its values in the domain of a chart is the
part in an open subset of its domain. -/
theorem IsStripSolution.exists_chart_domain
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hv : IsStripSolution T₀ T₁ J D v) (φ : OpenPartialHomeomorph X E) :
    ∃ U, IsOpen U ∧ U ⊆ D ∧
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w ∈ U ↔ w ∈ D ∧ v w ∈ φ.source := by
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hv.contMDiffOn.continuousOn _ φ.open_source
  refine ⟨U ∩ D, hU.inter hv.isOpen, inter_subset_right, fun w hw => ⟨fun h => ⟨h.2, ?_⟩,
    fun h => ⟨?_, h.1⟩⟩⟩
  · exact ((Set.ext_iff.1 hUeq w).2 ⟨h.1, h.2, hw⟩).1
  · exact ((Set.ext_iff.1 hUeq w).1 ⟨h.2, h.1, hw⟩).1

/-- In a chart a solution is smooth up to the edges. -/
theorem IsStripSolution.contDiffWithinAt_chart
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hv : IsStripSolution T₀ T₁ J D v) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hzD : z ∈ D) (hzS : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hsrc : v z ∈ φ.source) :
    ContDiffWithinAt ℝ ∞ (φ ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) z := by
  have h := ((contMDiffAt_of_mem_maximalAtlas hφ hsrc).comp_contMDiffWithinAt z
    (hv.contMDiffOn z ⟨hzD, hzS⟩))
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hv.isOpen.mem_nhds hzD)) self_mem_nhdsWithin)

/-- **The equation in a chart up to the edges.** -/
theorem IsStripSolution.fderivWithin_chart_equation (hJ : IsStructureFamily T₀ T₁ J) {i : ι}
    (hv : IsStripSolution T₀ T₁ (J i) D v) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hzD : z ∈ D) (hzS : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hsrc : v z ∈ φ.source) :
    fderivWithin ℝ (φ ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) z (1, 0) +
      chartCoeff φ (J i) (z, φ (v z))
        (fderivWithin ℝ (φ ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) z (0, 1)) = 0 := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨U, hU, hUD, hUiff⟩ := hv.exists_chart_domain φ
  have hu : ContDiffOn ℝ ∞ (φ ∘ v) (S ∩ U) := fun w hw =>
    (hv.contDiffWithinAt_chart hφ (hUD hw.2) hw.1 ((hUiff w hw.1).1 hw.2).2).mono inter_subset_left
  have hder : ContinuousOn (fderivWithin ℝ (φ ∘ v) S) (S ∩ U) :=
    (hu.continuousOn_fderivWithin (uniqueDiffOn_Icc_prod_univ.inter hU) (by simp)).congr
      fun w hw => (fderivWithin_inter (hU.mem_nhds hw.2)).symm
  have hA : ContinuousOn (fun w => chartCoeff φ (J i) (w, φ (v w))) (S ∩ U) :=
    (hJ.continuousOn_chartCoeff i hφ).comp (continuousOn_id.prodMk hu.continuousOn) fun w hw =>
      ⟨hw.1, φ.map_source ((hUiff w hw.1).1 hw.2).2⟩
  have hf : ContinuousOn (fun w => fderivWithin ℝ (φ ∘ v) S w (1, 0) +
      chartCoeff φ (J i) (w, φ (v w)) (fderivWithin ℝ (φ ∘ v) S w (0, 1))) (S ∩ U) :=
    (hder.clm_apply continuousOn_const).add (hA.clm_apply (hder.clm_apply continuousOn_const))
  have hzU : z ∈ U := (hUiff z hzS).2 ⟨hzD, hsrc⟩
  have hcl : z ∈ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ U) := by
    rw [inter_comm]
    refine hU.inter_closure ⟨hzU, ?_⟩
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    exact hzS
  have hzero := ((hf z ⟨hzS, hzU⟩).mono (inter_subset_inter_left U
    (prod_mono Ioo_subset_Icc_self Subset.rfl))).mem_closure_image hcl
  refine closure_minimal ?_ isClosed_singleton hzero
  rintro _ ⟨w, ⟨hw, hwU⟩, rfl⟩
  have hwS : w ∈ S := ⟨Ioo_subset_Icc_self hw.1, hw.2⟩
  obtain ⟨hwD, hwsrc⟩ := (hUiff w hwS).1 hwU
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v w :=
    ((hv.contMDiffOn w ⟨hwD, hwS⟩).contMDiffAt (inter_mem (hv.isOpen.mem_nhds hwD)
      (Icc_prod_univ_mem_nhds hw))).mdifferentiableAt (by simp)
  have hnh : S ∈ 𝓝 w := Icc_prod_univ_mem_nhds hw
  simp only [mem_singleton_iff]
  rw [fderivWithin_of_mem_nhds hnh]
  exact fderiv_comp_equation hφ hd hwsrc (hv.equation w ⟨hwD, hw⟩)

/-- The derivative in a chart is bounded by the derivative of the image in the ambient space, with
the constant of the immersion. -/
theorem IsStripSolution.norm_fderivWithin_chart_le
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hv : IsStripSolution T₀ T₁ J D v) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {C : ℝ} (hC0 : 0 ≤ C)
    (hzD : z ∈ D) (hzS : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hsrc : v z ∈ φ.source)
    (hC : ∀ h : E, ‖h‖ ≤ C * ‖fderiv ℝ (e ∘ φ.symm) (φ (v z)) h‖) (h : ℝ × ℝ) :
    ‖fderivWithin ℝ (φ ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) z h‖ ≤
      C * (‖fderivWithin ℝ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ * ‖h‖) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨U, hU, hUD, hUiff⟩ := hv.exists_chart_domain φ
  have hu : DifferentiableWithinAt ℝ (φ ∘ v) S z :=
    (hv.contDiffWithinAt_chart hφ hzD hzS hsrc).differentiableWithinAt (by simp)
  have he' : DifferentiableAt ℝ (e ∘ φ.symm) (φ (v z)) :=
    ((contDiffOn_comp_symm hφ he).contDiffAt
      (φ.open_target.mem_nhds (φ.map_source hsrc))).differentiableAt (by simp)
  have hcomp : fderivWithin ℝ (e ∘ v) S z =
      (fderiv ℝ (e ∘ φ.symm) (φ (v z))).comp (fderivWithin ℝ (φ ∘ v) S z) := by
    refine Eq.trans ?_ (fderiv_comp_fderivWithin (g := e ∘ φ.symm) (f := φ ∘ v) z he' hu
      (uniqueDiffOn_Icc_prod_univ z hzS))
    refine Filter.EventuallyEq.fderivWithin_eq ?_ (by simp [φ.left_inv hsrc])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ((hUiff z hzS).2 ⟨hzD, hsrc⟩)),
      self_mem_nhdsWithin] with w hwU hwS
    simp [φ.left_inv ((hUiff w hwS).1 hwU).2]
  refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have := (fderivWithin ℝ (e ∘ v) S z).le_opNorm h
  rwa [hcomp] at this ⊢

end FloerAnalysis
