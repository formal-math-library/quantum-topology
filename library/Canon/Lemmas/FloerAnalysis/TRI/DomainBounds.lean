/-
Derivative bounds on a part of the strip, for structures that are only locally a family.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DerivBounds

/-!
# Bounds on a part of the strip

Pulled back to the strip, the structures of a polygon have bounded derivatives only away from the
punctures.  It is enough for the compactness theory that at every distance from the boundary of
the domain they agree with a family of structures on the whole strip: then solutions with small
energy on small discs have bounds on all derivatives at every distance from that boundary.

## Main definitions

* `FloerAnalysis.IsLocalStructureFamily`: agreement with families away from the boundary.

## Main results

* `FloerAnalysis.exists_deriv_bound_away`: the bounds.
* `FloerAnalysis.exists_gradient_bound_away`, `FloerAnalysis.exists_lipschitz_gradient_away`:
  the first two of them, for the gradient.
-/

open Set Metric MeasureTheory
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {D : Set (ℝ × ℝ)} {v : ι → ℝ × ℝ → X}

/-- At every distance from the boundary of `D` the structures `J i` agree with a family of
structures for compactness on the whole strip. -/
def IsLocalStructureFamily (T₀ T₁ : Set X) (D : Set (ℝ × ℝ))
    (J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∀ δ > (0 : ℝ), ∃ J' : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
    IsStructureFamily T₀ T₁ J' ∧
      ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z δ ⊆ D → J' i z = J i z

/-- **Bounds on all derivatives away from the boundary.** -/
theorem exists_deriv_bound_away [CompactSpace X] (hT : IsStripTarget (E := E) T₀ T₁ e)
    (hJ : IsLocalStructureFamily T₀ T₁ D J) (hv : ∀ i, IsStripSolution T₀ T₁ (J i) D (v i))
    (hsmall : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ i,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r, closedBall z δ ⊆ D →
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ v i) w‖ ^ 2) ≤ ENNReal.ofReal η)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ C : ℝ, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D →
      ‖iteratedFDerivWithin ℝ k (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C := by
  obtain ⟨J', hJ', hJeq⟩ := hJ (r / 2) (half_pos hr)
  set D' := interior {z | closedBall z (r / 2) ⊆ D}
  have hsub : D' ⊆ D := fun z hz => interior_subset hz (mem_closedBall_self (by linarith))
  have hv' : ∀ i, IsStripSolution T₀ T₁ (J' i) D' (v i) := fun i => by
    refine ⟨isOpen_interior, (hv i).contMDiffOn.mono (inter_subset_inter_left _ hsub),
      fun z hz => ?_, fun t ht => (hv i).edge_zero t (hsub ht),
      fun t ht => (hv i).edge_one t (hsub ht)⟩
    rw [hJeq i z ⟨Ioo_subset_Icc_self hz.2.1, mem_univ _⟩ (interior_subset hz.1)]
    exact (hv i).equation z ⟨hsub hz.1, hz.2⟩
  have hsmall' : ∀ η > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ s ≤ r₀, closedBall z s ⊆ D' → ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ v i) w‖ ^ 2) ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨r₀, hr₀, h⟩ := hsmall η hη (r / 2) (half_pos hr)
    refine ⟨r₀, hr₀, fun i z hz s hs hD' => ?_⟩
    rcases lt_or_ge s 0 with hs0 | hs0
    · simp [closedBall_eq_empty.2 hs0]
    · exact h i z hz s hs (interior_subset (hD' (mem_closedBall_self hs0)))
  obtain ⟨C, hC⟩ := exists_deriv_bound_of_small_energy hT hJ' hv' isCompact_univ
    (fun i z _ => mem_univ _) hsmall' (r := r / 4) (by positivity) k
  refine ⟨C, fun i z hz hD => hC i z hz fun w hw => mem_interior.2 ⟨ball z (r / 2),
    fun p hp => (closedBall_subset_closedBall' (by linarith [mem_ball.1 hp])).trans hD,
    isOpen_ball, closedBall_subset_ball (by linarith) hw⟩⟩

omit [TopologicalSpace X] in
/-- The gradient is bounded away from the boundary. -/
theorem exists_gradient_bound_away {C : ℝ → ℕ → ℝ}
    (hC : ∀ r > (0 : ℝ), ∀ k, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D →
      ‖iteratedFDerivWithin ℝ k (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C r k)
    {r : ℝ} (hr : 0 < r) :
    ∃ M, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D →
      ‖fderivWithin ℝ (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ M :=
  ⟨C r 1, fun i z hz hD => by
    rw [← norm_iteratedFDerivWithin_one _ (((uniqueDiffOn_Icc zero_lt_one).prod
      uniqueDiffOn_univ) z hz)]
    exact hC r hr 1 i z hz hD⟩

omit [FiniteDimensional ℝ E] in
/-- The norm of the gradient is Lipschitz at a small scale away from the boundary. -/
theorem exists_lipschitz_gradient_away (hT : IsStripTarget (E := E) T₀ T₁ e)
    (hv : ∀ i, IsStripSolution T₀ T₁ (J i) D (v i)) {C : ℝ → ℕ → ℝ}
    (hC : ∀ r > (0 : ℝ), ∀ k, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D →
      ‖iteratedFDerivWithin ℝ k (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C r k)
    {r : ℝ} (hr : 0 < r) :
    ∃ K, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D →
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ closedBall z (r / 2),
        |‖fderivWithin ℝ (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) w‖ -
          ‖fderivWithin ℝ (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖| ≤ K * dist w z := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  refine ⟨C (r / 2) 2, fun i z hz hD w hw => ?_⟩
  have hhalf : closedBall z (r / 2) ⊆ D := (closedBall_subset_closedBall (by linarith)).trans hD
  have hf : ContDiffOn ℝ ∞ (e ∘ v i) (S ∩ D) := (hv i).contDiffOn_embedding hT.contMDiff
  have hdiff : ∀ y ∈ S ∩ closedBall z (r / 2),
      DifferentiableWithinAt ℝ (fderivWithin ℝ (e ∘ v i) S) S y := by
    intro y hy
    have hDo := (hv i).isOpen
    have h := (((hf.of_le (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)).fderivWithin
      (hu.inter hDo) (m := 1) (by norm_num)).differentiableOn one_ne_zero y
        ⟨hy.1, hhalf hy.2⟩).congr (fun p hp => (fderivWithin_inter (hDo.mem_nhds hp.2)).symm)
      (fderivWithin_inter (hDo.mem_nhds (hhalf hy.2))).symm
    exact (differentiableWithinAt_inter (hDo.mem_nhds (hhalf hy.2))).1 h
  have hbound : ∀ y ∈ S ∩ closedBall z (r / 2),
      ‖fderivWithin ℝ (fderivWithin ℝ (e ∘ v i) S) S y‖ ≤ C (r / 2) 2 := fun y hy => by
    rw [← norm_iteratedFDerivWithin_one _ (hu y hy.1),
      norm_iteratedFDerivWithin_fderivWithin hu hy.1]
    exact hC _ (half_pos hr) 2 i y hy.1
      ((closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hy.2])).trans hD)
  have h := ((((convex_Icc _ _).prod convex_univ)).inter
    (convex_closedBall z (r / 2))).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (hdiff y hy).hasFDerivWithinAt.mono inter_subset_left) hbound
    ⟨hz, mem_closedBall_self (by linarith)⟩ hw
  rw [← dist_eq_norm w z] at h
  exact (abs_norm_sub_norm_le _ _).trans h

end FloerAnalysis
