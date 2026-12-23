/-
The end of a limit of solutions on growing bands.
-/
import Canon.Lemmas.FloerAnalysis.TRI.SolutionLimit

/-!
# The ends of a stretching neck

When the bands on which the solutions of the translation invariant equation live grow in one
direction to fill an end of the strip, a pointwise limit is a solution on that end and, with
bounded Dirichlet integral, converges there to a common point of the two boundary sets.

## Main results

* `FloerAnalysis.exists_end_of_tendsto_bands`: the end of the limit.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set X} {e : X → W}

/-- **The end of a limit on growing bands.**  Solutions of the equation of the path `P` on open
sets `D n` that eventually contain every band `R - 2 < σ t < B`, with bounded derivatives and
Dirichlet integral, have limits that converge at the end `σ t → ∞`. -/
theorem exists_end_of_tendsto_bands (T : IsStripTarget (E := E) T₀ T₁ e)
    {P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hP : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P z.1) (z, y))))
    {D : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsStripSolution T₀ T₁ (fun z => P z.1) (D n) (v n)) {C : ℝ → ℕ → ℝ}
    (hC : ∀ r > (0 : ℝ), ∀ k n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D n →
      ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C r k)
    {A : ℝ} (hA : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {R : ℝ}
    (hD : ∀ B : ℝ, ∀ᶠ n in atTop, ∀ z : ℝ × ℝ, R - 2 < σ * z.2 → σ * z.2 < B → z ∈ D n)
    {g : ℝ × ℝ → X} (hlim : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R - 2 < σ * z.2 →
      Tendsto (fun n => v n z) atTop (𝓝 (g z))) :
    ∃ q ∈ T₀ ∩ T₁, ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R',
      dist (e (g z)) (e q) < ε := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set Dtop : Set (ℝ × ℝ) := {z | R - 2 < σ * z.2} with hDtop
  have hDto : IsOpen Dtop := isOpen_lt continuous_const (continuous_const.mul continuous_snd)
  -- the limit on each band
  have hband : ∀ B : ℝ, IsStripSolution T₀ T₁ (fun z => P z.1)
        {z : ℝ × ℝ | R - 2 < σ * z.2 ∧ σ * z.2 < B} g ∧
      (∀ r > (0 : ℝ), ∀ k, ∀ z ∈ S, closedBall z r ⊆ {z : ℝ × ℝ | R - 2 < σ * z.2 ∧ σ * z.2 < B} →
        ‖iteratedFDerivWithin ℝ k (e ∘ g) S z‖ ≤ C r k) ∧
      ∀ z ∈ {z : ℝ × ℝ | R - 2 < σ * z.2 ∧ σ * z.2 < B} ∩ Ioo (0 : ℝ) 1 ×ˢ univ,
        Tendsto (fun n => fderiv ℝ (e ∘ v n) z) atTop (𝓝 (fderiv ℝ (e ∘ g) z)) := by
    intro B
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hD B)
    have hDB : IsOpen {z : ℝ × ℝ | R - 2 < σ * z.2 ∧ σ * z.2 < B} :=
      hDto.inter (isOpen_lt (continuous_const.mul continuous_snd) continuous_const)
    have hsub : ∀ n, {z : ℝ × ℝ | R - 2 < σ * z.2 ∧ σ * z.2 < B} ⊆ D (n + N) := fun n z hz =>
      hN (n + N) (Nat.le_add_left N n) z hz.1 hz.2
    obtain ⟨h1, h2, h3⟩ := isStripSolution_of_tendsto_bounded T (J := fun _ z => P z.1)
      (J' := fun z => P z.1) (v := fun n => v (n + N)) (C := C) (g := g)
      (fun x z hz _ y hy => hP x z hz y hy) hDB
      (fun n => (hv (n + N)).mono hDB (hsub n))
      (fun r hr k n z hz hzD => hC r hr k (n + N) z hz (hzD.trans (hsub n)))
      fun z hz => (hlim z hz.2 hz.1.1).comp (tendsto_add_atTop_nat N)
    exact ⟨h1, h2, fun z hz => (tendsto_add_atTop_iff_nat N).1 (h3 z hz)⟩
  have hg : IsStripSolution T₀ T₁ (fun z => P z.1) Dtop g := by
    refine ⟨hDto, fun z hz => ?_,
      fun z hz => (hband (σ * z.2 + 1)).1.equation z ⟨⟨hz.1, lt_add_one _⟩, hz.2⟩,
      fun t ht => (hband (σ * t + 1)).1.edge_zero t ⟨ht, lt_add_one _⟩,
      fun t ht => (hband (σ * t + 1)).1.edge_one t ⟨ht, lt_add_one _⟩⟩
    obtain ⟨h1, -, -⟩ := hband (σ * z.2 + 1)
    refine (h1.contMDiffOn z ⟨⟨hz.1, lt_add_one _⟩, hz.2⟩).mono_of_mem_nhdsWithin
      (inter_mem (nhdsWithin_le_nhds (h1.isOpen.mem_nhds ⟨hz.1, lt_add_one _⟩)) ?_)
    exact mem_of_superset self_mem_nhdsWithin fun p hp => hp.2
  have hgC : ∀ r > (0 : ℝ), ∀ k, ∀ z ∈ S, closedBall z r ⊆ Dtop →
      ‖iteratedFDerivWithin ℝ k (e ∘ g) S z‖ ≤ C r k := fun r hr k z hz hzD =>
    (hband (σ * z.2 + r + 1)).2.1 r hr k z hz fun w hw => ⟨hzD hw, by
      have h := (le_max_right _ _).trans (Prod.dist_eq.symm.trans_le (mem_closedBall.1 hw))
      rw [Real.dist_eq, abs_le] at h
      rcases hσ with rfl | rfl <;> linarith [h.1, h.2]⟩
  refine exists_end_of_solution T hDto hg hgC hσ (R := R) (fun z _ hzR w hw => ?_) ?_
  · have h := (le_max_right _ _).trans (Prod.dist_eq.symm.trans_le (mem_closedBall.1 hw))
    rw [Real.dist_eq, abs_le] at h
    show R - 2 < σ * w.2
    rcases hσ with rfl | rfl <;> linarith [h.1, h.2]
  · refine (lt_of_le_of_lt (dirichletIntegral_le_of_tendsto_on (f := fun n => e ∘ v n)
      (measurableSet_halfLine σ R) (fun z hz => (hband (σ * z.2 + 1)).2.2 z
        ⟨⟨by linarith [show R ≤ σ * z.2 from hz.2], lt_add_one _⟩, hz.1, mem_univ _⟩)
      fun n => (lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans (hA n))
      ENNReal.ofReal_lt_top).ne

end FloerAnalysis
