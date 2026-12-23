/-
Complex structures pulled back by a smooth family of diffeomorphisms of a symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.PulledBackStructure

/-!
# Families of pulled back complex structures

The complex structures of a symmetric product of a Riemann surface pulled back by a smooth family
of diffeomorphisms, over an open subset of any normed space, have smooth coefficients in charts.
Where a diffeomorphism is the identity near a point the structure is not changed.

## Main results

* `FloerAnalysis.GenericCurves.contDiffOn_coefficients_pullbackPath`: the coefficients.
* `FloerAnalysis.GenericCurves.pullbackPath_apply_of_eventuallyEq`: the structure off the support.
-/

open Function HeegaardFloer HeegaardFloer.PathCoefficients Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- **Pulled back complex structures vary smoothly** with the diffeomorphism. -/
theorem contDiffOn_coefficients_pullbackPath {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} (hU : IsOpen U)
    {Θ : P → SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S d}
    (hΘ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : P × SymmetricProductSpace S d => Θ a.1 a.2) (U ×ˢ univ))
    (x₀ : SymmetricProductSpace S d) :
    ContDiffOn ℝ ∞ (fun b : P × (ℝ × (Fin d → ℂ)) => coefficients
      (pullbackPath (Θ b.1) (complexStructurePath (SymmetricProductSpace S d))) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := by
  rintro ⟨b₀, s₀, e₀⟩ ⟨hb₀, -, he₀⟩
  set σ : (Fin d → ℂ) → SymmetricProductSpace S d :=
    ⇑(extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm with hσdef
  set c := chartAt (Fin d → ℂ) (Θ b₀ (σ e₀))
  have hg : ∀ w : P × (Fin d → ℂ), w.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target →
      ContMDiffAt 𝓘(ℝ, P × (Fin d → ℂ)) (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ)) ∞
        (fun w : P × (Fin d → ℂ) => (w.1, σ w.2)) w := fun w hw =>
    (contDiff_fst.contMDiff w).prodMk
      (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hw)).comp w contDiff_snd.contMDiff.contMDiffAt)
  have hΘg : ∀ w : P × (Fin d → ℂ), w.1 ∈ U → w.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target →
      ContMDiffAt 𝓘(ℝ, P × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
        (fun w : P × (Fin d → ℂ) => Θ w.1 (σ w.2)) w := fun w hw1 hw2 =>
    ContMDiffAt.comp (g := fun a : P × SymmetricProductSpace S d => Θ a.1 a.2) w
      (hΘ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hw1, trivial⟩)) (hg w hw2)
  let A : P × (Fin d → ℂ) → Fin d → ℂ := fun w => c (Θ w.1 (σ w.2))
  have hev : ∀ᶠ w in 𝓝 (b₀, e₀), w.1 ∈ U ∧ w.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target ∧
      Θ w.1 (σ w.2) ∈ c.source := by
    filter_upwards [(hU.prod (isOpen_extChartAt_target x₀)).mem_nhds (x := (b₀, e₀)) ⟨hb₀, he₀⟩,
      (hΘg (b₀, e₀) hb₀ he₀).continuousAt.eventually
        (c.open_source.mem_nhds (mem_chart_source _ _))] with w hw hwc using ⟨hw.1, hw.2, hwc⟩
  have hA' : ∀ᶠ w in 𝓝 (b₀, e₀), ContDiffAt ℝ ∞ A w := by
    filter_upwards [hev] with w hw
    exact (ContMDiffAt.comp (g := c) w (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _) hw.2.2) (hΘg w hw.1 hw.2.1)).contDiffAt
  let D : P × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun w =>
    (fderiv ℝ A w).comp (ContinuousLinearMap.inr ℝ P (Fin d → ℂ))
  have hDsm : ContDiffAt ℝ ∞ D (b₀, e₀) :=
    ((hA'.self_of_nhds).fderiv_right (m := ∞) le_rfl).clm_comp contDiffAt_const
  have hDeq : ∀ᶠ w in 𝓝 (b₀, e₀), Injective (D w) ∧ ∀ s, coefficients
      (pullbackPath (Θ w.1) (complexStructurePath (SymmetricProductSpace S d))) x₀ (s, w.2) =
      (D w).inverse.comp
        (((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ).comp (D w)) := by
    filter_upwards [hev, hA'] with w hw hAw
    have hD : fderiv ℝ (fun y => c (Θ w.1 (σ y))) w.2 = D w :=
      (HasFDerivAt.comp (g := A) (f := fun y => (w.1, y)) w.2
        (hAw.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right w.1 w.2)).fderiv
    have hcR : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c (Θ w.1 (σ w.2)) :=
      (contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)
        hw.2.2).mdifferentiableAt (by simp)
    have hcC : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c (Θ w.1 (σ w.2)) :=
      (contMDiffAt_of_mem_maximalAtlas (n := ω) (IsManifold.chart_mem_maximalAtlas _)
        hw.2.2).mdifferentiableAt (by simp)
    have hinj := injective_fderiv_comp_extChartAt_symm (Φ := Θ w.1) (p := c.symm) hw.2.1 hcR
      ((contMDiffAt_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)
        (c.map_source hw.2.2)).mdifferentiableAt (by simp))
      (by filter_upwards [c.open_source.mem_nhds hw.2.2] with z hz using c.left_inv hz)
    exact ⟨hD ▸ hinj, fun s => hD ▸
      coefficients_pullbackPath_complexStructurePath hw.2.1 hcC hcR hinj s⟩
  obtain ⟨L, hL⟩ : ∃ L : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ),
      (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = D (b₀, e₀) :=
    ⟨(LinearEquiv.ofInjectiveEndo (D (b₀, e₀) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))
      hDeq.self_of_nhds.1).toContinuousLinearEquiv, by ext v; rfl⟩
  have hinv : ContDiffAt ℝ ∞ (fun w => (D w).inverse.comp
      (((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ).comp (D w)))
      (b₀, e₀) :=
    ((hL ▸ contDiffAt_map_inverse L : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse
      (D (b₀, e₀))).comp (b₀, e₀) hDsm).clm_comp (contDiffAt_const.clm_comp hDsm)
  have hfin := hinv.comp (b₀, (s₀, e₀))
    (f := fun b : P × (ℝ × (Fin d → ℂ)) => (b.1, b.2.2))
    (contDiffAt_fst.prodMk (contDiffAt_snd.comp _ contDiffAt_snd))
  refine (hfin.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hproj : ContinuousAt (fun b : P × (ℝ × (Fin d → ℂ)) => (b.1, b.2.2)) (b₀, (s₀, e₀)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  filter_upwards [hproj.eventually hDeq] with b hb
  exact hb.2 b.2.1

/-- Where a diffeomorphism is the identity near a point it does not change a path of structures. -/
theorem pullbackPath_apply_of_eventuallyEq
    {Θ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S d} {x : SymmetricProductSpace S d} (hΘ : ⇑Θ =ᶠ[𝓝 x] id)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (s : ℝ) (v : Fin d → ℂ) :
    pullbackPath Θ J s x v = J s x v := by
  let L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Θ x
  have hL : L = .id ℝ _ := hΘ.mfderiv_eq.trans mfderiv_id
  have hJ : ∀ y, y = x → J s y v = J s x v := by
    rintro _ rfl
    rfl
  have h : L (pullbackPath Θ J s x v) = J s (Θ x) (L v) := intertwines_pullbackPath Θ J s x v
  rw [hL] at h
  exact h.trans (hJ _ hΘ.self_of_nhds)

end FloerAnalysis.GenericCurves
