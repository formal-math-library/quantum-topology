/-
Coefficients of paths of families over the triangle that are continuous in the smooth topology.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Class
import Canon.Lemmas.FloerAnalysis.TR.PathFamily

/-!
# Paths of families over the triangle

A path of families that is continuous for uniform convergence on compact sets, with members of
continuous coefficients, has coefficients that are continuous in the parameter, the point and the
coordinates together.

## Main results

* `FarFloer.Signs.continuousOn_coefficients_family`: continuity in all variables.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis (EndomorphismFamily familyInChart puncturedTriangle pathInChart_eq_coefficients)
open FarFloer.ContactIndependence (triangleStrip)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X}
  {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- A family read in a chart has the coefficients of its constant paths. -/
theorem familyInChart_apply (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (x₀ : X)
    (p : ℂ × (Fin d → ℂ)) :
    familyInChart 𝓘(ℝ, Fin d → ℂ) J x₀ p = coefficients (fun _ => J p.1) x₀ (0, p.2) :=
  congrFun (pathInChart_eq_coefficients (fun _ => J p.1) x₀) (0, p.2)

/-- **Coefficients of a continuous path of tamed families** are continuous in all variables. -/
theorem continuousOn_coefficients_family (hK : ContinuousOn K (Icc 0 1))
    (hT : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedTriangleFamily Tα Tβ Tγ (K τ)) (x₀ : X) :
    ContinuousOn (fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) =>
      coefficients (fun _ => K a.1 (stripPoint a.2.1)) x₀ (0, a.2.2))
      (Icc 0 1 ×ˢ (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := by
  set T := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target
  rintro ⟨τ₀, p₀, e₀⟩ ⟨hτ₀, hp₀, he₀⟩
  obtain ⟨ρ, hρ, hρT⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_extChartAt_target x₀).mem_nhds he₀)
  -- a compact neighbourhood in the triangle
  have hp0 : 0 < dist p₀ 0 := dist_pos.2 fun h => hp₀.2 (h ▸ rfl)
  set C : Set (ℝ × ℝ) := Metric.closedBall p₀ (dist p₀ 0 / 2) ∩ strip
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).inter_right (isClosed_Icc.prod isClosed_univ)
  have hCs : C ⊆ triangleStrip := fun p hp => ⟨hp.2, fun h => by
    have h1 : dist p p₀ ≤ dist p₀ 0 / 2 := hp.1
    rw [mem_singleton_iff.1 h, dist_comm] at h1
    exact (half_lt_self hp0).not_ge h1⟩
  have hst : ContinuousOn stripPoint triangleStrip ∧
      ∀ p ∈ triangleStrip, stripPoint p ∈ puncturedTriangle :=
    ⟨continuousOn_stripPoint_triangle.1, fun p hp => continuousOn_stripPoint_triangle.2 hp⟩
  set L : Set (ℂ × (Fin d → ℂ)) := (stripPoint '' C) ×ˢ Metric.closedBall e₀ ρ
  have hL : IsCompact L ∧ L ⊆ puncturedTriangle ×ˢ T :=
    ⟨(hC.image_of_continuousOn (hst.1.mono hCs)).prod (isCompact_closedBall _ _),
      prod_mono (image_subset_iff.2 fun p hp => hst.2 p (hCs hp)) hρT⟩
  -- uniform convergence there
  have hu : ∀ ε > 0, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, ∀ q ∈ L,
      ‖familyInChart 𝓘(ℝ, Fin d → ℂ) (K τ) x₀ q -
        familyInChart 𝓘(ℝ, Fin d → ℂ) (K τ₀) x₀ q‖ ≤ ε := fun ε hε => by
    have h : Tendsto K (𝓝[Icc (0 : ℝ) 1] τ₀) (𝓝 (K τ₀)) := hK τ₀ hτ₀
    simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff] at h
    have h0 := UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 (h x₀ 0) L hL
    have h1 := (Metric.tendstoUniformlyOn_iff
      (α := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℂ × (Fin d → ℂ))
        ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).1 h0 ε hε
    filter_upwards [h1] with τ hτ q hq
    have h2 := (hτ q hq).le
    simp only [Function.comp_apply, UniformOnFun.toFun_ofFun, iteratedFDerivWithin_zero_eq_comp,
      LinearIsometryEquiv.dist_map] at h2
    rwa [dist_eq_norm, norm_sub_rev] at h2
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hf := (((hT τ₀ hτ₀).contDiffOn x₀).continuousOn (p₀, e₀) ⟨hp₀, he₀⟩).tendsto.comp
    ((continuous_snd.continuousWithinAt (x := (τ₀, p₀, e₀))).tendsto_nhdsWithin
      (t := triangleStrip ×ˢ T) fun a (ha : a ∈ Icc (0 : ℝ) 1 ×ˢ (triangleStrip ×ˢ T)) => ha.2)
  filter_upwards [(continuous_fst.continuousWithinAt (x := (τ₀, p₀, e₀))).tendsto_nhdsWithin
      (fun a (ha : a ∈ Icc (0 : ℝ) 1 ×ˢ (triangleStrip ×ˢ T)) => ha.1) |>.eventually
        (hu (ε / 2) (half_pos hε)),
    Metric.tendsto_nhds.1 hf (ε / 2) (half_pos hε), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((continuous_snd.fst.continuousAt
      (x := (τ₀, p₀, e₀))).preimage_mem_nhds (Metric.closedBall_mem_nhds p₀ (half_pos hp0))),
    mem_nhdsWithin_of_mem_nhds ((continuous_snd.snd.continuousAt
      (x := (τ₀, p₀, e₀))).preimage_mem_nhds (Metric.closedBall_mem_nhds e₀ hρ))]
    with a h₁ h₂ ha hap hae
  have h₁' := h₁ (stripPoint a.2.1, a.2.2) ⟨⟨_, ⟨hap, ha.2.1.1⟩, rfl⟩, hae⟩
  simp only [familyInChart_apply] at h₁'
  rw [dist_eq_norm] at h₂ ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt h₁' h₂).trans_le (add_halves ε).le)

end FarFloer.Signs

end
