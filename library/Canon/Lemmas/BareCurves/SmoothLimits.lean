/-
Smooth families of maps converge with their derivatives.
-/
import Canon.Lemmas.BareCurves.Hits
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Convergence with derivatives

## Main results

* `BareCurves.tendsC1_of_contMDiffAt`: smooth families of maps converge with their derivatives.
* `BareCurves.TendsC1.comp_left`: and so do their composites with a smooth map.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E E' G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G] {H H' L : Type*} [TopologicalSpace H]
  [TopologicalSpace H'] [TopologicalSpace L] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ G L} {κ D Y P : Type*}
  [TopologicalSpace D] [ChartedSpace H D] [IsManifold I 1 D] [TopologicalSpace Y]
  [ChartedSpace H' Y] [IsManifold I' 1 Y] [TopologicalSpace P] [ChartedSpace L P]
  [IsManifold I'' 1 P] {l : Filter κ} {K : Set D}

/-- The differential of a map that is smooth near a point is continuous there. -/
theorem continuousAt_tangentMap {f : D → Y} {v : TangentBundle I D} (h : ContMDiffAt I I' 1 f v.1) :
    ContinuousAt (tangentMap I I' f) v := by
  obtain ⟨U, hU, hfU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 h
  obtain ⟨O, hOU, hO, hv⟩ := mem_nhds_iff.1 hU
  have h1 := (hfU.mono hOU).continuousOn_tangentMapWithin le_rfl hO.uniqueMDiffOn
  have h2 : Bundle.TotalSpace.proj ⁻¹' O ∈ 𝓝 v :=
    (FiberBundle.continuous_proj E (TangentSpace I (M := D))).continuousAt.preimage_mem_nhds
      (hO.mem_nhds hv)
  refine (h1.continuousAt h2).congr ?_
  filter_upwards [h2] with w hw using tangentMapWithin_eq_tangentMap (hO.uniqueMDiffWithinAt hw)
    (((hfU.mono hOU).contMDiffAt (hO.mem_nhds hw)).mdifferentiableAt (by simp))

/-- The convergence depends on the late maps only. -/
theorem TendsC1.congr' {f' f'' : κ → D → Y} {f : D → Y} (h : TendsC1 I I' l f' f K)
    (h' : f' =ᶠ[l] f'') : TendsC1 I I' l f'' f K := fun ξ hξ =>
  (h ξ hξ).congr' (by filter_upwards [tendsto_fst.eventually h'] with q hq using by rw [hq])

/-- **Smooth families converge** with their derivatives. -/
theorem tendsC1_of_contMDiffAt {f : P → D → Y} {p₀ : P}
    (h : ∀ x ∈ K, ContMDiffAt (I''.prod I) I' 1 (fun q : P × D => f q.1 q.2) (p₀, x)) {τ : κ → P}
    (hτ : Tendsto τ l (𝓝 p₀)) : TendsC1 I I' l (fun a => f (τ a)) (f p₀) K := by
  intro ξ hξ
  let Φ (w : P × TangentBundle I D) : TangentBundle (I''.prod I) (P × D) :=
    (equivTangentBundleProd I'' P I D).symm (⟨w.1, 0⟩, w.2)
  have hΦ : Continuous Φ := (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
    (((Bundle.contMDiff_zeroSection (IB := I'') (n := 0) ℝ
      (TangentSpace I'' (M := P))).continuous.comp continuous_fst).prodMk continuous_snd)
  have hproj : Continuous fun w : P × TangentBundle I D => (w.1, w.2.1) :=
    continuous_fst.prodMk ((FiberBundle.continuous_proj E (TangentSpace I (M := D))).comp
      continuous_snd)
  have h1 : ∀ᶠ w : P × TangentBundle I D in 𝓝 (p₀, ξ), tangentMap (I''.prod I) I'
      (fun q : P × D => f q.1 q.2) (Φ w) = tangentMap I I' (f w.1) w.2 := by
    filter_upwards [hproj.continuousAt.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1)
      (by simp)).1 (h ξ.1 hξ))] with w hw
    have h2 := mfderiv_prod_eq_add_apply (v := ((0, w.2.2) : G × E))
      (hw.mdifferentiableAt (by simp))
    exact congrArg (Bundle.TotalSpace.mk (f w.1 w.2.1))
      (h2.trans ((congrArg (· + _) (map_zero _)).trans (zero_add _)))
  have h3 : ContinuousAt (fun w : P × TangentBundle I D => tangentMap I I' (f w.1) w.2) (p₀, ξ) :=
    ((continuousAt_tangentMap (v := Φ (p₀, ξ)) (h ξ.1 hξ)).comp hΦ.continuousAt).congr h1
  have h4 : Tendsto (fun q : κ × TangentBundle I D => (τ q.1, q.2)) (l ×ˢ 𝓝 ξ) (𝓝 (p₀, ξ)) := by
    rw [nhds_prod_eq]
    exact hτ.prodMap tendsto_id
  exact h3.tendsto.comp h4

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I₃ : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z] [IsManifold I₃ 1 Z]

omit [IsManifold I'' 1 P] in
/-- The composites with a smooth map converge. -/
theorem TendsC1.comp_left {f' : κ → D → Y} {f : D → Y} (h : TendsC1 I I' l f' f K) (hK : IsOpen K)
    (hf' : ∀ᶠ a in l, MDifferentiableOn I I' (f' a) K) (hf : MDifferentiableOn I I' f K) {g : Y → Z}
    (hg : ContMDiff I' I₃ 1 g) : TendsC1 I I₃ l (fun a => g ∘ f' a) (g ∘ f) K := by
  intro ξ hξ
  have h1 {f : D → Y} (hf : MDifferentiableOn I I' f K) {v : TangentBundle I D} (hv : v.1 ∈ K) :
      tangentMap I I₃ (g ∘ f) v = tangentMap I' I₃ g (tangentMap I I' f v) :=
    tangentMap_comp_at v (hg.mdifferentiable (by simp) _)
      ((hf _ hv).mdifferentiableAt (hK.mem_nhds hv))
  rw [h1 hf hξ]
  refine (((hg.continuous_tangentMap le_rfl).tendsto _).comp (h ξ hξ)).congr' ?_
  filter_upwards [tendsto_fst.eventually hf', tendsto_snd.eventually
    ((FiberBundle.continuous_proj E (TangentSpace I (M := D))).continuousAt.preimage_mem_nhds
      (hK.mem_nhds hξ))] with q hq hq' using (h1 hq hq').symm

end BareCurves
