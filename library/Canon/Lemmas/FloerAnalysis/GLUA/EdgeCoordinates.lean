/-
Coordinates along an edge of the strip in which a flat submanifold is the real subspace.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# A flat submanifold in a family of coordinates along an edge

If a family of coordinates sends `T` into the real vectors along the edge `s = σ`, and `T` is
the real subspace in some chart at the point, then near the point `T` is exactly the preimage of
the real vectors: on real vectors the coordinate map has injective, hence surjective, derivative.

## Main results

* `FloerAnalysis.GLUA.eventually_mem_iff_mem_realVectors`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- If the coordinates `F` with inverse `Φ` are real on `T` along the edge `s = σ` near a point
of `T` with a flat chart, then near that point they are real exactly on `T`. -/
theorem eventually_mem_iff_mem_realVectors {F : (ℝ × ℝ) × X → Fin d → ℂ}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {W : Set ((ℝ × ℝ) × X)}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} (hW : IsOpen W) (hV : IsOpen V)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ F W)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hleft : ∀ q ∈ W, (q.1, F q) ∈ V ∧ Φ (q.1, F q) = q.2)
    (hright : ∀ r ∈ V, (r.1, Φ r) ∈ W ∧ F (r.1, Φ r) = r.2)
    {T : Set X} {σ t₀ : ℝ} {z₀ : X} (hz₀ : ((σ, t₀), z₀) ∈ W) (hT₀ : z₀ ∈ T)
    {c : OpenPartialHomeomorph X (Fin d → ℂ)} (hzc : z₀ ∈ c.source)
    (hc : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c c.source)
    (hc' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm c.target)
    (hT : ∀ z ∈ c.source, (z ∈ T ↔ c z ∈ realVectors d))
    (hedge : ∀ᶠ a : ℝ × X in 𝓝 (t₀, z₀), a.2 ∈ T → F ((σ, a.1), a.2) ∈ realVectors d) :
    ∀ᶠ r : (ℝ × ℝ) × (Fin d → ℂ) in 𝓝 ((σ, t₀), F ((σ, t₀), z₀)),
      r.1.1 = σ → (Φ r ∈ T ↔ r.2 ∈ realVectors d) := by
  set ι : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun k => Complex.ofRealCLM.comp (ContinuousLinearMap.proj k) with hι
  set π : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun k => Complex.reCLM.comp (ContinuousLinearMap.proj k) with hπ
  have hπι : ∀ a, π (ι a) = a := fun a => funext fun k => by simp [hπ, hι]
  have hιR : ∀ a, ι a ∈ realVectors d := fun a k => by simp [hι]
  have hιπ : ∀ v ∈ realVectors d, ι (π v) = v := fun v hv => funext fun k =>
    Complex.ext (by simp [hπ, hι]) (by simp [hπ, hι, hv k])
  obtain ⟨hv₀V, hΦ₀⟩ := hleft _ hz₀
  change Φ ((σ, t₀), F ((σ, t₀), z₀)) = z₀ at hΦ₀
  set v₀ := F ((σ, t₀), z₀) with hv₀
  have hv₀R : v₀ ∈ realVectors d := hedge.self_of_nhds hT₀
  set a₀ := π (c z₀) with ha₀
  have hιa : ι a₀ = c z₀ := hιπ _ ((hT z₀ hzc).1 hT₀)
  have hιt : ι a₀ ∈ c.target := hιa.symm ▸ c.map_source hzc
  have hsy : c.symm (ι a₀) = z₀ := by rw [hιa, c.left_inv hzc]
  -- the coordinate map on real vectors and a left inverse of it
  set g : ℝ × (Fin d → ℝ) → Fin d → ℂ := fun a => F ((σ, a.1), c.symm (ι a.2)) with hg
  have hksm : ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun a : ℝ × (Fin d → ℝ) => ((σ, a.1), c.symm (ι a.2))) (t₀, a₀) :=
    ((contDiffAt_const (c := σ)).prodMk contDiffAt_fst).contMDiffAt.prodMk
      ((hc'.contMDiffAt (c.open_target.mem_nhds hιt)).comp (t₀, a₀)
        (ι.contDiff.contDiffAt.comp (t₀, a₀) contDiffAt_snd).contMDiffAt)
  have hgsm : ContDiffAt ℝ ∞ g (t₀, a₀) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (t₀, a₀)
      (f := fun a : ℝ × (Fin d → ℝ) => ((σ, a.1), c.symm (ι a.2)))
      (hF.contMDiffAt (hW.mem_nhds (by show ((σ, t₀), c.symm (ι a₀)) ∈ W; rwa [hsy]))) hksm)
  have hg₀ : g (t₀, a₀) = v₀ := by simp only [hg, hsy, ← hv₀]
  have hW' : ∀ᶠ a : ℝ × (Fin d → ℝ) in 𝓝 (t₀, a₀), ι a.2 ∈ c.target ∧
      ((σ, a.1), c.symm (ι a.2)) ∈ W ∧ c.symm (ι a.2) ∈ T ∧ g a ∈ realVectors d := by
    have h1 : ∀ᶠ a : ℝ × (Fin d → ℝ) in 𝓝 (t₀, a₀), ι a.2 ∈ c.target :=
      (ι.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
        (c.open_target.mem_nhds hιt)
    have hk : Tendsto (fun a : ℝ × (Fin d → ℝ) => ((σ, a.1), c.symm (ι a.2))) (𝓝 (t₀, a₀))
        (𝓝 ((σ, t₀), z₀)) := hsy ▸ hksm.continuousAt.tendsto
    have hk' : Tendsto (fun a : ℝ × (Fin d → ℝ) => (a.1, c.symm (ι a.2))) (𝓝 (t₀, a₀))
        (𝓝 (t₀, z₀)) :=
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt.tendsto.comp hk
    filter_upwards [h1, hk.eventually (hW.mem_nhds hz₀), hk'.eventually hedge] with a h1 h2 h3
    have h4 : c.symm (ι a.2) ∈ T := (hT _ (c.map_target h1)).2 (by
      rw [c.right_inv h1]; exact hιR _)
    exact ⟨h1, h2, h4, h3 h4⟩
  set h : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ) := fun a => (a.1, π (g a)) with hh
  have hhsm : ContDiffAt ℝ ∞ h (t₀, a₀) :=
    contDiffAt_fst.prodMk (π.contDiff.contDiffAt.comp (t₀, a₀) hgsm)
  set ψ : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ) :=
    fun b => (b.1, π (c (Φ ((σ, b.1), ι b.2)))) with hψ
  have hb₀ : ι (π v₀) = v₀ := hιπ _ hv₀R
  have hψd : DifferentiableAt ℝ ψ (h (t₀, a₀)) := by
    have hp : h (t₀, a₀) = (t₀, π v₀) := by simp only [hh, hg₀]
    rw [hp]
    have hk : ContDiffAt ℝ ∞ (fun b : ℝ × (Fin d → ℝ) => ((σ, b.1), ι b.2)) (t₀, π v₀) :=
      ((contDiffAt_const (c := σ)).prodMk contDiffAt_fst).prodMk
        (ι.contDiff.contDiffAt.comp (t₀, π v₀) contDiffAt_snd)
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℝ)) 𝓘(ℝ, Fin d → ℂ) ∞
        (fun b : ℝ × (Fin d → ℝ) => Φ ((σ, b.1), ι b.2)) (t₀, π v₀) :=
      ContMDiffAt.comp (t₀, π v₀) (f := fun b : ℝ × (Fin d → ℝ) => ((σ, b.1), ι b.2))
        (hΦ.contMDiffAt (hV.mem_nhds (by show ((σ, t₀), ι (π v₀)) ∈ V; rwa [hb₀])))
        hk.contMDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun b : ℝ × (Fin d → ℝ) => c (Φ ((σ, b.1), ι b.2))) (t₀, π v₀) :=
      contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (t₀, π v₀)
        (hc.contMDiffAt (c.open_source.mem_nhds
          (by show Φ ((σ, t₀), ι (π v₀)) ∈ c.source; rwa [hb₀, hΦ₀]))) h1)
    exact differentiableAt_fst.prodMk
      ((π.contDiff.contDiffAt.comp (t₀, π v₀) h2).differentiableAt (by simp))
  have hψh : ψ ∘ h =ᶠ[𝓝 (t₀, a₀)] id := by
    filter_upwards [hW'] with a ha
    have h5 : Φ ((σ, a.1), g a) = c.symm (ι a.2) := (hleft _ ha.2.1).2
    simp only [Function.comp_apply, id, hψ, hh]
    rw [hιπ _ ha.2.2.2, h5, c.right_inv ha.1, hπι]
  have hcomp : (fderiv ℝ ψ (h (t₀, a₀))).comp (fderiv ℝ h (t₀, a₀)) =
      ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp (t₀, a₀) hψd (hhsm.differentiableAt (by simp)), hψh.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ h (t₀, a₀)) := fun u u' huu' => by
    simpa using (DFunLike.congr_fun hcomp u).symm.trans
      ((congrArg (fderiv ℝ ψ (h (t₀, a₀))) huu').trans (DFunLike.congr_fun hcomp u'))
  have hsurj : (fderiv ℝ h (t₀, a₀)).range = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective
      (f := (fderiv ℝ h (t₀, a₀)).toLinearMap) hinj)
  have himg : ∀ᶠ b in 𝓝 (t₀, π v₀), b ∈ h '' {a | ι a.2 ∈ c.target ∧
      ((σ, a.1), c.symm (ι a.2)) ∈ W ∧ c.symm (ι a.2) ∈ T ∧ g a ∈ realVectors d} := by
    have h6 := (hhsm.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hsurj
    have hp : h (t₀, a₀) = (t₀, π v₀) := by simp only [hh, hg₀]
    rw [← hp, ← h6]
    exact image_mem_map hW'
  -- back on the edge
  have hpair : Tendsto (fun r : (ℝ × ℝ) × (Fin d → ℂ) => (r.1.2, π r.2)) (𝓝 ((σ, t₀), v₀))
      (𝓝 (t₀, π v₀)) :=
    ((continuous_snd.comp continuous_fst).prodMk (π.continuous.comp continuous_snd)).tendsto _
  have hto : Tendsto (fun r : (ℝ × ℝ) × (Fin d → ℂ) => (r.1.2, Φ r)) (𝓝 ((σ, t₀), v₀))
      (𝓝 (t₀, z₀)) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.prodMk_nhds
      (hΦ₀ ▸ (hΦ.continuousOn.continuousAt (hV.mem_nhds hv₀V)).tendsto)
  filter_upwards [hV.mem_nhds hv₀V, hpair.eventually himg, hto.eventually hedge] with r hrV hr hre
  intro hσ
  obtain ⟨⟨s, t⟩, v⟩ := r
  obtain rfl : s = σ := hσ
  constructor
  · intro hmem
    exact (hright _ hrV).2 ▸ hre hmem
  · intro hv
    obtain ⟨a, ⟨-, haW, haT, haR⟩, hab⟩ := hr
    have h7 : a.1 = t := congrArg Prod.fst hab
    have h8 : g a = v := by
      rw [← hιπ _ haR, ← hιπ v hv]
      exact congrArg ι (congrArg Prod.snd hab)
    have h9 : Φ ((s, t), v) = c.symm (ι a.2) := by
      rw [← h7, ← h8]
      exact (hleft _ haW).2
    exact h9 ▸ haT

end FloerAnalysis.GLUA
