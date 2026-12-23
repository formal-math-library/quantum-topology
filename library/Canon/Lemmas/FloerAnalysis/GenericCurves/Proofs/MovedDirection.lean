/-
The derivative of the equation of a disc in a direction of a moving family.
-/
import Canon.Lemmas.FloerApplications.Based.TR.Proofs.GenericRegularity
import Canon.Lemmas.FloerAnalysis.GenericCurves.Family
import Canon.Lemmas.FloerAnalysis.GenericCurves.MovedField
import Canon.Lemmas.FloerAnalysis.GenericCurves.ParameterDerivative
import Canon.Lemmas.FloerAnalysis.NICE.RegularFrame

/-!
# Directions of a moving family

The diffeomorphisms of a moving family carry its paths of structures to the complex structure.  So
the derivative of the equation of a disc in a direction of the parameters is the linearised equation
for the velocity of the diffeomorphisms along the disc.

## Main results

* `FloerAnalysis.GenericCurves.intertwines_trans`: composites of diffeomorphisms.
* `FloerAnalysis.GenericCurves.IsMovingFamily.exists_direction`: the derivative.
-/

open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis.TR
open FarFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- Two diffeomorphisms in a row carry a path of structures along. -/
theorem intertwines_trans {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {f g : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X}
    {J J' J'' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hf : Intertwines f J J')
    (hg : Intertwines g J' J'') : Intertwines (f.trans g) J J'' := fun s z v => by
  have h1 : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (f.trans g) z =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g (f z)).comp
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f z) :=
    mfderiv_comp z (g.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _)
  rw [h1]
  exact (congrArg _ (hf s z v)).trans (hg s (f z) _)

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {φ : OpenPartialHomeomorph D.Surface ℂ} {Λ : ℂ → P →L[ℝ] ℂ} {U : Set P}
  {Θ : P → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : P → A.PathsOf} {c : P} {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : D.Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R : ℝ} {ξ : StripSections D.d p}

/-- A direction stays in the parameters for a short time. -/
theorem IsMovingFamily.eventually_mem (H : IsMovingFamily A φ Λ U Θ G) (hc : c ∈ U) (e : P) :
    ∀ᶠ r : ℝ in 𝓝 0, c + r • e ∈ U :=
  (Continuous.continuousAt (by fun_prop : Continuous fun r : ℝ => c + r • e)).eventually
    (H.isOpen.mem_nhds (by simpa using hc))

/-- The velocity of the diffeomorphisms in a direction is a smooth field along a disc, and the
derivative of the equation in this direction is the linearised equation for the field. -/
theorem IsMovingFamily.exists_direction (H : IsMovingFamily A φ Λ U Θ G) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : c ∈ U) (hu : Based.TR.IsDisc A (G c) x y u)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (e : P) :
    ∃ σ : ℝ × ℝ → Fin D.d → ℂ, ContDiffOn ℝ ∞ σ strip ∧
      (∀ q ∈ strip, ∀ v, HasDerivAt (fun r : ℝ => Ψ (q, (Θ c).symm
        (Θ (c + r • e) (Φ (q, CR.rep ξ q + r • v))))) (σ q + v) 0) ∧
      (∀ q ∈ strip, HasDerivAt (fun r : ℝ => Ψ (q, (Θ c).symm
        (Θ (c + r • e) (stripForm u q)))) (σ q) 0) ∧
      ∃ E : Lp (Fin D.d → ℂ) p (volume.restrict strip),
        E =ᵐ[volume.restrict strip] linearExpr Φ (G c).1 (CR.rep ξ) σ ∧
        ∀ η : StripSections D.d p,
          fderiv ℝ (stripMap (chartLead Φ fun s : ℝ => (G (c + s • e)).1)
            (chartZero Φ fun s : ℝ => (G (c + s • e)).1)) (0, ξ) (1, η) =
              E + linearisation Φ (G c).1 ξ η := by
  have h0 : (G (c + (0 : ℝ) • e)).1 = (G c).1 := by rw [zero_smul, add_zero]
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (-δ) δ, c + r • e ∈ U := by
    obtain ⟨δ, hδ, h2⟩ := nhds_basis_ball.eventually_iff.1 (H.eventually_mem hc e)
    exact ⟨δ, hδ, fun r hr => h2 (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])⟩
  have hline : ContDiff ℝ ∞ fun r : ℝ => c + r • e := contDiff_const.add (contDiff_id.smul_const e)
  let θ : ℝ → SymmetricProductSpace D.Surface D.d
      ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d :=
    fun r => (Θ (c + r • e)).trans (Θ c).symm
  have hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞
      (fun a : ℝ × SymmetricProductSpace D.Surface D.d => θ a.1 a.2) (Ioo (-δ) δ ×ˢ univ) :=
    (Θ c).symm.contMDiff.comp_contMDiffOn (H.contMDiffOn.comp
      ((hline.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun a ha => ⟨hδU _ ha.1, mem_univ _⟩)
  have hθ0 : ∀ z, θ 0 z = z := fun z => by
    simp only [θ, zero_smul, add_zero]
    exact (Θ c).symm_apply_apply z
  obtain ⟨hsm, hends⟩ := Based.TR.hasSmoothDiscs A x y (G c) u hu
  have hsmooth : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin D.d → ℂ)) => coefficients (G (c + b.1 • e)).1 x₀ b.2)
      (Ioo (-δ) δ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) := fun x₀ =>
    ContDiffOn.comp (g := fun b : P × (ℝ × (Fin D.d → ℂ)) => coefficients (G b.1).1 x₀ b.2)
      (f := fun b : ℝ × (ℝ × (Fin D.d → ℂ)) => (c + b.1 • e, b.2)) (H.contDiffOn_coefficients x₀)
      ((hline.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun a ha => ⟨hδU _ ha.1, ha.2⟩
  have hcoeff : IsStripCoeff (Ioo (-δ) δ) ρ (R + 1) (chartLead Φ fun s : ℝ => (G (c + s • e)).1)
      (chartZero Φ fun s : ℝ => (G (c + s • e)).1) :=
    Based.TR.isStripCoeff_of_paths h isOpen_Ioo (fun s : ℝ => G (c + s • e)) hsmooth
  have hJ : IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (G c).1 := (G c).2.1
  have hsol : stripMap (chartLead Φ fun s : ℝ => (G (c + s • e)).1)
      (chartZero Φ fun s : ℝ => (G (c + s • e)).1) (0, ξ) = 0 :=
    stripMap_eq_zero_of_isSectionOf (J := fun s : ℝ => (G (c + s • e)).1) h
      (by rw [h0]; exact hJ.1) (by rw [h0]; exact hu.2) hξ
  have hξs : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip :=
    (NICE.section_smooth_and_decay h hsm hends hξ).1.mono fun q hq =>
      ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
  have hdom : ((0 : ℝ), ξ) ∈ stripDomain (d := D.d) (p := p) (Ioo (-δ) δ) ρ :=
    ⟨⟨neg_lt_zero.2 hδ, hδ⟩, hξ.1⟩
  have hd : DifferentiableAt ℝ (stripMap (p := p) (chartLead Φ fun s : ℝ => (G (c + s • e)).1)
      (chartZero Φ fun s : ℝ => (G (c + s • e)).1)) (0, ξ) :=
    ((contDiffOn_stripMap hp hp' hcoeff).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_Ioo ρ).mem_nhds hdom)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (stripMap (p := p)
      (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => (G (c + (0 : ℝ) • e)).1)
      (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => (G (c + (0 : ℝ) • e)).1)) (0, ξ) :=
    ((contDiffOn_stripMap hp hp' (Based.TR.isStripCoeff_const h _ _)).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
        (x := ((0 : EuclideanSpace ℝ (Fin 0)), ξ)) ⟨mem_univ _, hξ.1⟩)).differentiableAt (by simp)
  have hslice := fderiv_slice Φ (fun s : ℝ => (G (c + s • e)).1) 0 ξ hd hd'
  refine ⟨fun q => deriv (fun r : ℝ => Ψ (q, θ r (stripForm u q))) 0,
    contDiffOn_velocity (θ := fun r z => θ r z) h hξ hsm hδ hθ hθ0,
    fun q hq v => hasDerivAt_velocity_add (θ := fun r z => θ r z) h hξ hδ hθ hθ0 hq v,
    fun q hq => hasDerivAt_velocity (θ := fun r z => θ r z) h hξ hδ hθ hθ0 hq, _,
    fderiv_stripMap_of_intertwines hp hp' hJ hδ hθ hθ0 (fun s hs =>
      intertwines_trans (H.intertwines _ (hδU s hs)) (H.intertwines c hc).symm) h hcoeff hξ
      hξs hsol, fun η => ?_⟩
  have h1 := DFunLike.congr_fun hslice η
  simp only [h0] at h1
  rw [← h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add,
    Prod.mk_add_mk, add_zero, zero_add]

end FloerAnalysis.GenericCurves
