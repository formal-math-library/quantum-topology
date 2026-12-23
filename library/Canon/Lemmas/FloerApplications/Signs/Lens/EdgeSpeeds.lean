/-
The angular speeds of a path on the torus of a family of circles.
-/
import Canon.Lemmas.FloerApplications.Signs.Lens.OppositePaths
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming

/-!
# Angular speeds on a torus

The velocity of a path on the torus of a family of circles is the combination of the velocities of
the circles with the angular speeds of its parameters.

## Main results

* `FarFloer.Signs.hasAngularSpeed_torusParam`: the angular speeds.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {b : Fin d → Circle → S}

/-- **The angular speeds of a path on a torus.** -/
theorem hasAngularSpeed_torusParam (hb : IsCurveFamily b)
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    {γ : ℝ → SymmetricProductSpace S d} (hγ : Continuous γ)
    (hmem : ∀ t, γ t ∈ torus (range ∘ b)) {v : ℝ → Fin d → ℂ}
    (hd : ∀ t, HasDerivAt (fun s => chartAt (Fin d → ℂ) (γ t) (γ s))
      (torusVector mk b (torusParam b (γ t)) (v t)) t) (i : Fin d) :
    HasAngularSpeed (fun t => torusParam b (γ t) i) fun t => (v t i).re := by
  intro t
  obtain ⟨V, θ, hV, hxV, hθ, hθp⟩ := exists_smooth_angles hb hbs (hmem t)
  set χ := chartAt (Fin d → ℂ) (γ t) with hχ
  set ψ : ℝ → Fin d → ℝ := fun s => θ (χ (γ s)) with hψ
  have hχγ : ContinuousAt (fun s => χ (γ s)) t := (hd t).continuousAt
  have hψd : HasDerivAt ψ (fderiv ℝ θ (χ (γ t)) (torusVector mk b (torusParam b (γ t)) (v t))) t :=
    ((hθ.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hd t)
  set δ := fderiv ℝ θ (χ (γ t)) (torusVector mk b (torusParam b (γ t)) (v t)) with hδ
  have hev : ∀ᶠ s in 𝓝 t, torusPoint b (ψ s) = γ s := by
    filter_upwards [hχγ.eventually_mem (hV.mem_nhds hxV),
      hγ.continuousAt.eventually_mem (χ.open_source.mem_nhds (mem_chart_source _ (γ t)))]
      with s h1 h2 using hθp _ (hmem s) h2 h1
  have hparam : ∀ᶠ s in 𝓝 t, (fun k => Circle.exp (ψ s k)) = torusParam b (γ s) := by
    filter_upwards [hev] with s hs
    rw [← hs]
    exact (torusParam_apply hb _).symm
  refine ⟨fun s => ψ s i, ?_, hparam.mono fun s hs => congrFun hs i⟩
  obtain ⟨A, hA, hAv⟩ := exists_hasFDerivAt_torusPoint hb (ψ t)
  rw [hev.self_of_nhds] at hA
  have h1 : HasDerivAt (fun s => χ (γ s)) (A δ) t :=
    (hA.comp_hasDerivAt t hψd).congr_of_eventuallyEq (hev.mono fun s hs => congrArg χ hs.symm)
  have h2 := h1.unique (hd t)
  rw [hAv, hparam.self_of_nhds] at h2
  have h3 := congrFun (torusVector_injective (fun p hp => bijective_mfderiv_mk hp) hb _ h2) i
  beta_reduce
  rw [← h3, Complex.ofReal_re]
  exact hasDerivAt_pi.1 hψd i

end FarFloer.Signs

end
