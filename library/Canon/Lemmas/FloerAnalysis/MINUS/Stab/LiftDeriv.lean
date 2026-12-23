/-
The derivative of the lift of a sum in the torus over the points of a strip.
-/
import Canon.Lemmas.FloerAnalysis.EN.DiagonalLifts
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusSum
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram

/-!
# The derivative of a lifted sum

Where a strip has distinct points its representatives are smooth, so the lift to the plane of the
sum in the torus of a smooth function of the points is smooth there, with derivative the sum of
the derivatives of the chart values of the function along a representative.

## Main results

* `FloerAnalysis.Stab.hasFDerivAt_lift`: the derivative.
* `FloerAnalysis.Stab.contDiffOn_lift`: smoothness.
-/

open Set Filter Topology Metric SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {π : S → AngleTorus} {v : ℝ × ℝ → SymmetricProductSpace S d} {F : ℝ × ℝ → ℂ}

omit [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S] in
/-- **The derivative.**  Along a representative the derivative of the lift is the sum of those of
the chart values. -/
theorem hasFDerivAt_lift (hπ : Continuous π) {s : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hs : s ∈ 𝓝 z)
    (hF : ∀ w ∈ s, AngleTorus.proj (F w) = torusSum π (v w)) (hFc : ContinuousWithinAt F s z)
    {P : ℝ × ℝ → Fin d → S} (hP : ContinuousAt P z)
    (hPv : ∀ᶠ w in 𝓝 z, SymmetricProductSpace.mk (P w) = v w)
    {L : Fin d → (ℝ × ℝ →L[ℝ] ℂ)}
    (hL : ∀ k, HasFDerivAt (fun w => chartAt ℂ (π (P z k)) (π (P w k))) (L k) z) :
    HasFDerivAt F (∑ k, L k) z := by
  have h := eventually_lift_eq hπ hF (mem_of_mem_nhds hs) hFc hP.continuousWithinAt
    (hPv.filter_mono nhdsWithin_le_nhds)
  rw [nhdsWithin_eq_nhds.2 hs] at h
  exact ((HasFDerivAt.fun_sum fun k _ => hL k).add_const _).congr_of_eventuallyEq h

/-- **Smoothness.**  The lift is smooth within the domain of a smooth strip where the points are
distinct. -/
theorem contDiffOn_lift (hπ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π) {s t : Set (ℝ × ℝ)}
    (hts : t ⊆ s) (ht : ∀ z ∈ t, (points (v z)).Nodup)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v s)
    (hF : ∀ w ∈ s, AngleTorus.proj (F w) = torusSum π (v w)) (hFc : ContinuousOn F s) :
    ContDiffOn ℝ ∞ F t := by
  intro z hz
  obtain ⟨p, hp⟩ := mk_surjective (v z)
  have hinj : Function.Injective p :=
    nodup_points_mk.1 (hp ▸ ht z hz)
  obtain ⟨X, σ, hX, hmX, hσ₀, hσs, hσ, -⟩ := exists_localSection (S := S) hinj
  have hzX : ∀ᶠ w in 𝓝[s] z, v w ∈ X :=
    (hv.continuousOn z (hts hz)).eventually (hX.mem_nhds (hp ▸ hmX))
  set P : ℝ × ℝ → Fin d → S := fun w => σ (v w) with hPdef
  have hPk : ∀ k, ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun w => P w k) s z := fun k =>
    (((hσs k).contMDiffAt (hX.mem_nhds (hp ▸ hmX))).comp_contMDiffWithinAt z (hv z (hts hz)))
  have hPc : ContinuousWithinAt P s z := continuousWithinAt_pi.2 fun k =>
    (hPk k).continuousWithinAt
  have heq := eventually_lift_eq hπ.continuous hF (hts hz) (hFc z (hts hz)) hPc
    (hzX.mono fun w hw => (hσ _ hw).1)
  have hk : ∀ k, ContDiffWithinAt ℝ ∞
      (fun w => chartAt ℂ (π (P z k)) (π (P w k))) s z := fun k => by
    have hch : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ (π (P z k))) (π (P z k)) :=
      ((contMDiffOn_real (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (π (P z k)))))).contMDiffAt
        ((chartAt ℂ (π (P z k))).open_source.mem_nhds (mem_chart_source ℂ _))
    exact contMDiffWithinAt_iff_contDiffWithinAt.1
      (ContMDiffAt.comp_contMDiffWithinAt (g := fun y => chartAt ℂ (π (P z k)) (π y))
        z (hch.comp (P z k) hπ.contMDiffAt) (hPk k))
  exact ((((ContDiffWithinAt.sum fun k _ => hk k).add contDiffWithinAt_const)
    ).congr_of_eventuallyEq heq (heq.self_of_nhdsWithin (hts hz))).mono hts

end FloerAnalysis.Stab
